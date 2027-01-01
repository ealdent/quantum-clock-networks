import ClockFlow.Constraint

/-! A second experiment. Here the resident changes *links*, not diagonal
loads. No graph, rooted tree or sign of the energy is assumed by the law. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset Complex
open scoped ComplexConjugate
variable {V : Type*}

abbrev Law (V : Type*) := (V → ℂ) →ₗ[ℂ] (V → ℂ)

structure Bond (V : Type*) where
  a : V
  b : V
  g : ℂ
  ne : a ≠ b
  live : g ≠ 0

variable [Fintype V]

def pairing (x y : V → ℂ) := ∑ k, conj (x k)*y k

def Hermitian (L : Law V) := ∀ x y, pairing x (L y) = pairing (L x) y

structure Simple (L : Law V) : Prop where
  herm : Hermitian L
  zero : L 1 = 0
  only : ∀ x, L x = 0 → ∀ i j, x i = x j

def matrixLaw (H : Matrix V V ℂ) : Law V where
  toFun := act H
  map_add' _ _ := by funext i; simp [act,mul_add,sum_add_distrib]
  map_smul' a x := by funext i; simp [act,mul_sum,mul_left_comm]

theorem matrix_hermitian {H : Matrix V V ℂ} (h : H.IsHermitian) : Hermitian (matrixLaw H) := by
  intro x y
  simp only [pairing,matrixLaw,LinearMap.coe_mk,AddHom.coe_mk,act,smul_eq_mul,
    map_sum,map_mul,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show conj (H i j) = H j i from h.apply _ _]
  ring

variable {L : Law V} {x y v : V → ℂ} {e : Bond V} {z : ℂ}

theorem Simple.sum (h : Simple L) (x : V → ℂ) : ∑ i, L x i = 0 := by
  simpa [pairing,h.zero] using h.herm 1 x

theorem Simple.pinned (h : Simple L) {i : V} (img : L x = L y) (he : x i = y i) :
    x = y := by
  funext j
  have p := h.only (x-y) (by rw [map_sub,img,sub_self]) j i
  apply sub_eq_zero.mp
  simpa [he] using p

def UnitPhase (z : ℂ) := conj z * z = 1
def Flat (x : V → ℂ) := ∀ i, UnitPhase (x i)

theorem UnitPhase.nz (h : UnitPhase z) : z ≠ 0 := by
  rintro rfl
  simp [UnitPhase] at h

theorem UnitPhase.flip (h : UnitPhase z) : z * conj z = 1 := by rw [mul_comm]; exact h
theorem UnitPhase.bar (h : UnitPhase z) : UnitPhase (conj z) := by
  rw [UnitPhase,starRingEnd_self_apply]
  exact h.flip

theorem UnitPhase.prod {t : ℂ} (h : UnitPhase z) (g : UnitPhase t) : UnitPhase (z*t) := by
  unfold UnitPhase at *
  rw [map_mul,mul_mul_mul_comm,h,g,one_mul]

theorem unitI : UnitPhase I := by simp [UnitPhase]
theorem unitNegI : UnitPhase (-I) := by simp [UnitPhase]

variable [DecidableEq V]

def dip (e : Bond V) : V → ℂ := Pi.single e.b 1 - Pi.single e.a 1

def force (e : Bond V) (z : ℂ) (x : V → ℂ) : V → ℂ :=
  ((conj z-1)*e.g*x e.b) • (Pi.single e.a 1 : V → ℂ) +
    ((z-1)*conj e.g*x e.a) • (Pi.single e.b 1 : V → ℂ)

/-- In a matrix representation this replaces the entry -g at (a,b) by
-g times conjugate z and the reverse entry by its conjugate. -/
def twist (L : Law V) (e : Bond V) (z : ℂ) : Law V :=
  L - { toFun := force e z
        map_add' := fun _ _ => by simp only [force,Pi.add_apply,mul_add,add_smul]; abel
        map_smul' := fun t x => by
          simp only [force,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,smul_smul,
            mul_left_comm _ t] }

omit [Fintype V] in
theorem twist_apply (L : Law V) (e : Bond V) (z : ℂ) (x : V → ℂ) :
    twist L e z x = L x - force e z x := rfl

omit [Fintype V] in
theorem twist_zero : twist L e z x = 0 ↔ L x = force e z x := sub_eq_zero

omit [Fintype V] [DecidableEq V] in
theorem force_phase (uz : UnitPhase z) (ne : z ≠ 1)
    (eq : (conj z-1)*e.g*x e.b + (z-1)*conj e.g*x e.a = 0) :
    e.g*x e.b = z*conj e.g*x e.a := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  have w : conj z*z = 1 := uz
  linear_combination -z*eq + e.g*x e.b*w

theorem at_endpoints (h : Simple L) (uz : UnitPhase z) (ne : z ≠ 1)
    (p : twist L e z x = 0) :
    e.g*x e.b = z*conj e.g*x e.a ∧
    L x = ((z-1)*conj e.g*x e.a) • dip e := by
  have q := h.sum x
  rw [twist_zero] at p
  rw [p] at q
  simp only [force,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
    sum_pi_single',mem_univ,if_true,mul_one] at q
  refine ⟨force_phase uz ne q,?_⟩
  rw [p,force,eq_neg_of_add_eq_zero_left q,dip,smul_sub,neg_smul]
  abel

end ClockFlow.Bonds
