import ElectricAlgebra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! An inverse-curl pairing on exact fluxes, without choosing a Green
function. Periodicity enters only through Stokes' formula. We use minus
curl so that the normal change of the clock below has positive sign. -/
noncomputable section
namespace Electric
abbrev Vec (R : Type) := Fin 3 → R

variable {R : Type} [CommRing R]

def cross (X Y : Vec R) : Vec R :=
  ![X 1 * Y 2 - X 2 * Y 1, X 2 * Y 0 - X 0 * Y 2, X 0 * Y 1 - X 1 * Y 0]

def dot (X Y : Vec R) := X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2

def triple (X Y Z : Vec R) := dot (cross X Y) Z

theorem triple_rotate (X Y Z : Vec R) : triple X Y Z = triple Y Z X := by
  simp [triple, dot, cross]
  ring

theorem triple_repeat (X Y : Vec R) : triple X Y Y = 0 := by
  simp [triple, dot, cross]
  ring

theorem triple_skew (X Y Z : Vec R) : triple X Y Z = -triple X Z Y := by
  simp [triple, dot, cross]
  ring

theorem dot_scale (f : R) (X Y : Vec R) : dot (f • X) Y = f * dot X Y := by
  simp [dot]
  ring

namespace Chart
variable [Algebra ℝ R] (C : Chart (Fin 3) R)

/-- The vector density corresponding to minus the exterior derivative
of a one-form. -/
def negCurl (A : Vec R) : Vec R :=
  ![C.d 2 (A 1) - C.d 1 (A 2), C.d 0 (A 2) - C.d 2 (A 0), C.d 1 (A 0) - C.d 0 (A 1)]

theorem div_negCurl (A : Vec R) : C.div (C.negCurl A) = 0 := by
  simp [div, negCurl, Fin.sum_univ_three]
  rw [C.commute 0 2, C.commute 1 0, C.commute 2 1]
  abel

def rot : Vec R →ₗ[ℝ] C.Flux where
  toFun A := ⟨C.negCurl A, C.div_negCurl A⟩
  map_add' A B := by
    apply Subtype.ext
    change C.negCurl (A + B) = C.negCurl A + C.negCurl B
    funext i
    fin_cases i <;> simp [negCurl] <;> abel
  map_smul' r A := by
    apply Subtype.ext
    change C.negCurl (r • A) = r • C.negCurl A
    funext i
    fin_cases i <;> simp [negCurl, Derivation.map_smul, smul_sub]

theorem rot_move (X : Vec R) (E : C.Flux) :
    C.rot (cross X E.val) = C.move X E := by
  apply Subtype.ext
  change C.negCurl (cross X E.val) = C.drag X E.val
  funext i
  have h := congrArg (fun r : R => X i * r) (C.gauss E)
  simp only [div, Fin.sum_univ_three, mul_zero] at h
  fin_cases i <;>
    simp [negCurl, cross, drag, br, dir, div, Derivation.leibniz, Fin.sum_univ_three] at h ⊢ <;>
    linear_combination -h

theorem rot_twist (f : R) (E F : C.Flux) :
    C.rot (f • cross E.val F.val) = C.twist f E F := by
  rw [C.twist_eq, ← C.rot_move]
  congr 1
  funext i
  fin_cases i <;> simp [cross] <;> ring

/-- Zero cohomological flux. This is stronger than the Gauss constraint
on a torus. -/
def Exact (E : C.Flux) : Prop := E ∈ LinearMap.range C.rot

def ExactFrame (e : C.Triad) : Prop := C.Exact e.1 ∧ C.Exact e.2.1 ∧ C.Exact e.2.2

theorem moved_exact (X : Vec R) (E : C.Flux) : C.Exact (C.move X E) :=
  ⟨_, C.rot_move X E⟩

theorem twisted_exact (f : R) (E F : C.Flux) : C.Exact (C.twist f E F) :=
  ⟨_, C.rot_twist f E F⟩

theorem potential_exists : ∃ p : C.Flux →ₗ[ℝ] Vec R,
    ∀ E, C.Exact E → C.rot (p E) = E := by
  have hs : Function.Surjective C.rot.rangeRestrict := by
    rintro ⟨_, A, rfl⟩
    exact ⟨A, rfl⟩
  letI : Module.Free ℝ (LinearMap.range C.rot) := Module.Free.of_divisionRing ℝ ↥(LinearMap.range C.rot)
  obtain ⟨s, inv⟩ := C.rot.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  obtain ⟨p, hp⟩ := s.exists_extend
  refine ⟨p, fun E he => ?_⟩
  let e : LinearMap.range C.rot := ⟨E, he⟩
  have h : p E = s e := LinearMap.congr_fun hp e
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun inv e)

/-- The extension outside exact fluxes will not enter any physical answer. -/
def potential := C.potential_exists.choose

theorem potential_spec (E : C.Flux) (h : C.Exact E) : C.rot (C.potential E) = E :=
  C.potential_exists.choose_spec E h

/-- An integral over a closed spatial slice. -/
structure Integral where
  avg : R →ₗ[ℝ] ℝ
  stokes : ∀ i f, avg (C.d i f) = 0

namespace Integral
variable {C} (L : C.Integral)

theorem parts (i : Fin 3) (f g : R) :
    L.avg (C.d i f * g) = -L.avg (f * C.d i g) := by
  have h := L.stokes i (f*g)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, map_add] at h
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

theorem symmetric (A B : Vec R) :
    L.avg (dot (C.rot A).val B) = L.avg (dot A (C.rot B).val) := by
  change L.avg (dot (C.negCurl A) B) = L.avg (dot A (C.negCurl B))
  simp [dot, negCurl, sub_mul, mul_sub, L.parts]
  abel

def pairing : Vec R →ₗ[ℝ] Vec R →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B => L.avg (dot A B))
    (fun A B D => by simp [dot, add_mul]; abel)
    (fun r A B => by simp [dot, mul_add])
    (fun A B D => by simp [dot, mul_add]; abel)
    (fun r A B => by simp [dot, mul_add])

/-- Mutual helicity with the chosen orientation. -/
def link : C.Flux →ₗ[ℝ] C.Flux →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun E F => L.pairing (C.potential E) F.val)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem link_eq (E F : C.Flux) : L.link E F = L.avg (dot (C.potential E) F.val) := rfl

/-- A representative can be used without ever computing the chosen
inverse. Changing the potential by a closed one-form leaves this unchanged. -/
theorem link_rot (A : Vec R) {F : C.Flux} (hF : C.Exact F) :
    L.link (C.rot A) F = L.avg (dot A F.val) := by
  obtain ⟨B, rfl⟩ := hF
  rw [L.link_eq, ← L.symmetric, C.potential_spec (C.rot A) ⟨A, rfl⟩, L.symmetric]

theorem link_comm {E F : C.Flux} (hE : C.Exact E) (hF : C.Exact F) :
    L.link E F = L.link F E := by
  obtain ⟨A, rfl⟩ := hE
  rw [L.link_rot A hF, L.link_eq, ← L.symmetric, C.potential_spec F hF]
  congr 1
  simp [dot, mul_comm]

theorem link_move (X : Vec R) (E : C.Flux) {F : C.Flux} (hF : C.Exact F) :
    L.link (C.move X E) F = L.avg (triple X E.val F.val) := by
  rw [← C.rot_move, L.link_rot _ hF]
  rfl

theorem link_twist (f : R) (E F : C.Flux) {G : C.Flux} (hG : C.Exact G) :
    L.link (C.twist f E F) G = L.avg (f * triple E.val F.val G.val) := by
  rw [← C.rot_twist, L.link_rot _ hG, dot_scale]
  rfl

#print axioms div_negCurl
#print axioms rot_move
#print axioms potential_exists
#print axioms symmetric
#print axioms link_rot
#print axioms link_comm
#print axioms link_move
#print axioms link_twist
end Integral
end Chart
end Electric
