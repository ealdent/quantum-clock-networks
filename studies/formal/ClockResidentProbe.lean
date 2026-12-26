import Formal.ClockResidentMatching
import Mathlib.Tactic.Linarith

/-! A two-outcome observable on the notebook. Conditional on the odd
flags, use X on the selected flag and (X+Z)/√2 on its decoded parity.
No lamp is read or changed. The default selector merely defines an
extension outside the support of the experiment. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset ComplexConjugate
variable {n m : ℕ}

structure Port (n : ℕ) where
  index : Mask n → Fin n
  stable : ∀ a, index (StillGround.flip (index a) a) = index a

def select [NeZero m] (v : Mask m) : Fin m := by
  classical
  exact if h : ∃ k, v k = true then h.choose else 0

def port [NeZero m] (a : Mask (2*m)) := site (select (fun k : Fin m => gate a (site k)))

theorem odd_control [NeZero m] (a : Mask (2*m)) (l : Fin m) :
    port (StillGround.flip (site l) a) = port a := by
  have key : (fun k : Fin m => gate (StillGround.flip (site l) a) (site k)) =
      (fun k : Fin m => gate a (site k)) := by
    funext k
    apply sensor
    · simp [StillGround.flip,(only_odd k l).1]
    · simp [StillGround.flip,(only_odd k l).2]
  unfold port
  rw [key]

def ports [NeZero m] : Port (2*m) :=
  ⟨port,fun a => odd_control a (select (fun k : Fin m => gate a (site k)))⟩

theorem on_pair [NeZero m] (e : Edge m) (t : Bool) :
    (ports (m := m)).index (endAt e t).val = site e.2 := by
  let w := fun k : Fin m => gate (endAt e t).val (site k)
  have h : ∃ k, w k = true := ⟨e.2,(enabled e t e.2).mpr rfl⟩
  change site (select w) = _
  rw [select,dif_pos h,(enabled e t _).mp h.choose_spec]

def q := Real.sqrt 2 / 2

theorem q_sq : q*q = 1/2 := by
  unfold q
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem q_pos : 0 < q := by unfold q; positivity

theorem scale : (q:ℂ)*(q:ℂ) = 1/2 := by
  rw [← Complex.ofReal_mul,q_sq,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]

namespace Port
variable (s : Port n)

def target (x : Bool) (z : Point n) : Point n :=
  let i := s.index z.1
  (StillGround.flip i z.1,z.2.1,if x then StillGround.flip i z.2.2 else z.2.2)

def parity (z : Point n) : Bool :=
  let i := s.index z.1
  (z.2.1.2.1 i ^^ z.2.1.2.2 i) ^^ z.2.2 i

@[simp] theorem twice (x : Bool) : Function.Involutive (s.target x) := by
  intro z
  cases x <;> simp [target,s.stable]

theorem exchange (z : Point n) :
    s.target false (s.target true z) = s.target true (s.target false z) := by
  simp [target,s.stable]

@[simp] theorem signs (x : Bool) (z : Point n) :
    sign (s.parity (s.target x z)) = sign x * sign (s.parity z) := by
  rw [← sign_xor]
  congr 1
  cases x <;> simp [parity,target,s.stable,StillGround.flip]

def O (f : Point n → ℂ) (z : Point n) :=
  (q:ℂ) * (f (s.target true z) + sign (s.parity z) * f (s.target false z))

theorem square (f : Point n → ℂ) : s.O (s.O f) = f := by
  funext z
  simp only [O,s.twice _ _,s.exchange,s.signs]
  have p : sign true = -1 := rfl
  have r : sign false = 1 := rfl
  rw [p,r]
  calc
    _ = (q:ℂ)*q*(1 + sign (s.parity z) * sign (s.parity z))*f z := by ring
    _ = _ := by rw [scale,sign_sq]; ring

theorem symmetric (f g : Point n → ℂ) :
    Law.inner f (s.O g) = Law.inner (s.O f) g := by
  let e (x : Bool) : Point n ≃ Point n := ⟨s.target x,s.target x,s.twice x,s.twice x⟩
  have h₁ : (∑ z, conj (f z) * (q * g (s.target true z))) =
      ∑ z, (q * conj (f (s.target true z))) * g z := by
    rw [← Equiv.sum_comp (e true) (fun z => (q * conj (f (s.target true z))) * g z)]
    apply sum_congr rfl
    intro z _
    simp only [e,Equiv.coe_fn_mk,s.twice _ _]
    ring
  have h₂ : (∑ z, conj (f z) * (q * (sign (s.parity z) * g (s.target false z)))) =
      ∑ z, (q * (sign (s.parity z) * conj (f (s.target false z)))) * g z := by
    rw [← Equiv.sum_comp (e false) (fun z =>
      (q * (sign (s.parity z) * conj (f (s.target false z)))) * g z)]
    apply sum_congr rfl
    intro z _
    simp only [e,Equiv.coe_fn_mk,s.twice _ _,s.signs,show sign false = 1 from rfl]
    ring
  simp only [Law.inner,O,map_mul,map_add,sign_real,Complex.conj_ofReal,mul_add,add_mul,
    sum_add_distrib]
  rw [h₁,h₂]

def plus (f : Point n → ℂ) (z : Point n) : ℂ := (f z + s.O f z) / 2

theorem plus_projection (f : Point n → ℂ) : s.plus (s.plus f) = s.plus f := by
  funext z
  have h : s.O (s.plus f) z = (s.O f z + s.O (s.O f) z) / 2 := by
    simp only [O,plus]
    ring
  rw [plus,h,s.square,plus]
  ring

theorem born (f : Point n → ℂ) :
    Law.mass (s.plus f) = (Law.mass f + (Law.inner f (s.O f)).re)/2 := by
  have symm (g : Point n → ℂ) : Law.inner f (s.plus g) = Law.inner (s.plus f) g := by
    simp only [Law.inner,plus,map_div₀,map_add,map_ofNat,mul_div_assoc',div_mul_eq_mul_div,
      mul_add,add_mul]
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
    rw [show (∑ z, conj (f z) * s.O g z) = _ from s.symmetric f g]
    rfl
  rw [← Complex.ofReal_re (Law.mass (s.plus f)),← Law.norm,← symm,s.plus_projection,
    ← Complex.ofReal_re (Law.mass f),← Law.norm]
  have split : Law.inner f (s.plus f) = (Law.inner f f + Law.inner f (s.O f))/2 := by
    simp only [Law.inner,plus,mul_div_assoc',mul_add]
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  rw [split,Complex.div_ofNat_re,Complex.add_re]

end Port
end ClockNetwork.Resident.Ring
