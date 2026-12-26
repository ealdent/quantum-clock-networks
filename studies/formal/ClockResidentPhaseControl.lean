import Formal.ClockResidentTwoRates
import Formal.ClockResidentDepth

/-! A matched control for the two signs. A separate phase for each lit
cell makes the first statistics identical without changing one answer.
The same construction works at arbitrary even size. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Side
open Finset ComplexConjugate
variable {m n : ℕ} {z : ℂ}

def phased (z : ℂ) (w : Point n) : ℂ := z ^ depth w.1 * ray plain 1 w

theorem supported (z : ℂ) : Supported (plain (n := n)) (phased z) :=
  fun w h => by rw [phased,on_support _ _ w h,mul_zero]

theorem unchanged (hz : Complex.normSq z = 1) (w : Point n) :
    Complex.normSq (phased z w) = Complex.normSq (ray plain 1 w) := by
  simp [phased,hz]

theorem step_phase (hz : Complex.normSq z = 1) (k : ℕ) :
    cross (z^k) (z^(k+1)) = 2*z.re := by
  rw [cross,pow_succ,← mul_assoc,← Complex.normSq_eq_conj_mul_self]
  simp [hz]

theorem unit_pair (hz : Complex.normSq z = 1) (e : Edge m) :
    cross (z ^ depth (endAt e false).val) (z ^ depth (endAt e true).val) = 2*z.re := by
  rw [ends]
  cases h : (endAt e false).val (site e.2)
  · rw [plus_one h,step_phase hz]
  · rw [minus_one h]
    have swap (x y : ℂ) : cross x y = cross y x := by simp [cross,Complex.mul_re]; ring
    rw [swap,step_phase hz]

variable [NeZero m]

theorem ratio (hz : Complex.normSq z = 1) :
    rate (phased (n := 2*m) z) = (1 + q*z.re)/2 ∧
    rate (phased (n := 2*m) z ∘ C) = 1/2 := by
  have a (e : Edge m) (u : Input m) (t : Bool) :
      amp plain (phased z) e u t = z^depth (endAt e t).val := by
    change z^depth (endAt e t).val * amp plain (ray plain 1) e u t = _
    rw [constant_amp,mul_one]
  have p : Law.mass (phased (n := 2*m) z) = Law.mass (ray (plain (n := 2*m)) 1) :=
    sum_congr rfl fun x _ => unchanged hz x
  have h := (positive_weight (plain (n := 2*m))).ne'
  have t := honest_null (m := m) (supported z)
  have eq : signal (phased (n := 2*m) z) = q*z.re*Law.mass (phased (n := 2*m) z) := by
    have s := sum_signs (at_sites plain_dark) (supported (n := 2*m) z) original
    rw [t,add_zero] at s
    rw [s,p,equal_weight]
    simp [a,unit_pair hz,Edge]
    ring
  rw [born_rate _ (by rw [p]; exact h),born_rate _ (by rw [norm_control,p]; exact h),eq,t,p]
  simp [h]

def phase (m : ℕ) : ℂ :=
  let d : ℝ := (2*m+1)/(4*m)
  ⟨d,Real.sqrt (1-d^2)⟩

theorem unit : Complex.normSq (phase m) = 1 := by
  let d : ℝ := (2*m+1)/(4*m)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hd : 0 ≤ 1-d^2 := by
    have p : d ≤ 1 := (div_le_iff₀ (by positivity : 0 < (4:ℝ)*m)).mpr (by linarith)
    have t : 0 ≤ d := by unfold d; positivity
    nlinarith
  rw [Complex.normSq_apply]
  change d*d + Real.sqrt (1-d^2) * Real.sqrt (1-d^2) = 1
  rw [← sq,← sq,Real.sq_sqrt hd]
  ring

theorem matched :
    let f := phased (n := 2*m) (phase m)
    let g := ray (rival (n := 2*m)) 1
    rate f = rate g ∧ rate (f ∘ C) = 1/2 ∧ rate (f ∘ C) < rate (g ∘ C) := by
  dsimp only
  obtain ⟨a,b⟩ := ratio (m := m) (unit (m := m))
  rw [a,b,rival_rate,rival_plus]
  refine ⟨by simp [phase,mul_div_assoc],rfl,?_⟩
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have t : (0:ℝ) < 2*m-1 := by linarith
  have p : 0 < q*(2*m-1)/(4*m) := div_pos (mul_pos q_pos t) (by positivity)
  linarith

end ClockNetwork.Resident.Ring.Side
