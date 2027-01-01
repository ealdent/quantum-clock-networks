import RadialPolymer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A finite radial interval distinguishes the two signs

Take λ=1, r=b=1, p=0, k=φ=x, π=-1, V(φ)=(3 sin² φ - 1)/2.
Both constraints vanish identically. N,M and their first derivatives
vanish at both endpoints. The integral of the canonical bracket is
positive for the minus choice and zero for the plus choice.
-/
noncomputable section
namespace Radial.Witness
open Gradient Polymer Real MeasureTheory

def c (x : ℝ) : ℝ := cos x ^ 2
def g (x : ℝ) : ℝ := sin x * cos x
def V (x : ℝ) : ℝ := (3 * sin x ^ 2 - 1) / 2
def model (x : ℝ) : Param := periodic 1 1 x (V x) (3 * g x) 0
def jet : Jet := ⟨0,-1,0,1,1,0,0,0,0⟩

theorem dc (x : ℝ) : HasDerivAt c (-2 * g x) x := by
  convert (hasDerivAt_cos x).fun_pow 2 using 1
  unfold g
  norm_num
  ring

theorem dg (x : ℝ) : HasDerivAt g (2 * c x - 1) x := by
  convert (hasDerivAt_sin x).fun_mul (hasDerivAt_cos x) using 1
  unfold c
  linear_combination sin_sq_add_cos_sq x

theorem dV (x : ℝ) : HasDerivAt V (3 * g x) x := by
  convert ((((hasDerivAt_sin x).fun_pow 2).const_mul 3).sub_const 1).div_const 2 using 1
  unfold g
  norm_num
  ring

theorem constraint (σ x : ℝ) :
    momentum jet = 0 ∧ H (model x) σ jet = 0 := by
  constructor
  · norm_num [momentum, jet]
  · simp [H, model, periodic, jet, V]
    linear_combination sin_sq_add_cos_sq x

/-- Two lapse jets along the interval, with M=xN. -/
def lo : ℝ := Real.pi / 4
def hi : ℝ := Real.pi / 3
def q (x : ℝ) : ℝ := (x - lo) * (hi - x)
def dq (x : ℝ) : ℝ := lo + hi - 2 * x
def N (x : ℝ) : Lapse := ⟨q x ^ 2, 2 * q x * dq x, 2 * dq x ^ 2 - 4 * q x⟩
def M (x : ℝ) : Lapse :=
  ⟨x * (N x).n, (N x).n + x * (N x).d, 2 * (N x).d + x * (N x).dd⟩

def Realizes (L : ℝ → Lapse) : Prop := ∀ x : ℝ,
  HasDerivAt (fun t => (L t).n) (L x).d x ∧ HasDerivAt (fun t => (L t).d) (L x).dd x

theorem test_lapses : Realizes N ∧ Realizes M := by
  have q' (x : ℝ) : HasDerivAt q (dq x) x := by
    convert ((hasDerivAt_id' x).sub_const lo).fun_mul ((hasDerivAt_id' x).const_sub hi) using 1
    unfold dq
    ring
  have q'' (x : ℝ) : HasDerivAt dq (-2) x := by
    simpa [dq] using ((hasDerivAt_id' x).const_mul 2).const_sub (lo + hi)
  have hn : Realizes N := by
    intro x
    constructor
    · convert (q' x).fun_pow 2 using 1
      simp [N]
    · convert ((q' x).const_mul 2).fun_mul (q'' x) using 1
      simp only [N]
      ring
  refine ⟨hn, fun x => ⟨?_, ?_⟩⟩
  · convert (hasDerivAt_id' x).fun_mul (hn x).1 using 1
    simp [M]
  · convert (hn x).1.add ((hasDerivAt_id' x).fun_mul (hn x).2) using 1
    simp only [M]
    ring

theorem boundary (x : ℝ) (hx : x = lo ∨ x = hi) :
    (N x).n = 0 ∧ (N x).d = 0 ∧ (M x).n = 0 ∧ (M x).d = 0 := by
  rcases hx with rfl | rfl <;> simp [N, M, q]

def field (σ x : ℝ) : Data := data (model x) σ jet

/-- The unsubtracted Poisson bracket density for the two smeared constraints. -/
def integrand (σ x : ℝ) : ℝ :=
  pb (grad (field σ x) jet (N x)) (grad (field σ x) jet (M x))

def weight (x : ℝ) : ℝ := (N x).n ^ 2 * g x ^ 2
def J (x : ℝ) : ℝ := c x * g x * (N x).n ^ 2
def J1 (x : ℝ) : ℝ :=
  (-2 * g x * g x + c x * (2 * c x - 1)) * (N x).n ^ 2 +
  c x * g x * (2 * (N x).n * (N x).d)

theorem current_derivative (x : ℝ) : HasDerivAt J (J1 x) x := by
  convert ((dc x).fun_mul (dg x)).fun_mul ((test_lapses.1 x).1.fun_pow 2) using 1
  simp [J1]

theorem computed (σ x : ℝ) :
    integrand σ x = (1 - σ) * weight x - J1 x := by
  have hb := bracket (model x) σ jet (N x) (M x)
  rw [stationary (model x) σ jet rfl
    (trig_identity 1 1 x _ _ _ one_ne_zero), (constraint σ x).1] at hb
  unfold integrand field
  rw [eq_sub_iff_add_eq.mpr hb]
  simp only [currentDot, lDot, data, factor, model, periodic, jet, wedge, wedgeDot, M, J1,
    c, g, weight, one_mul, div_one]
  ring

theorem smeared (σ : ℝ) :
    (∫ x in lo..hi, integrand σ x) = (1 - σ) * ∫ x in lo..hi, weight x := by
  have hw : Continuous weight := by unfold weight N g q; fun_prop
  have hd : Continuous J1 := by unfold J1 N g c q dq; fun_prop
  have he : (∫ x in lo..hi, J1 x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => current_derivative x)
      (hd.intervalIntegrable lo hi)]
    simp [J, N, q]
  simp_rw [computed]
  rw [intervalIntegral.integral_sub ((continuous_const.mul hw).intervalIntegrable lo hi)
    (hd.intervalIntegrable lo hi), intervalIntegral.integral_const_mul, he, sub_zero]

theorem positive_weight : 0 < ∫ x in lo..hi, weight x := by
  have hw : Continuous weight := by unfold weight N g q; fun_prop
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (hw.intervalIntegrable lo hi)
  · intro x hx
    have hx' : 0 < x ∧ x < Real.pi / 2 := by
      change Real.pi / 4 < x ∧ x < Real.pi / 3 at hx
      constructor <;> linarith [Real.pi_pos]
    have hs := Real.sin_pos_of_pos_of_lt_pi hx'.1 (by linarith [Real.pi_pos])
    have hc := Real.cos_pos_of_mem_Ioo
      (show x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], hx'.2⟩)
    have hq := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    simp only [weight, N, q, g]
    exact mul_pos (pow_pos (pow_pos hq _) _) (pow_pos (mul_pos hs hc) _)
  · unfold lo hi
    linarith [Real.pi_pos]

/-- On exactly the same constraint-satisfying fields, the printed negative
coupling gives a nonzero bracket while the positive one gives zero. -/
theorem sign_test :
    (∀ x, momentum jet = 0 ∧ H (model x) (-1) jet = 0 ∧ H (model x) 1 jet = 0) ∧
    (0 < ∫ x in lo..hi, integrand (-1) x) ∧ (∫ x in lo..hi, integrand 1 x) = 0 := by
  refine ⟨fun x => ⟨(constraint 1 x).1, (constraint (-1) x).2, (constraint 1 x).2⟩, ?_, ?_⟩
  · rw [smeared]
    exact mul_pos (by norm_num) positive_weight
  · rw [smeared, sub_self, zero_mul]

#print axioms test_lapses
#print axioms boundary
#print axioms dV
#print axioms computed
#print axioms smeared
#print axioms sign_test

end Radial.Witness
