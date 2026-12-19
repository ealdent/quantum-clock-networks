import Formal.ClockProductSpin
import Formal.ClockBins

/-!
A quantitative two-qubit control. Every convex mixture of product
states has at most half visibility in this complex fringe. The matched
single-excitation pair has full visibility at every live lag.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands

open scoped ComplexConjugate

abbrev Matrix2 := Bool × Bool → Bool × Bool → ℂ

def vis (ρ : Matrix2) := ‖2 * ρ (true,false) (false,true)‖

def Separate (ρ : Matrix2) (p : ℝ) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → Bool → ℂ),
    (∑ i, weight (tensor (a i) (b i))) = p ∧
    ∀ s t, ρ s t = ∑ i, tensor (a i) (b i) s * conj (tensor (a i) (b i) t)

theorem split_visibility (a b : Bool → ℂ) :
    ‖2 * (tensor a b (true,false) * conj (tensor a b (false,true)))‖ ≤
      weight (tensor a b) / 2 := by
  simp only [weight,Fintype.sum_prod_type,Fintype.sum_bool,tensor,
    ← Complex.sq_norm,norm_mul,RCLike.norm_conj]
  rw [show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith [sq_nonneg (‖a true‖*‖b false‖ - ‖a false‖*‖b true‖),
    sq_nonneg (‖a true‖*‖b true‖ - ‖a false‖*‖b false‖)]

theorem split_bound {ρ : Matrix2} {p : ℝ} (h : Separate ρ p) : vis ρ ≤ p/2 := by
  obtain ⟨m,a,b,e,k⟩ := h
  rw [vis,k,mul_sum,← e,sum_div]
  exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => split_visibility ..)

variable {n : ℕ} [NeZero n] [Fact (2 < n)] {B : Type} [Fintype B]
variable (z : ℂ) (h : Complex.normSq z = 1) (f : Policy (Circle.graph n) B)

theorem full_visibility (d : ℕ) :
    vis (reduce (pulseState z h f) (lag d)) = mass n d := by
  change ‖fringe _ _‖ = _
  rw [fringe_at,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mass_nn n d),
    norm_pow,unit_norm h,one_pow,mul_one]

theorem not_separate (d : ℕ) (p : d+2 ≤ n) :
    ¬ Separate (reduce (pulseState z h f) (lag d)) (mass n d) := by
  intro e
  have v := split_bound e
  rw [full_visibility] at v
  linarith [lag_live d p]

open Circle Token

/-- Observing the phase in a single matrix element is a weaker test than
recovering the complete spin matrix. Here no matching hypothesis is used. -/
theorem one_element (w : Spin Bool Bool) (u : weight w = 1) (d : ℕ) :
    fringe (state (phase z h) (phase z h) f w) (lag d) =
      (mass n d:ℂ) * z^d * (2 * w (true,false) * conj (w (false,true))) := by
  rw [← lag_mass (phase z h) (phase z h) f w u d]
  simp only [fringe,reduce,mul_sum,chance,expectation,Complex.ofReal_sum,sum_mul,Complex.ofReal_mul]
  apply sum_congr rfl
  intro a _
  by_cases p : ValidAt f a
  · by_cases q : reading a true = reading a false + d
    · have k : z^(reading a false) * conj (z^(reading a false)) = 1 := by
        rw [Complex.mul_conj,map_pow,h,one_pow,Complex.ofReal_one]
      rw [uniform _ _ _ _ u a p,at_valid _ _ _ _ _ p,at_valid _ _ _ _ _ p,
        phase_reading,phase_reading,← level_sq,← Complex.mul_conj]
      simp only [lag,q,if_true,Bool.false_eq_true,if_false,one_pow,mul_one,one_mul,Complex.ofReal_one,pow_add]
      rw [map_mul,map_mul]
      linear_combination
        (2 * level f * conj (level f) * z^d * w (true,false) * conj (w (false,true))) * k
    simp [lag,q]
  rw [invalid _ _ _ _ _ p]
  simp [weight]

def plusPair := tensor (fun _ : Bool => (1/Real.sqrt 2:ℝ)) (fun _ : Bool => (1/Real.sqrt 2:ℝ))

omit [NeZero n] [Fact (2 < n)] [Fintype B] in
theorem plus_value (s : Bool × Bool) : plusPair s = 1/2 := by
  have r : (1/Real.sqrt 2:ℝ) * (1/Real.sqrt 2) = 1/2 := by
    rw [← sq,div_pow,Real.sq_sqrt (by norm_num),one_pow]
  rw [plusPair,tensor,← Complex.ofReal_mul,r]
  norm_num

theorem half_fringe (d : ℕ) :
    fringe (state (phase z h) (phase z h) f plusPair) (lag d) = (mass n d:ℂ) * z^d / 2 := by
  have unit : weight plusPair = 1 := by
    simp [weight,plus_value]
    norm_num [Complex.normSq_apply]
  rw [one_element z h f plusPair unit,plus_value,plus_value,map_div₀,map_one,map_ofNat]
  ring

end ClockNetwork.Hands
