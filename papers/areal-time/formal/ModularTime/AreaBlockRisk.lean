import ModularTime.AreaCapped

/-! Composition of the finite adaptive experiment. The inputs about
the physical meter are the purified local updates, their sector-wise
cost comparisons, and the actual visit and heating constraints. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Finset Real Meter Meter.Record Cov
set_option maxHeartbeats 1100000

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
variable {R : ℕ} {C m T B A : ℝ} {j γ : J → ℝ}

abbrev Events (n R : ℕ) (I : Type*) := Fin n × I × Fin R

theorem bills {x : ℕ → I → Record} (a : ∀ t, Transition (x t) (x (t+1)) R)
    (n : ℕ) (f : J → Events n R I → ℝ)
    (h : ∀ k : Events n R I, min (x k.1 k.2.1).p (x k.1 k.2.1).q *
      (a k.1).cost k.2.1 k.2.2 ≤ C * ∑ i, f i k) :
    ∑ t ∈ range n, Record.charge (a t) ≤ C * ∑ i, ∑ k, f i k := by
  have hh := sum_le_sum (s:=univ) (fun k _ => h k)
  rw [← mul_sum,sum_comm (f:=fun k i => f i k)] at hh
  apply le_trans _ hh
  rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro t _
  unfold Record.charge
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  rw [mul_sum,← Fin.sum_univ_eq_sum_range]

/-- Both the old quantum memory and classical decisions are allowed.
Each excitation alternative remains a product alternative. The risk
bound itself is uniform over the supplied adaptive histories. -/
theorem block_risk (hb : 0 < B) (hr : 0 < R) (ht : (R:ℝ) ≤ T)
    (hj : ∀ i, 0 < j i) (hC : 0 ≤ C)
    (hmax : ∀ b ∈ allowed m T ((R:ℝ)*B) (fee B j),
      ∑ i, b i*(γ i^2/overhead B j i) ≤ A)
    (x : ℕ → I → Record) (a : ∀ t, Transition (x t) (x (t+1)) R)
    (h0 : ∑ i, (x 0 i).aff = 1) (n : ℕ) (u v : ℝ) (g : I → ℝ)
    (s e f : J → Events n R I → ℝ)
    (hs : ∀ i k, 0 ≤ s i k) (he : ∀ i k, 0 ≤ e i k)
    (ha : (fun i => ∑ k, s i k) ∈ feasible m T) (hc : ∑ i, ∑ k, e i k ≤ B)
    (h : ∀ i k, comparison m B R (j i) (∑ z, s i z) (∑ z, e i z)
      (γ i) (s i k) (e i k) (f i k))
    (hl : ∀ k : Events n R I, min (x k.1 k.2.1).p (x k.1 k.2.1).q *
      (a k.1).cost k.2.1 k.2.2 ≤ C * ∑ i, f i k) :
    (1 - 2 * exp 1 * (C * (2*A + √(2*A)))) * (u-v)^2 / 4 ≤
      max (∑ i, (x n i).p * (g i-u)^2) (∑ i, (x n i).q * (g i-v)^2) := by
  have h1 := aggregate hb (Nat.cast_nonneg R) ht hj ha
    (fun i => sum_nonneg (fun k _ => he i k)) hc
    (fun i => collect (hj i) (s i) (e i) (f i) (hs i) (he i) (h i)) hmax
  have h2 := (bills a n f hl).trans (mul_le_mul_of_nonneg_left h1 hC)
  have h3 := (history hr x a h0 n).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  apply le_trans _ (risk (x n) u v g)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [h3]) (sq_nonneg _)) (by norm_num)

/-- A simple choice of scale for a uniform constant in the risk.
The allocation can grow arbitrarily with the number of preparations. -/
theorem separation {J K : ℝ} (hC : 0 ≤ C)
    (hsmall : 2*K^2*J ≤ (1/(8*(1 + exp 1*C)))^2) :
    K^2*J ≤ 1 ∧ 1/2 ≤ 1 - 2 * exp 1 * (C * (2*(K^2*J) + √(2*(K^2*J)))) := by
  let b := 1/(8*(1 + exp 1*C))
  have hc : 0 ≤ exp 1*C := by positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have he : b * (8*(1 + exp 1*C)) = 1 := by
    unfold b
    field_simp
  have hb' : b ≤ 1 := by linarith only [he,hb,mul_nonneg hb hc]
  have ht : 2*(K^2*J) ≤ b^2 := by linarith only [hsmall]
  have ht' := ht.trans (show b^2 ≤ b by rw [sq]; exact mul_le_of_le_one_right hb hb')
  have hs : √(2*(K^2*J)) ≤ b := Real.sqrt_le_iff.mpr ⟨hb,ht⟩
  constructor
  · linarith only [ht',hb']
  · linarith only [he,hb,mul_le_mul_of_nonneg_left ht' hc,mul_le_mul_of_nonneg_left hs hc]

end ModularTime.Gowdy.Design.Charge
