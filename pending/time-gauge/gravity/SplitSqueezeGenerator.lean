import SplitSqueezeControl
import SplitSqueezeDilate

/-! # A lower bound on the physical rate for every uniform squeeze at every nonzero Planck parameter -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

theorem control : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 20 ≤ n →
    ∀ (d r : ℝ) (c : ℂ), cost n d + kineticCost n d r ≤
      C * ‖Finite.embed (state n d r - c • (1:Repeat.State))‖ := by
  obtain ⟨C,hC,H⟩ := control_small
  refine ⟨C,hC,?_⟩
  intro n hn d r c
  obtain ⟨t,ht,hm,hl⟩ := contract_width n d
  have h := H n hn (t*d) r 0 hl
  rw [zero_smul,sub_zero] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  calc
    _ = cost n (t*d) + kineticCost n (t*d) r := by unfold cost kineticCost; ring
    _ ≤ _ := h.trans ((mul_le_mul_of_nonneg_left (reduce_width d r t hm c) hC.le).trans_eq
      (by ring))

theorem uncertainty (n : ℕ) (d r : ℝ) :
    2 * |uncertaintyCost n d r| ≤ cost n d + kineticCost n d r := by
  apply le_of_sq_le_sq _ (add_nonneg (cost_nonneg _ _) (kineticCost_nonneg _ _ _))
  rw [mul_pow,sq_abs,balance]
  nlinarith [sq_nonneg (cost n d - kineticCost n d r)]

/-- The divergent lower bound for the generator is independent of Planck scale. -/
def generator (n : ℕ) (d r : ℝ) (c : ℂ) :=
  ((d^2*r:ℝ):ℂ)⁻¹ • Finite.embed (state n d r - c • (1:Repeat.State))

def rate (n : ℕ) := Real.sqrt (count n) * ((n+1:ℕ):ℝ)

theorem generator_floor : ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ), 20 ≤ n →
    ∀ (d r : ℝ) (c : ℂ), d^2*r ≠ 0 → b * rate n ≤ ‖generator n d r c‖ := by
  obtain ⟨C,hC,H⟩ := control
  refine ⟨2/C,by positivity,?_⟩
  intro n hn d r c hu
  have h := (uncertainty n d r).trans (H n hn d r c)
  rw [uncertaintyCost,mul_assoc (d^2*r),abs_mul,abs_of_nonneg
    (show 0 ≤ Real.sqrt (count n) * ((n+1:ℕ):ℝ) by positivity)] at h
  rw [generator,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    le_inv_mul_iff₀ (abs_pos.mpr hu),←mul_div_right_comm,←mul_div_assoc,
    div_le_iff₀ hC]
  unfold rate
  linarith

theorem rate_top : Tendsto rate atTop atTop := by
  have ht : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply tendsto_atTop_mono _ ht
  intro n
  have hk : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  exact le_mul_of_one_le_left (by positivity)
    (Real.one_le_sqrt.mpr (one_le_pow₀ hk))

theorem generator_diverges {α : Type} {l : Filter α} {s : α → ℕ} (hs : Tendsto s l atTop)
    (d r : α → ℝ) (c : α → ℂ) (h : ∀ᶠ j in l, d j ^ 2 * r j ≠ 0) :
    Tendsto (fun j => ‖generator (s j) (d j) (r j) (c j)‖) l atTop := by
  obtain ⟨b,hb,H⟩ := generator_floor
  refine tendsto_atTop_mono' l ?_ ((rate_top.comp hs).const_mul_atTop hb)
  filter_upwards [hs.eventually (eventually_ge_atTop 20),h] with j hj hu
  exact H _ hj _ _ _ hu

#print axioms control
#print axioms uncertainty
#print axioms generator_floor
#print axioms rate_top
#print axioms generator_diverges

end ADM.Split.Squeeze
