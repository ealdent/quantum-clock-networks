import SplitHistorySize

/-! # An entire short window of readings has vanishing weight -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
open Moment (CellPoly speed variance)
open Finite (Space embed generator U normalCut realizes)
variable {f : R} {x : Space} (D : ∀ j, ClockAt f j)

variable {F : ∀ j, TimeFrame (D j).E} (W : ∀ j, ThinFrame (F j))

/-- Translating the entire readout distribution by an arbitrary center
is equivalent to changing the initial state by the opposite time. -/
theorem readout_average (hf : f ≠ 0) (hx : ‖x‖ = 1) (b : ℕ → ℝ) :
    Tendsto (fun j => ∑ a, (W j).p a *
      ‖⟪x,U f 0 j ((F j).time a - b j) x⟫_ℂ‖^2) atTop (𝓝 0) := by
  let z := fun j => U f 0 j (-(b j)) x
  have hz (j : ℕ) : ‖z j‖ ≤ 1 := by
    unfold z
    rw [Recovery.unitary_norm (Finite.unitary _ _ _),hx]
  have h := (reduced D hf hz (tendsto_const_nhds (x:=x))).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  rw [← (D j).average (cut_dynamics _ _) (W j)]
  refine sum_congr rfl fun a _ => ?_
  rw [sub_eq_add_neg,(Finite.unitary _ _ _).add,ContinuousLinearMap.mul_apply,norm_inner_symm]

theorem survival_floor (hf : f ≠ 0) (hx : ‖x‖ = 1) (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ r : ℝ, |r| ≤ c →
      δ ≤ ‖⟪x,U f 0 j (r / speed j) x⟫_ℂ‖^2 := by
  let δ := Real.exp (-variance f * c^2) / 2
  have hp : 0 < δ := half_pos (Real.exp_pos _)

  have h := Finite.compact_survival realizes f 0 hx (isCompact_Icc (a:=-c) (b:=c))
  refine ⟨δ,hp,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hp] with j hj r hr
  have he := hj r (abs_le.mp hr)
  rw [Real.dist_eq] at he
  have hh := abs_lt.mp he
  have hs : r^2 ≤ c^2 := by nlinarith [sq_abs r,abs_nonneg r]
  have hm : Real.exp (-variance f * c^2) ≤ Real.exp (-variance f * r^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr (Moment.variance_pos hf).le))
  change δ ≤ ‖⟪x,Finite.evolution embed f 0 j (r / speed j) x⟫_ℂ‖^2
  unfold δ at *
  linarith only [hh.1,hh.2,hm]

/-- The total weight in *any* moving bounded interval of rescaled time
vanishes. Refining a tick into many labels does not evade this result. -/
theorem window (hf : f ≠ 0) (hx : ‖x‖ = 1) (b : ℕ → ℝ) (c : ℝ) :
    Tendsto (fun j => ∑ a with |((F j).time a - b j) * speed j| ≤ c, (W j).p a)
      atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hb⟩ := survival_floor hf hx c
  have hz := (readout_average D W hf hx b).div_const δ
  rw [zero_div] at hz
  refine squeeze_zero' (Eventually.of_forall fun j => sum_nonneg fun a _ => (W j).nonneg a)
    ?_ hz
  filter_upwards [hb] with j hj
  apply (le_div_iff₀ hδ).mpr
  rw [Finset.sum_mul,Finset.sum_filter]
  apply sum_le_sum
  intro a _
  split
  next ha =>
    have he := hj _ ha
    rw [mul_div_cancel_right₀ _ (Moment.speed_pos j).ne'] at he
    exact mul_le_mul_of_nonneg_left he ((W j).nonneg a)
  next => exact mul_nonneg ((W j).nonneg a) (sq_nonneg _)

#print axioms readout_average
#print axioms survival_floor
#print axioms window

end ADM.Split.Clock
