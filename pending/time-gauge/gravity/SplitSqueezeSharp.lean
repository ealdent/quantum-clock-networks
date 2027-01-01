import SplitSqueezeGenerator

/-! # Exact Planck threshold over all uniform Gaussian squeezes -/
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

variable {α : Type} {l : Filter α} {s : α → ℕ} {d r : α → ℝ} {c : α → ℂ}

theorem corrected_iff (hs : Tendsto s l atTop) :
    Tendsto (fun j => Finite.embed (state (s j) (d j) (r j) - c j • (1:Repeat.State)))
      l (𝓝 0) ↔
    Tendsto (fun j => cost (s j) (d j)) l (𝓝 0) ∧
    Tendsto (fun j => kineticCost (s j) (d j) (r j)) l (𝓝 0) ∧ Tendsto c l (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨C,_,H⟩ := control
    have b := h.norm.const_mul C
    rw [norm_zero,mul_zero] at b
    refine ⟨necessaryQ hs h,?_,?_⟩
    · refine squeeze_zero' (Eventually.of_forall fun _ => kineticCost_nonneg _ _ _) ?_ b
      filter_upwards [hs.eventually (eventually_ge_atTop 20)] with j hj
      exact (le_add_of_nonneg_left (cost_nonneg _ _)).trans (H _ hj _ _ _)
    · rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
      refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) h
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [corrected_norm_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
  · rintro ⟨hq,hp,hc⟩
    simp only [map_sub,map_smul]
    simpa only [zero_smul,sub_zero] using
      (sufficient hq hp).sub (hc.smul_const (Finite.embed (1:Repeat.State)))

theorem sharp (hs : Tendsto s l atTop) :
    Tendsto (fun j => Finite.embed (state (s j) (d j) (r j))) l (𝓝 0) ↔
    Tendsto (fun j => cost (s j) (d j)) l (𝓝 0) ∧
    Tendsto (fun j => kineticCost (s j) (d j) (r j)) l (𝓝 0) := by
  have z : Tendsto (fun _ : α => (0:ℂ)) l (𝓝 0) := tendsto_const_nhds
  simpa only [z,zero_smul,sub_zero,and_true] using
    (corrected_iff (d:=d) (r:=r) (c:=fun _ => 0) hs)

/-- The width which balances the two costs at positive Planck scale. -/
def width (n : ℕ) (η : ℝ) := Real.sqrt (η / ((n+1:ℕ):ℝ))

theorem choose_width (n : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    width n η ^ 2 * ((n+1:ℕ):ℝ) = η ∧
    cost n (width n η) = η * rate n ∧
    width n η ^ 2 * count n = η * ((n+1:ℕ):ℝ)^2 := by
  have H : width n η ^ 2 * ((n+1:ℕ):ℝ) = η := by
    rw [width,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  refine ⟨H,?_,?_⟩
  · rw [←(optimal n _).2,uncertaintyCost,H,rate,mul_assoc]
  · rw [count,show ((n+1:ℕ):ℝ)^3 = ((n+1:ℕ):ℝ) * ((n+1:ℕ):ℝ)^2 by ring,
      ←mul_assoc,H]

theorem optimal_iff (hs : Tendsto s l atTop) (η : α → ℝ) (hη : ∀ i, 0 < η i) :
    (∃ d r : α → ℝ, (∀ j, 0 < d j ∧ 0 < r j ∧ d j ^ 2 * r j = η j) ∧
      Tendsto (fun j => Finite.embed (state (s j) (d j) (r j))) l (𝓝 0)) ↔
    Tendsto (fun j => η j * rate (s j)) l (𝓝 0) := by
  constructor
  · rintro ⟨d,r,hd,h⟩
    obtain ⟨hq,hp⟩ := (sharp hs).mp h
    have b := (hq.add hp).div_const 2
    rw [add_zero,zero_div] at b
    refine squeeze_zero (fun j => by unfold rate count; have := hη j; positivity) (fun j => ?_) b
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm _ (2:ℝ)]
    have H := uncertainty (s j) (d j) (r j)
    rw [uncertaintyCost,(hd j).2.2,mul_assoc,←rate] at H
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)).trans H
  · intro h
    refine ⟨fun j => width (s j) (η j), fun j => ((s j+1:ℕ):ℝ),fun j =>
      ⟨by have := hη j; unfold width; positivity, by positivity,
      (choose_width _ (hη j).le).1⟩,?_⟩
    apply sufficient
    · exact h.congr fun j => (choose_width _ (hη j).le).2.1.symm
    · exact h.congr fun j => ((optimal _ _).1.trans (choose_width _ (hη j).le).2.1).symm

#print axioms corrected_iff
#print axioms sharp
#print axioms choose_width
#print axioms optimal_iff

end ADM.Split.Squeeze
