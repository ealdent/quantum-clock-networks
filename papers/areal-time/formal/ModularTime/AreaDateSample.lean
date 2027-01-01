import ModularTime.AreaDateMean
import ModularTime.AreaDateUniform

/-! The finite sample comparison with the continuous tolerance curve for
arbitrary finite answer sets. Both endpoints and a common mesh factor are explicit. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory Filter
open scoped Topology
variable {E I : Type*} [NormedAddCommGroup E] [Fintype I]
     {n N : ℕ} {M D p : ℝ} {w : I → ℕ → E}

theorem sample_trial (hN : 0 < N) (k : I → ℕ) (hm : 0 < M) (hp : 0 < p)
    (h0 : ∀ j, w j 0=0) (hf : ∀ j, w j (n+1)=0)
    (hw : (∑ j, mass n (w j)) = M)
    (hd : p^2*(∑ j, difference n (w j)) ≤ M*D^2) :
    Trial (factorN N*((∑ j, hit n (k j) N (w j))/M)) (N/(2*p)*D) := by
  intro b hb
  have hs := sum_le_sum (s:=univ) (fun j _ => grid_window hb hN (h0 j) (hf j) (k j))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,hw] at hs
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg p),
    mul_le_mul_of_nonneg_left hd (sq_nonneg (N:ℝ))]

theorem sample_block {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {b j e d P : α → ℝ} {B J c x : ℝ}
    (h : Block μ d b j e B J c p) (hx : x ∈ interiorBand)
    (hi : Integrable P μ) (ht : ∀ᵐ i ∂μ, Trial (factorN N*P i) (N/(2*p)*d i)) :
    factorN N * (∫ i, P i ∂μ) ≤
      lineAt x (N/(2*p)*(B+c/4+J)) := by
  have hp := h.rate
  have h0 : 0 ≤ (N:ℝ)/(2*p) := by positivity
  rw [← integral_const_mul]
  exact h.success h0 hx (hi.const_mul _) ht

theorem factor_limit : Tendsto factorN atTop (𝓝 1) := by
  have h := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hh := (continuous_cos.tendsto 0).comp (h.const_div_atTop (π/2))
  simpa [Function.comp_def,factorN] using hh.pow 2

theorem sample_limit {α : Type*} {l : Filter α} [l.NeBot]
    {Ns : α → ℕ} {P S : α → ℝ} {u s : ℝ}
    (hn : Tendsto Ns l atTop) (hs : Tendsto S l (𝓝 s)) (hu : Tendsto P l (𝓝 u))
    (h : ∀ b ∈ interiorBand, ∀ᶠ i in l, factorN (Ns i)*P i ≤ lineAt b (S i)) :
    ∀ b ∈ interiorBand, u ≤ lineAt b s := by
  intro b hb
  have hc : Continuous (lineAt b) := by unfold lineAt; fun_prop
  have ht := le_of_tendsto_of_tendsto (((factor_limit.comp hn).mul hu))
    ((hc.tendsto _).comp hs) (h b hb)
  simpa only [one_mul] using ht

end ModularTime.Gowdy.HistoryReader.Date
