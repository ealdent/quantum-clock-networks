import TorusGravitonSurveyMeter
import TorusGravitonPhase

/-! # A deterministic two-index schedule for the amplified survey -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000

/-- Degree of the binomial effect polynomial in each channel. -/
def resolution (n : ℕ) : ℕ := (n+1)^12

theorem resolution_pos (n : ℕ) : 0 < resolution n := by unfold resolution; positivity

def noise (δ : ℝ) (n m : ℕ) : ℝ :=
  (12 * ((δ / ((m:ℝ)+1) + 1/(n:ℝ)^8)^2 + 1/(2*(n:ℝ))) + 12 / (resolution n:ℝ)) / (δ/2)^2 +
    (phaseNoise m + (amplifier m)^2 / (resolution n:ℝ)) / (1/Real.sqrt ((m:ℝ)+1))^2

/-- Limiting cost at each fixed secondary index. -/
def stageLimit (m : ℕ) : ℝ := 48 / ((m:ℝ)+1)^2 + phaseNoise m * ((m:ℝ)+1)

theorem noise_nonneg (δ : ℝ) (n m : ℕ) : 0 ≤ noise δ n m := by
  unfold noise phaseNoise
  positivity

private theorem inv_pow_zero (a : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => a / (n:ℝ)^k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop)

theorem resolution_limit : Tendsto (fun n : ℕ => (resolution n : ℝ)) atTop atTop := by
  simpa only [resolution,Nat.cast_pow,Function.comp_def] using
    (tendsto_pow_atTop (by decide : 12 ≠ 0)).comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))

theorem noise_limit {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Tendsto (fun n : ℕ => noise δ n m) atTop (𝓝 (stageLimit m)) := by
  have h₁ : Tendsto (fun n : ℕ => 1 / (2*(n:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ => (show (n:ℝ) ≤ 2*(n:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n]))
      tendsto_natCast_atTop_atTop)
  have h₂ (b : ℝ) : Tendsto (fun n => b / (resolution n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop resolution_limit
  have h₃ := (((inv_pow_zero 1 (by decide : 8 ≠ 0)).const_add (δ / ((m:ℝ)+1))).pow 2).add h₁
  have hp := (((h₃.const_mul 12).add (h₂ 12)).div_const ((δ/2)^2)).add
    (((h₂ ((amplifier m)^2)).const_add (phaseNoise m)).div_const ((1/Real.sqrt ((m:ℝ)+1))^2))
  have he : 12 * (δ / ((m:ℝ)+1))^2 / (δ/2)^2 +
      phaseNoise m / (1/Real.sqrt ((m:ℝ)+1))^2 = stageLimit m := by
    rw [stageLimit,div_pow 1,one_pow,Real.sq_sqrt (by positivity)]
    field_simp
    ring
  simpa only [noise,add_zero,he] using hp

theorem stageLimit_zero : Tendsto stageLimit atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 48 / ((n:ℝ)+1)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (inv_pow_zero 48 (by decide : 2 ≠ 0)).comp (tendsto_add_atTop_nat 1)
  have hp := ((h.add (inv_pow_zero 16 (by decide : 5 ≠ 0))).add
    (inv_pow_zero 8 (by decide : 1 ≠ 0))).add phaseNoise_zero
  simp only [add_zero,pow_one] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  simp only [stageLimit,phaseNoise]
  field_simp
  ring

/-- Select the largest currently feasible stage at most n. Feasibility
only tests the current row and a scalar inequality. The predicate P need
not be monotone, and no common lower bound on the tolerances is required. -/
theorem schedule (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m) (P : ℕ → ℕ → Prop)
    (hP : ∀ m, ∀ᶠ n : ℕ in atTop, P n m) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ (∀ n, f n ≤ n) ∧
      (∀ᶠ n in atTop, P n (f n)) ∧
      Tendsto (fun n => noise (δ (f n)) n (f n)) atTop (𝓝 0) := by
  classical
  let bound (m : ℕ) := stageLimit m + 1 / ((m:ℝ)+1)
  have hb : Tendsto bound atTop (𝓝 0) := by
    simpa only [bound,Function.comp_def,Nat.cast_add,Nat.cast_one,pow_one,add_zero] using
      stageLimit_zero.add ((inv_pow_zero 1 (by decide : 1 ≠ 0)).comp (tendsto_add_atTop_nat 1))
  let good (n m : ℕ) := P n m ∧ noise (δ m) n m ≤ bound m
  have hg (m : ℕ) : ∀ᶠ n in atTop, good n m := by
    have hlt : stageLimit m < bound m := lt_add_of_pos_right _ (by positivity)
    filter_upwards [hP m,(noise_limit (hδ m) m).eventually (gt_mem_nhds hlt)] with n hp hn
    exact ⟨hp,hn.le⟩
  let f (n : ℕ) := Nat.findGreatest (good n) n
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop m,hg m] with n he ho
    exact Nat.le_findGreatest he ho
  have hs : ∀ᶠ n in atTop, good n (f n) := by
    filter_upwards [hg 0] with n he
    exact Nat.findGreatest_spec (Nat.zero_le n) he
  exact ⟨f,hf,fun n => Nat.findGreatest_le n,hs.mono (fun _ h => h.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hb.comp hf)
      (Eventually.of_forall fun _ => noise_nonneg _ _ _) (hs.mono fun _ h => h.2)⟩

#print axioms resolution_pos
#print axioms resolution_limit
#print axioms noise_nonneg
#print axioms noise_limit
#print axioms stageLimit_zero
#print axioms schedule

end ADM.Quantum.Osgood.Pair.Survey
