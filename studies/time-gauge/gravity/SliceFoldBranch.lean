import SliceFoldBranchCompare

/-! # Branch weights and conditional probabilities at a common large carrier -/
noncomputable section
namespace ADM.Slice.Fold.Word
open MeasureTheory Filter Shift Pair
open Gowdy.Weyl (W)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

/-- For a physical outcome operator each multiplication is a contraction. -/
def Valid : Word → Prop
  | start => True
  | wait w _ => w.Valid
  | apply w A => w.Valid ∧ ‖A.op‖ ≤ 1

theorem Valid.nonexpansive {w : Word} (hw : w.Valid) (x : H) (v : Hardy.Space) :
    ‖w.original x‖ ≤ ‖x‖ ∧ ‖w.full x‖ ≤ ‖x‖ ∧ ‖w.hardy v‖ ≤ ‖v‖ := by
  induction w with
  | start => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | wait w t ih =>
    rw [original,full,hardy,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,Shift.unitary_apply,LinearIsometryEquiv.norm_map,
      flow_norm,← Hardy.embed.norm_map (Hardy.flow t (w.hardy v)),Hardy.intertwine,
      LinearIsometryEquiv.norm_map,Hardy.embed.norm_map]
    exact ih hw
  | apply w A ih =>
    obtain ⟨ho,hf,hc⟩ := ih hw.1
    have hle (y : H) : ‖A.op y‖ ≤ ‖y‖ :=
      (A.op.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hw.2)
    refine ⟨(hle _).trans ho,(hle _).trans hf,?_⟩
    refine ((compress Hardy.embed A.op).le_opNorm (w.hardy v)).trans ?_
    rw [Hardy.norm_compress A.acts]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw.2).trans hc

/-- Execute a continuation after a prefix. -/
def follow (p : Word) : Word → Word
  | start => p
  | wait w t => (p.follow w).wait t
  | apply w A => (p.follow w).apply A

theorem follow_original (p w : Word) :
    (p.follow w).original = w.original * p.original := by
  induction w with
  | start => rw [follow,original,one_mul]
  | wait w t ih => rw [follow,original,ih,original,mul_assoc]
  | apply w A ih => rw [follow,original,ih,original,mul_assoc]

theorem follow_full (p w : Word) :
    (p.follow w).full = w.full * p.full := by
  induction w with
  | start => rw [follow,full,one_mul]
  | wait w t ih => rw [follow,full,ih,full,mul_assoc]
  | apply w A ih => rw [follow,full,ih,full,mul_assoc]

theorem follow_hardy (p w : Word) :
    (p.follow w).hardy = w.hardy * p.hardy := by
  induction w with
  | start => rw [follow,hardy,one_mul]
  | wait w t ih => rw [follow,hardy,ih,hardy,mul_assoc]
  | apply w A ih => rw [follow,hardy,ih,hardy,mul_assoc]

/-- For a branch of contractions and normalized input, its three squared norms
are genuine success probabilities. All three use the same initial vector. -/
theorem Valid.weights {w : Word} (hw : w.Valid) {v : Hardy.Space} (hv : ‖v‖ = 1) :
    ‖w.original (Hardy.embed v)‖^2 ∈ Set.Icc (0:ℝ) 1 ∧
    ‖w.full (Hardy.embed v)‖^2 ∈ Set.Icc (0:ℝ) 1 ∧
    ‖w.hardy v‖^2 ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨ho,hf,hc⟩ := hw.nonexpansive (Hardy.embed v) v
  rw [Hardy.embed.norm_map,hv] at ho hf
  rw [hv] at hc
  exact ⟨⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) ho⟩,
    ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) hf⟩,
    ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) hc⟩⟩

variable {x : H} {v : ℕ → Hardy.Space}

private theorem weight_of_comparison (w : Word) (y : ℕ → H)
    (hy : Tendsto (fun n : ℕ => ‖y n - w.original (W 0 (n:ℝ) x)‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖y n‖^2) atTop (𝓝 (‖w.original x‖^2)) := by
  suffices h : Tendsto (fun n => ‖y n‖) atTop (𝓝 ‖w.original x‖) from h.pow 2
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hy
  rw [Real.dist_eq,← w.norm_boosted (n:ℝ) x]
  exact abs_norm_sub_norm_le _ _

theorem weights (w : Word)
    (hv : Tendsto (fun n : ℕ => ‖Hardy.embed (v n) - W 0 (n:ℝ) x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖w.full (Hardy.embed (v n))‖^2) atTop (𝓝 (‖w.original x‖^2)) ∧
    Tendsto (fun n => ‖w.hardy (v n)‖^2) atTop (𝓝 (‖w.original x‖^2)) := by
  obtain ⟨hf,hc,_⟩ := w.comparison hv
  refine ⟨w.weight_of_comparison _ hf,?_⟩
  simpa only [Hardy.embed.norm_map] using
    w.weight_of_comparison (fun n => Hardy.embed (w.hardy (v n))) hc

/-- A positive reference prefix has nonzero success probability in both
implementations for every sufficiently large common boost. -/
theorem active (w : Word)
    (hv : Tendsto (fun n : ℕ => ‖Hardy.embed (v n) - W 0 (n:ℝ) x‖) atTop (𝓝 0))
    (hx : w.original x ≠ 0) :
    ∀ᶠ n in atTop, 0 < ‖w.full (Hardy.embed (v n))‖^2 ∧ 0 < ‖w.hardy (v n)‖^2 := by
  have h := lt_mem_nhds (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
  exact ((w.weights hv).1.eventually h).and ((w.weights hv).2.eventually h)

/-- Conditional weight of the continuation. The nonzero prefix hypothesis
is necessary for dividing the limiting probabilities. -/
theorem conditional (p w : Word)
    (hv : Tendsto (fun n : ℕ => ‖Hardy.embed (v n) - W 0 (n:ℝ) x‖) atTop (𝓝 0))
    (hx : p.original x ≠ 0) :
    Tendsto (fun n => ‖w.full (p.full (Hardy.embed (v n)))‖^2 /
      ‖p.full (Hardy.embed (v n))‖^2) atTop
      (𝓝 (‖w.original (p.original x)‖^2 / ‖p.original x‖^2)) ∧
    Tendsto (fun n => ‖w.hardy (p.hardy (v n))‖^2 / ‖p.hardy (v n)‖^2) atTop
      (𝓝 (‖w.original (p.original x)‖^2 / ‖p.original x‖^2)) := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  obtain ⟨ha,hb⟩ := (p.follow w).weights hv
  rw [follow_original,follow_full] at ha
  rw [follow_original,follow_hardy] at hb
  exact ⟨ha.div (p.weights hv).1 hn,hb.div (p.weights hv).2 hn⟩

theorem packet_weights (w : Word) (hx : ‖x‖ = 1) :
    Tendsto (fun n => ‖w.full (Hardy.embed (Hardy.packet n x))‖^2)
      atTop (𝓝 (‖w.original x‖^2)) ∧
    Tendsto (fun n => ‖w.hardy (Hardy.packet n x)‖^2)
      atTop (𝓝 (‖w.original x‖^2)) :=
  w.weights (Hardy.packet_error hx)

#print axioms Valid.nonexpansive
#print axioms Valid.weights
#print axioms weights
#print axioms active
#print axioms conditional
#print axioms packet_weights
end ADM.Slice.Fold.Word
