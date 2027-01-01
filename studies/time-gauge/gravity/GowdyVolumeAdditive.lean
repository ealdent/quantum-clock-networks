import GowdyVolumeAdditiveAction

/-! # The thermodynamic limit for a bounded concatenation defect

The local uniform convergence also allows the observation times to
vary. A constant extensive offset realizes equality in both estimates,
so no smaller universal coefficient is possible.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAdditive
open Filter Set
open scoped Topology
set_option maxHeartbeats 600000
set_option maxRecDepth 2200

variable {S : Family} {C : ℝ → ℝ} {t h : ℝ}

variable {ι : Type*} {u : Filter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]

theorem Near.extensive_error (a : Near S C) (n : ℕ) [NeZero n] (ht : |t| ≤ h) :
    |S n t - n*limit S t| ≤ C h := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [show S n t - n*limit S t = (S n t / n - limit S t)*n by
    rw [sub_mul,div_mul_cancel₀ _ hn.ne',mul_comm (limit S t)],
    abs_mul,abs_of_pos hn]
  exact (le_div_iff₀ hn).mp (a.error n ht)

theorem Near.tendsto_time (a : Near S C) (hN : Tendsto N u atTop)
    {τ : ι → ℝ} (ht : Tendsto τ u (𝓝 t)) :
    Tendsto (fun i => S (N i) (τ i) / N i) u (𝓝 (limit S t)) :=
  (a.locally hN).tendsto_comp a.continuous.continuousAt ht

theorem Near.action_tendsto_time (a : Near S C) (hN : Tendsto N u atTop)
    {τ : ι → ℝ} (ht : Tendsto τ u (𝓝 t)) :
    Tendsto (fun i => ∫ r in (0:ℝ)..τ i, S (N i) r / N i) u (𝓝 (action S t)) :=
  (a.action_locally hN).tendsto_comp a.action_continuous.continuousAt ht

def offset (f : ℝ → ℝ) (b : ℝ) : Family := fun n _ t => n * f t + b

variable {f : ℝ → ℝ}

theorem offset_near (hf : Continuous f) (b : ℝ) : Near (offset f b) (fun _ => |b|) := by
  constructor
  · intro n _
    exact (continuous_const.mul hf).add continuous_const
  intro n m _ _ t h _
  dsimp only [offset]
  rw [Nat.cast_add,show ((n:ℝ)+m) * f t + b - (n * f t + b) - (m * f t + b) = -b by ring,
    abs_neg]

private theorem offset_diff (b : ℝ) (n : ℕ) [NeZero n] (t : ℝ) :
    density (offset f b) n t - f t = b/n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [density,offset,add_div,mul_div_cancel_left₀ _ hn.ne']
  ring

theorem offset_limit (hf : Continuous f) (b : ℝ) : limit (offset f b) = f := by
  symm
  refine (offset_near hf b).unique (D := fun _ => |b|) ?_
  intro n _ t h _
  rw [offset_diff,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg _)]

theorem sharp (hf : Continuous f) (b : ℝ) (n : ℕ) [NeZero n] (t : ℝ) :
    |density (offset f b) n t - limit (offset f b) t| = |b| / n ∧
    |finiteAction (offset f b) n t - action (offset f b) t| = |t| * |b| / n := by
  rw [offset_limit hf]
  constructor
  · rw [offset_diff,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg _)]
  change |(∫ r in (0:ℝ)..t, density (offset f b) n r) -
    ∫ r in (0:ℝ)..t, limit (offset f b) r| = _
  rw [offset_limit hf,← intervalIntegral.integral_sub
    (((offset_near hf b).density_cont n).intervalIntegrable 0 t) (hf.intervalIntegrable 0 t)]
  simp_rw [offset_diff]
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,abs_mul,abs_div,
    abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg _),mul_div_assoc]


#print axioms Near.extensive_error
#print axioms Near.tendsto_time
#print axioms Near.action_tendsto_time
#print axioms offset
#print axioms offset_near
#print axioms offset_limit
#print axioms sharp
end ADM.Gowdy.VolumeAdditive
