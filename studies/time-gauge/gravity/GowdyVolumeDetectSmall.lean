import GowdyVolumeDetectPhase
import GowdyVolumeTightNarrow

/-! # Strong continuity on varying position-tight packets

The error outside a neighborhood of the singular point is bounded
by the absolute action divided by the radius. The mass inside the
neighborhood is small uniformly by Fourier duality. -/

noncomputable section
namespace ADM.Gowdy.VolumeDetect
open Filter History MeasureTheory Set VolumeTrace VolumeFlow VolumeEscape
open VolumeSubtract (run run_ae)
open VolumeTight (TightPosition)
open Weyl (phase)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

section One

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x : Kin E} {a b t p R M d : ℝ}

theorem away (hd : 0 < d) (t : ℝ) (x : Kin E) :
    ‖run t (x - cut d x) - (x - cut d x)‖ ≤ |t| / d * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (run t (x - cut d x)) (x - cut d x),run_ae t (x - cut d x),
    Lp.coeFn_sub x (cut d x),cut_ae d x] with k h₁ h₂ h₃ h₄
  rw [h₁,Pi.sub_apply,h₂,h₃,Pi.sub_apply,h₄]
  by_cases hk : k ∈ Icc (-d) d
  · rw [indicator_of_mem hk,sub_self,smul_zero,sub_zero,norm_zero]
    positivity
  rw [indicator_of_notMem hk,sub_zero,
    show phase (-t/k) • x k - x k = (phase (-t/k) - 1) • x k by rw [sub_smul,one_smul],
    norm_smul]
  have hl : d ≤ |k| := le_of_not_ge (fun h => hk (abs_le.mp h))
  have hh := phase_upper (-t/k)
  rw [abs_div,abs_neg] at hh
  exact mul_le_mul_of_nonneg_right (hh.trans
    (div_le_div_of_nonneg_left (abs_nonneg _) hd hl)) (norm_nonneg _)

theorem action_bound (hd : 0 < d) (t : ℝ) (x : Kin E) :
    ‖run t x - x‖ ≤ |t| / d * ‖x‖ + 2 * ‖cut d x‖ := by
  have he : run t x - x =
      run t (x - cut d x) - (x - cut d x) + (run t (cut d x) - cut d x) := by
    rw [map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (away hd _ _) ?_)
  refine (norm_sub_le _ _).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map,two_mul]

theorem action_sub (a b : ℝ) (x : Kin E) :
    ‖run a x - run b x‖ = ‖run (a-b) x - x‖ := by
  rw [← (run b).norm_map (run (a-b) x - x),map_sub,← VolumeSubtract.run_add,
    show b + (a-b) = a by ring]

theorem position_shift (p : ℝ) (x : Kin E) {S : Set ℝ} (hS : MeasurableSet S) :
    ‖ArealWindow.event hS (ArealFourier.fourier (shift p x))‖^2 =
      ‖ArealWindow.event hS (ArealFourier.fourier x)‖^2 := by
  rw [ArealWindow.event_norm_sq,ArealWindow.event_norm_sq]
  apply integral_congr_ae
  filter_upwards [(ArealFourier.fourier_shift_ae p x).filter_mono ae_restrict_le] with k hk
  rw [hk,norm_smul,Weyl.phase_norm,one_mul]

end One

section Family

variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {X : ∀ i, Kin (E i)} {s t : ι → ℝ} {M : ℝ}

theorem shifted (hp : TightPosition u X) (p : ι → ℝ) :
    TightPosition u (fun i => shift (p i) (X i)) := by
  constructor
  · intro ε hε
    obtain ⟨l,hl⟩ := hp.1 ε hε
    refine ⟨l,?_⟩
    filter_upwards [hl] with i hi
    rw [left,position_shift]
    exact hi
  · intro ε hε
    obtain ⟨r,hr⟩ := hp.2 ε hε
    refine ⟨r,?_⟩
    filter_upwards [hr] with i hi
    rw [right,position_shift]
    exact hi

theorem vanishing (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (hp : TightPosition u X)
    (ht : Tendsto t u (𝓝 0)) :
    Tendsto (fun i => ‖run (t i) (X i) - X i‖) u (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,hx⟩ := hp.near_zero hn (show 0 < ε/4 by positivity)
  have hl : Tendsto (fun i => |t i| / d) u (𝓝 0) := by
    simpa only [abs_zero,zero_div] using ht.abs.div_const d
  filter_upwards [hn,hx,hl.eventually_lt_const (half_pos hε)] with i hi he hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  have h₁ := mul_le_of_le_one_right (show 0 ≤ |t i| / d by positivity) hi
  linarith only [action_bound hd (t i) (X i),he,hv,h₁]

theorem vanishing_difference (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (hp : TightPosition u X)
    (ht : Tendsto (fun i => t i - s i) u (𝓝 0)) :
    Tendsto (fun i => ‖run (t i) (X i) - run (s i) (X i)‖) u (𝓝 0) := by
  simp_rw [action_sub]
  exact vanishing hn hp ht

theorem vanishing_shift (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (hp : TightPosition u X)
    (ht : Tendsto t u (𝓝 0)) (p : ι → ℝ) :
    Tendsto (fun i => ‖shift (p i) (run (t i) (X i)) - run (t i) (shift (p i) (X i))‖)
      u (𝓝 0) := by
  have hn' : ∀ᶠ i in u, ‖shift (p i) (X i)‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using hn
  have h := (vanishing hn hp ht).add (vanishing hn' (shifted hp p) ht)
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  refine Eventually.of_forall (fun i => ?_)
  have hb := norm_sub_le_norm_sub_add_norm_sub
    (shift (p i) (run (t i) (X i))) (shift (p i) (X i)) (run (t i) (shift (p i) (X i)))
  rw [← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev (shift (p i) (X i))] at hb
  exact hb

end Family

#print axioms away
#print axioms action_bound
#print axioms action_sub
#print axioms position_shift
#print axioms shifted
#print axioms vanishing
#print axioms vanishing_difference
#print axioms vanishing_shift

end ADM.Gowdy.VolumeDetect
