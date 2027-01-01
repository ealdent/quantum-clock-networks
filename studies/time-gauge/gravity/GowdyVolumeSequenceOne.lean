import GowdyVolumeSequenceError

/-! # A single sharp measurement preserves the packet sector asymptotically -/
noncomputable section
namespace ADM.Gowdy.VolumeSequence
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History VolumeProp VolumeFlow VolumeChannel VolumeCrossing
open Set MeasureTheory ArealWindow
open ArealFourier (tensor tensor_sub tensor_norm)
open scoped InnerProductSpace ENNReal
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
variable {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s : ℕ → ℝ} {d : ℝ → ℝ}

/-- Only each fixed test and each fixed input are required.
The corresponding limiting effects are sharp on the scalar space. -/
def Matches (A : ∀ n, Model (E n)) (v : ∀ n, E n) (s : ℕ → ℝ) (d : ℝ → ℝ) : Prop :=
  ∀ (e : Test) (g : Weyl.H), Tendsto
    (fun n => ‖project (A n) e (encode (s n) (v n) g)‖^2)
    atTop (𝓝 (law g (window d e)).toReal)

theorem matches_of_tracking (hu : ∀ b, Tracks A v s (fun _ => b) (fun _ => d b))
    (hv : ∀ n, ‖v n‖ = 1) : Matches A v s d := by
  intro e g
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(hu e.b).uniform_law hv (Weyl.fourier.symm g) hε] with n hn
  have ht := hn e.S e.measurable
  rw [law_apply e.measurable,ENNReal.toReal_ofReal (sq_nonneg _),
    LinearIsometryEquiv.apply_symm_apply] at ht
  rw [Real.dist_eq,project_norm]
  exact ht

theorem Matches.zero (h : Matches A v s d) (e : Test) (g : Weyl.H)
    (hz : law g (window d e) = 0) :
    Tendsto (fun n => ‖project (A n) e (encode (s n) (v n) g)‖) atTop (𝓝 0) := by
  have hl := (h e g).sqrt
  simpa only [hz,ENNReal.toReal_zero,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using hl

theorem Matches.one (h : Matches A v s d) (e : Test) (g : Weyl.H) :
    Tendsto (fun n => ‖project (A n) e (encode (s n) (v n) g) -
      encode (s n) (v n) (event (measurable d e) g)‖) atTop (𝓝 0) := by
  have hz := scalar_zero d e g
  have hu := (h.zero e _ hz.1).add (h.zero e.neg _ hz.2)
  rw [zero_add] at hu
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => project_error (A n) e _ _ _ _) hu

#print axioms Matches
#print axioms matches_of_tracking
#print axioms Matches.zero
#print axioms Matches.one

end ADM.Gowdy.VolumeSequence
