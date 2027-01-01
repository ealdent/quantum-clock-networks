import GowdyVolumeChart
import GowdyVolumeCurrent
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Construction of regular volume slices in the two-component Hilbert space -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

abbrev Fibre (E F : Type) := WithLp 2 (E × F)

/-- Local two-component data at volume c as a function of log area b. -/
def pair (R : ℝ) (x z : Kin E) (c b : ℝ) : Fibre E F :=
  WithLp.toLp 2 (VolumeChart.f A R 0 x b c,VolumeChart.g G R 0 z b c)

theorem pair_sq (R : ℝ) (x z : Kin E) (c b : ℝ) :
    ‖pair G R x z c b‖^2 = VolumeCurrent.flux A R x z 0 b c :=
  (WithLp.prod_norm_sq_eq_of_L2 _).trans (norm_current G R 0 x z b c)

theorem pair_continuous (R : ℝ) (x z : Kin E) (c : ℝ) :
    Continuous (pair G R x z c) := by
  have hj (u : Kin E) : Continuous (fun b : ℝ => ((0:ℝ),b,c,u)) :=
    continuous_const.prodMk (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hf := (f_joint A R).comp (hj x)
  have hg := (g_joint G R).comp (hj z)
  exact (WithLp.prod_continuous_toLp 2 E F).comp (hf.prodMk hg)

theorem pair_mem (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    MemLp (pair G R x z c) 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq_norm (pair_continuous G R x z c).aestronglyMeasurable).mpr ?_
  simp_rw [pair_sq]
  exact flux_integrable A c hR hz hx hb

def regular (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    Kin (Fibre E F) := (pair_mem G c hR hz hx hb).toLp _

theorem regular_ae (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    ⇑(regular G c hR hz hx hb) =ᵐ[volume] pair G R x z c :=
  (pair_mem G c hR hz hx hb).coeFn_toLp

theorem regular_event (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ‖ArealWindow.event hS (regular G c hR hz hx hb)‖^2 = ((crossing A c).μ x).real S := by
  rw [ArealWindow.event_norm_sq,flux_real A c hR hz hx hb hS]
  apply integral_congr_ae
  filter_upwards [(regular_ae G c hR hz hx hb).filter_mono ae_restrict_le] with b he
  exact (congrArg (fun y => ‖y‖^2) he).trans (pair_sq G R x z c b)

theorem regular_norm (c : ℝ) (hR : 0 ≤ R) (hz : TimesK z x) (hx : Band R x) (hb : Band R z) :
    ‖regular G c hR hz hx hb‖ = ‖x‖ := by
  have h := regular_event G c hR hz hx hb MeasurableSet.univ
  rw [ArealWindow.event_univ,VolumeSpectral.Family.real_univ] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

#print axioms Fibre
#print axioms pair
#print axioms pair_sq
#print axioms pair_continuous
#print axioms pair_mem
#print axioms regular
#print axioms regular_ae
#print axioms regular_event
#print axioms regular_norm

end ADM.Gowdy.VolumeUnitary
