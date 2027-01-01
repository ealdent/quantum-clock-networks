import GowdyVolumeUVGenerator
import GowdyVolumeUVSingle

/-! # Stability of strict detector turns and regularity under momentum projections -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open MeasureTheory History
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

open ArealWindow (event event_ae)

/-- Strict turns persist for any pointwise convergent family of scalar curves.
Only the values at the five witnessing times are needed. -/
theorem Turns.eventually {ι : Type*} {l : Filter ι} {p : ℝ → ℝ} {q : ι → ℝ → ℝ}
    {B A C : ℝ} (ht : Turns p B A C)
    (hq : ∀ t : ℝ, Tendsto (fun i => q i t) l (𝓝 (p t))) :
    ∀ᶠ i in l, Turns (q i) B A C := by
  obtain ⟨h₁,h₂,t,s,hBt,htA,hAs,hsC,h₃,h₄⟩ := ht
  filter_upwards [(hq A).eventually_lt (hq B) h₁,(hq C).eventually_lt (hq A) h₂,
    (hq t).eventually_lt (hq A) h₃,(hq A).eventually_lt (hq s) h₄] with i hi hj hk hl
  exact ⟨hi,hj,t,s,hBt,htA,hAs,hsC,hk,hl⟩

/-- Geometric threshold probability along the regular orbit. -/
def reading (s A c : ℝ) (x : State) (b : ℝ) : ℝ := geo b (orbit s A x b) c

theorem reading_joint (s A c : ℝ) :
    Continuous (fun p : State × ℝ => reading s A c p.1 p.2) := by
  have hu := (regularHistory s).joint.comp
    (show Continuous (fun p : State × ℝ => (A,p.2,p.1)) by fun_prop)
  have hw := frame_symm_joint.comp
    ((show Continuous (fun p : State × ℝ => p.2) from continuous_snd).prodMk hu)
  have h := (VolumeUVCdf.cdf_joint (E := Radiation)).comp
    (hw.prodMk (continuous_const (y := c)))
  simpa only [Function.comp_def,regularHistory_apply,reading,geo] using h

theorem reading_continuous (s A c : ℝ) (x : State) : Continuous (reading s A c x) := by
  have h := (reading_joint s A c).comp
    (show Continuous (fun b : ℝ => (x,b)) by fun_prop)
  simpa only [Function.comp_def] using h

theorem reading_tendsto {ι : Type*} {l : Filter ι} {x : State} {y : ι → State}
    (hy : Tendsto y l (𝓝 x)) (s A c b : ℝ) :
    Tendsto (fun i => reading s A c (y i) b) l (𝓝 (reading s A c x b)) := by
  have h := ((reading_joint s A c).tendsto (x,b)).comp
    (hy.prodMk_nhds (tendsto_const_nhds (x := b)))
  simpa only [Function.comp_def] using h

/-- Every measurable momentum projection commutes with regular-frame evolution. -/
theorem orbit_event (s A : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (x : State) (b : ℝ) :
    orbit s A (event hS x) b = event hS (orbit s A x b) := by
  unfold orbit
  apply Lp.ext
  filter_upwards [inFrame_ae (fun t => s*t) A b (event hS x),
    inFrame_ae (fun t => s*t) A b x,event_ae hS x,
    event_ae hS (inFrame (fun t => s*t) A b x)] with k h₁ h₂ h₃ h₄
  rw [h₁,h₃,h₄]
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk,indicator_of_mem hk,h₂]
  · rw [indicator_of_notMem hk,indicator_of_notMem hk,map_zero,smul_zero]

theorem allData_event {s A : ℝ} {S : Set ℝ} (hS : MeasurableSet S) (x : State)
    (hx : x ∈ allData s A) : event hS x ∈ allData s A := by
  rw [mem_allData] at hx ⊢
  rw [funext (orbit_event s A hS x)]
  exact (((event (E := Radiation) hS).restrictScalars ℝ).differentiable.comp hx)

#print axioms Turns.eventually
#print axioms reading
#print axioms reading_joint
#print axioms reading_continuous
#print axioms reading_tendsto
#print axioms orbit_event
#print axioms allData_event

end ADM.Gowdy.VolumeUV
