import GowdyVolumeDriftMass

/-! # Uniform asymptotics in varying Hilbert spaces -/
noncomputable section
namespace ADM.Gowdy.VolumeDrift
open History Filter MeasureTheory Set VolumeFlow VolumePack VolumeTight
open ArealFourier (fourier)
open ArealFree (W)
open Weyl (phase)
open VolumeSubtract (mass run)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {X : ∀ i, Kin (E i)} {s t : ι → ℝ} {d ε : ℝ}


theorem error_limit (hs : Tendsto s u atTop)
    (hd : Tendsto (fun i => t i / s i ^ 2) u (𝓝 d)) :
    Tendsto (fun i => 2*|t i / s i ^ 2| / s i + |t i / s i ^ 2-d|/(2*Real.pi)) u (𝓝 0) := by
  have h₁ := (hd.abs.const_mul 2).div_atTop hs
  have h₂ := (hd.sub_const d).abs.div_const (2*Real.pi)
  simpa only [sub_self,abs_zero,zero_div,add_zero] using h₁.add h₂

theorem uniform (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (hd : Tendsto (fun i => t i / s i ^ 2) u (𝓝 d))
    (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ c : ℝ, |mass c (run (t i) (X i)) - mass (c-d) (X i)| < ε := by
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hx,hn,
    (error_limit hs hd).eventually_lt_const hε] with i hi hiX hin he c
  exact (mass_approx hi hiX hin (t i) d c).trans_lt he

theorem uniform_limit (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (hd : Tendsto (fun i => t i / s i ^ 2) u (𝓝 d)) :
    TendstoUniformly (fun i c => mass c (run (t i) (X i)) - mass (c-d) (X i)) (fun _ => 0) u := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [uniform hs hx hn hd hε] with i hi c
  rw [dist_comm,Real.dist_eq,sub_zero]
  exact hi c

theorem pointwise (hs : Tendsto s u atTop) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (hd : Tendsto (fun i => t i / s i ^ 2) u (𝓝 d))
    (c : ℝ) :
    Tendsto (fun i => mass c (run (t i) (X i)) - mass (c-d) (X i)) u (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform hs hx hn hd hε] with i hi
    rw [Real.dist_eq,sub_zero]
    exact hi c


#print axioms error_limit
#print axioms uniform
#print axioms uniform_limit
#print axioms pointwise
end ADM.Gowdy.VolumeDrift
