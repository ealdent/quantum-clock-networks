import TorusInsideWaveVertex
import TorusShortStable

/-! # A common center for the continuum and every section containing the triangle -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.InsideWave
open Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (band)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a d x y z : ℝ} {u : Atlas s c} {i j k : Site}

open Short (Section retain retain_mem retain_weak retain_distance choosePath
  sample sample_meas sample_bd sample_inv sample_eq Center)
variable {b : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ha : Window u a}

/-- The continuum always qualifies. A finite section must retain all three sites. -/
abbrev Covers (i j k : Site) (J : Section) : Prop := ∀ S, J = some S → sites i j k ⊆ S

theorem Vertex.retained (v : Vertex ha b ρ i j k d x y z) {J : Section} (hJ : Covers i j k J) :
    retain J (datum s i j k d x y z) = datum s i j k d x y z := by
  cases J with
  | none => rfl
  | some S => exact v.cutoff (hJ S rfl)

theorem Vertex.sample_eq (v : Vertex ha b ρ i j k d x y z) {J : Section} (hJ : Covers i j k J) :
    sample b ρ ha J (label b ρ i j k d x y z) = energy u i j k d x y z := by
  rw [sample,v.recover,v.retained hJ,energy]

/-- A single neighborhood works for all sections containing the three waves. -/
theorem Vertex.joint (v : Vertex ha b ρ i j k d x y z) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in 𝓝 (label b ρ i j k d x y z), ∀ J : Section, Covers i j k J →
      |sample b ρ ha J w - energy u i j k d x y z| < ε := by
  have hs : |s-s| ≤ a := by simpa using ha.pos.le
  obtain ⟨δ,hd,hg⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact s a).uniformContinuousOn_of_continuous ha.cont) ε he
  let D := data b ρ ha.pos 1 s
  have hc : Continuous (fun w => weaken (D w)) :=
    (data_cont b ρ ha.pos s).comp (f:=fun w : Labels => ((1:ℝ),w))
      (continuous_const.prodMk continuous_id)
  have h0 : datum s i j k d x y z ∈ domain s a :=
    v.recover ▸ data_mem b ρ ha.pos hs 1 (label b ρ i j k d x y z)
  have hu := (hc.tendsto (label b ρ i j k d x y z)).eventually (Metric.ball_mem_nhds _ hd)
  filter_upwards [hu] with w hw J hJ
  have hj := mem_compactSet (retain_mem (data_mem b ρ ha.pos hs 1 w) J)
  rw [← Real.dist_eq]
  refine hg _ hj _ (mem_compactSet h0) ?_
  have hd' : dist (weaken (D w)) (weaken (datum s i j k d x y z)) < δ := by
    rw [← v.recover]
    exact hw
  have hm := (retain_distance J _ _).trans_lt hd'
  rw [← retain_weak,← retain_weak,v.retained hJ] at hm
  exact hm

/-- The section can change arbitrarily with h once it includes the triangle. -/
theorem Vertex.center (v : Vertex ha b ρ i j k d x y z) (J : ℝ → Section)
    (hJ : ∀ᶠ h in 𝓝[>] (0:ℝ), Covers i j k (J h)) :
    Center (choosePath b ρ ha J) s (label b ρ i j k d x y z) (energy u i j k d x y z) := by
  refine ⟨fun h => sample b ρ ha (J h),fun _ => sample_meas _ _ _ _,ha.major,
    fun _ => sample_bd _ _ _ _,fun _ => sample_inv _ _ _ _,?_,fun _ hh => Short.sample_eq _ _ _ _ hh⟩
  intro ε he
  let U := {w | ∀ K : Section, Covers i j k K →
    |sample b ρ ha K w - energy u i j k d x y z| < ε}
  exact ⟨U,v.joint he,hJ.mono fun h hh _ hw => hw (J h) hh⟩

theorem Vertex.continuum (v : Vertex ha b ρ i j k d x y z) :
    Center (choosePath b ρ ha (fun _ => none)) s
      (label b ρ i j k d x y z) (energy u i j k d x y z) :=
  v.center _ (Eventually.of_forall fun _ _ h => nomatch h)

theorem Vertex.section_center (v : Vertex ha b ρ i j k d x y z) {S : Finset Site}
    (hS : sites i j k ⊆ S) :
    Center (choosePath b ρ ha (fun _ => some S)) s
      (label b ρ i j k d x y z) (energy u i j k d x y z) := by
  apply v.center
  exact Eventually.of_forall fun _ _ h => (Option.some.inj h) ▸ hS

#print axioms Vertex.retained
#print axioms Vertex.sample_eq
#print axioms Vertex.joint
#print axioms Vertex.center
#print axioms Vertex.continuum
#print axioms Vertex.section_center
end ADM.Quantum.TorusAtlas.Clip.InsideWave
