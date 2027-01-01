import TorusShortDatum

/-! # One neighborhood controls the shear and its spectators for every spatial cutoff -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq unitFrame quantumFrame scaled_op
  scaled_symbol rawQ_scale rawP_scale)
open Homogeneous (datum datum_eq)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)

theorem joint (g : Fin 5) {t : ℝ} (ht : |t| ≤ a/4) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (label ρ g t), ∀ J : Section, |sample b ρ ha J z - u.H (datum s g t)| < ε := by
  have hs : |s-s| ≤ a := by simpa using ha.pos.le
  obtain ⟨δ,hd,hg⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact s a).uniformContinuousOn_of_continuous ha.cont) ε he
  let d (z : Labels) := data b ρ ha.pos 1 s z
  have hc : Continuous (fun z => weaken (d z)) :=
    (data_cont b ρ ha.pos s).comp (f:=fun z : Labels => ((1:ℝ),z))
      (continuous_const.prodMk continuous_id)
  have hz : d (label ρ g t) = datum s g t := recover_datum b ρ ha g ht
  have h0 : datum s g t ∈ domain s a := hz ▸ data_mem b ρ ha.pos hs 1 (label ρ g t)
  have hu := (hc.tendsto (label ρ g t)).eventually (Metric.ball_mem_nhds _ hd)
  filter_upwards [hu] with z h J
  have hj := mem_compactSet (retain_mem (data_mem b ρ ha.pos hs 1 z) J)
  rw [← Real.dist_eq]
  refine hg _ hj _ (mem_compactSet h0) ?_
  have hd' : dist (weaken (d z)) (weaken (datum s g t)) < δ := by
    rw [← hz]
    exact h
  have hm := (retain_distance J _ _).trans_lt hd'
  rw [← retain_weak,← retain_weak,retain_datum] at hm
  exact hm

theorem anchor (J : ℝ → Section) (g : Fin 5) {t : ℝ} (ht : |t| ≤ a/4) :
    Center (choosePath b ρ ha J) s (label ρ g t) (u.H (datum s g t)) := by
  refine ⟨fun h => sample b ρ ha (J h),fun _ => sample_meas _ _ _ _,ha.major,
    fun _ => sample_bd _ _ _ _,fun _ => sample_inv _ _ _ _,?_,fun _ hh => sample_eq _ _ _ _ hh⟩
  intro ε he
  let U := {z | ∀ S : Section, |sample b ρ ha S z - u.H (datum s g t)| < ε}
  exact ⟨U,joint b ρ ha g ht he,Eventually.of_forall fun h _ hz => hz (J h)⟩

theorem anchor_zero (J : ℝ → Section) :
    Center (choosePath b ρ ha J) s 0 (u.H (s,0,0)) := by
  simpa using anchor b ρ ha J 0 (t:=0) (by rw [abs_zero]; linarith [ha.pos])

#print axioms joint
#print axioms anchor
#print axioms anchor_zero

end ADM.Quantum.TorusAtlas.Clip.Short
