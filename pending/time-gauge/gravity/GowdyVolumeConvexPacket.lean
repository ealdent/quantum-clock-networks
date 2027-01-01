import GowdyVolumeConvexScalar
import GowdyVolumeConvexInvariant
import GowdyVolumeAccelClock

/-! # The acceleration of arbitrary signed-scale packets

The exceptional set of scales for a vanishing acceleration can be
chosen independently of the time throughout an open interval. This
lets the invariant-subspace criterion apply almost everywhere.
-/
noncomputable section
namespace ADM.Gowdy.VolumeConvex
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open VolumeAccel
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Model E} {T V : E →L[ℂ] E}

open History VolumeFlow VolumeTrace MeasureTheory
open ArealFourier (fourier)
variable {R : ℝ} {x z : Kin E}

/-- The packet takes values in the invariant kernel almost everywhere. -/
def NullPacket (T V : E →L[ℂ] E) (z : Kin E) : Prop :=
  ∀ᵐ k : ℝ, z k ∈ nullSpace T V

omit [CompleteSpace E] in
theorem nullPacket_iff (T V : E →L[ℂ] E) (hz : TimesK z x) :
    NullPacket T V x ↔ NullPacket T V z := by
  constructor
  · intro hx
    have hn : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn,hz,hx] with k hk he h
    have h' := (nullSpace T V).smul_mem (k:ℂ)⁻¹ h
    rwa [← he,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hk)] at h'
  intro hv
  filter_upwards [hv,hz] with k h he
  rw [← he]
  exact (nullSpace T V).smul_mem _ h

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
private theorem simultaneous {I : Set ℝ} (f : ℝ → ℝ → E)
    (hc : ∀ k, Continuous (f k)) (hz : ∀ t ∈ I, ∀ᵐ k : ℝ, f k t = 0) :
    ∀ᵐ k : ℝ, ∀ t ∈ I, f k t = 0 := by
  obtain ⟨S,hS,hd⟩ := TopologicalSpace.exists_countable_dense I
  have hm : ∀ᵐ k : ℝ, ∀ u ∈ S, f k u.val = 0 :=
    (ae_ball_iff hS).mpr fun u _ => hz u u.property
  filter_upwards [hm] with k hk t ht
  have he : EqOn (fun u : I => f k u.val) (fun _ => (0:E)) S := fun _ hu => hk _ hu
  exact he.closure ((hc k).comp continuous_subtype_val) continuous_const (hd ⟨t,ht⟩)

variable (h : Split A T V)
include h

theorem Split.packet_acceleration (a b : ℝ) (z : Kin E) :
    packetAcceleration A a z b =
      2 * Real.exp (2*b) * ∫ k : ℝ, mean V (U A k a b (z k)) := by
  rw [packetAcceleration,direct_mean]
  simp only [h.numerator_mean,integral_const_mul]

theorem Split.packet_nonneg (a b : ℝ) (z : Kin E) : 0 ≤ packetAcceleration A a z b := by
  rw [packetAcceleration,direct_mean]
  exact integral_nonneg fun _ => h.numerator_nonneg _ _

theorem Split.packet_zero_iff (a b : ℝ) (z : Kin E) :
    packetAcceleration A a z b = 0 ↔ ∀ᵐ k : ℝ, V (U A k a b (z k)) = 0 := by
  have hn : 0 ≤ (fun k : ℝ => mean V (U A k a b (z k))) := fun _ => h.V_pos _
  rw [h.packet_acceleration,mul_eq_zero,or_iff_right (show 2 * Real.exp (2*b) ≠ 0 by positivity),
    integral_eq_zero_iff_of_nonneg hn (direct_mean_integrable A a b z V)]
  exact eventually_congr (Eventually.of_forall fun _ => mean_zero_iff h.V_sa h.V_pos _)

theorem Split.packet_null (a b : ℝ) (hz : NullPacket T V z) :
    packetAcceleration A a z b = 0 := by
  apply (h.packet_zero_iff a b z).mpr
  filter_upwards [hz] with k hk
  exact nullSpace_zero (h.evolve_null hk k a b)

theorem Split.packet_flat_interval (a : ℝ) (z : Kin E) {l r : ℝ} (hlr : l < r) :
    (∀ t ∈ Ioo l r, packetAcceleration A a z t = 0) ↔ NullPacket T V z := by
  refine ⟨fun h₀ => ?_,fun hz t _ => h.packet_null a t hz⟩
  have hc (k : ℝ) : Continuous (fun t => V (U A k a t (z k))) :=
    V.continuous.comp (continuous_iff_continuousAt.mpr fun t =>
      (VolumeProp.derivative A k a t (z k)).continuousAt)
  have hz := simultaneous (I := Ioo l r) _ hc
    (fun t ht => (h.packet_zero_iff a t z).mp (h₀ t ht))
  have hn : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hz,hn] with k hk he
  exact h.null_of_interval he hlr hk

theorem Split.packet_monotone (a : ℝ) (x z : Kin E) :
    Monotone (packetVelocity A a x z) := by
  apply monotone_of_deriv_nonneg
  · exact fun t => (packet_derivative h.expansion a t x z).differentiableAt
  intro t
  rw [(packet_derivative h.expansion a t x z).deriv]
  exact h.packet_nonneg a t z

#print axioms NullPacket
#print axioms nullPacket_iff
#print axioms Split.packet_acceleration
#print axioms Split.packet_nonneg
#print axioms Split.packet_zero_iff
#print axioms Split.packet_null
#print axioms Split.packet_flat_interval
#print axioms Split.packet_monotone

end ADM.Gowdy.VolumeConvex
