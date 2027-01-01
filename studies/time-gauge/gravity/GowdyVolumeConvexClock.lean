import GowdyVolumeConvexPacket

/-! # Convexity and rigidity of the actual volume readout

The clock here is the first moment of the evolved Fourier probability
law. No product structure of the scale and wave state is required.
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

variable (h : Split A T V) (a : ℝ) (hR : 0 ≤ R)
  (hz : TimesK z x) (hx : Band R x) (hb : Band R z) (hf : First (fourier x))
include h hR hz hx hb hf

theorem Split.clock_rate :
    deriv (clock A a x) = packetVelocity A a x z :=
  funext fun t => (clock_derivative h.expansion a t hR hz hx hb hf).deriv

theorem Split.clock_acceleration (b : ℝ) :
    deriv (deriv (clock A a x)) b =
      2 * Real.exp (2*b) * ∫ k : ℝ, mean V (U A k a b (z k)) := by
  rw [(clock_second h.expansion a b hR hz hx hb hf).deriv,h.packet_acceleration]

theorem Split.clock_zero_iff (b : ℝ) :
    deriv (deriv (clock A a x)) b = 0 ↔ ∀ᵐ k : ℝ, V (U A k a b (z k)) = 0 := by
  rw [(clock_second h.expansion a b hR hz hx hb hf).deriv,h.packet_zero_iff]

theorem Split.clock_convex : ConvexOn ℝ univ (clock A a x) := by
  refine convexOn_univ_of_deriv2_nonneg
    (fun t => (clock_derivative h.expansion a t hR hz hx hb hf).differentiableAt)
    (fun t => (clock_second h.expansion a t hR hz hx hb hf).differentiableAt) ?_
  intro t
  change 0 ≤ deriv (deriv (clock A a x)) t
  rw [(clock_second h.expansion a t hR hz hx hb hf).deriv]
  exact h.packet_nonneg a t z

theorem Split.clock_affine (hn : NullPacket T V x) : AffineOn univ (clock A a x) := by
  refine affine_univ_of_second_zero
    (fun t => (clock_derivative h.expansion a t hR hz hx hb hf).differentiableAt)
    (fun t => (clock_second h.expansion a t hR hz hx hb hf).differentiableAt) ?_
  intro t
  rw [(clock_second h.expansion a t hR hz hx hb hf).deriv]
  exact h.packet_null a t ((nullPacket_iff T V hz).mp hn)

theorem Split.clock_flat_interval {l r : ℝ} (hlr : l < r)
    (he : ∀ t ∈ Ioo l r, deriv (deriv (clock A a x)) t = 0) :
    NullPacket T V x := by
  apply (nullPacket_iff T V hz).mpr
  apply (h.packet_flat_interval a z hlr).mp
  intro t ht
  rw [← (clock_second h.expansion a t hR hz hx hb hf).deriv]
  exact he t ht

theorem Split.clock_affine_iff {l r : ℝ} (hlr : l < r) :
    AffineOn (Icc l r) (clock A a x) ↔ NullPacket T V x := by
  refine ⟨fun h₀ => h.clock_flat_interval a hR hz hx hb hf hlr ?_,
    fun hn => (h.clock_affine a hR hz hx hb hf hn).mono (subset_univ _)⟩
  exact fun t ht => h₀.second_zero (Icc_mem_nhds ht.1 ht.2)

/-- The exceptional null set can be chosen once for all evolved times. -/
theorem Split.clock_rigidity {l r : ℝ} (hlr : l < r)
    (ha : AffineOn (Icc l r) (clock A a x)) :
    ∀ᵐ k : ℝ, ∀ t : ℝ, V (U A k a t (x k)) = 0 ∧ V (U A k a t (z k)) = 0 := by
  have hn := (h.clock_affine_iff a hR hz hx hb hf hlr).mp ha
  filter_upwards [hn,(nullPacket_iff T V hz).mp hn] with k h₁ h₂ t
  exact ⟨nullSpace_zero (h.evolve_null h₁ k a t),nullSpace_zero (h.evolve_null h₂ k a t)⟩

theorem Split.clock_strict (hn : ¬ NullPacket T V x) :
    StrictConvexOn ℝ univ (clock A a x) := by
  refine strict_of_no_flat_interval
    (fun t => (clock_derivative h.expansion a t hR hz hx hb hf).differentiableAt) ?_
    (fun _ _ hlr he => hn (h.clock_flat_interval a hR hz hx hb hf hlr he))
  rw [h.clock_rate a hR hz hx hb hf]
  exact h.packet_monotone a x z

theorem Split.clock_dichotomy :
    AffineOn univ (clock A a x) ∨ StrictConvexOn ℝ univ (clock A a x) := by
  by_cases hn : NullPacket T V x
  · exact Or.inl (h.clock_affine a hR hz hx hb hf hn)
  exact Or.inr (h.clock_strict a hR hz hx hb hf hn)

#print axioms Split.clock_rate
#print axioms Split.clock_acceleration
#print axioms Split.clock_zero_iff
#print axioms Split.clock_convex
#print axioms Split.clock_affine
#print axioms Split.clock_flat_interval
#print axioms Split.clock_affine_iff
#print axioms Split.clock_rigidity
#print axioms Split.clock_strict
#print axioms Split.clock_dichotomy

end ADM.Gowdy.VolumeConvex
