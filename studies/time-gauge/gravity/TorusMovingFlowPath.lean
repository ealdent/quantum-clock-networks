import TorusMovingFlowRegular
import TorusMovingTail

/-! # The comparison controls all individual real coordinates -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : Input} {γ : ℝ → Input}


namespace Segment
variable (q : Segment u a T ε γ)
include q

/-- Both momentum and position can have infinitely many nonzero components.
The constant for an individual component can depend on its Fourier label. -/
theorem path (w : Window u a) (hk : 1 ≤ K)
    (hC : ∀ d ∈ domain s a, ∀ z ∈ domain s a, d.1 = z.1 → Control u d z K) :
    StrongPath T w (detector u T ε γ) (fun t => (γ t).2.1) (fun t => (γ t).2.2) := by
  have hc : ContinuousOn γ (Icc (-T) T) := fun t ht =>
    (q.smooth t (q.in_time (abs_le.mpr ht))).continuousAt.continuousWithinAt
  refine ⟨q.time,q.interval,fun t ht => (norm_fst_le _).trans (q.small t ht),
    fun t ht => (norm_snd_le _).trans (q.small t ht),
    slots_continuous.comp_continuousOn hc.snd.fst,
    slots_continuous.comp_continuousOn hc.snd.snd,?_,?_,?_⟩
  · have hd : (s,(γ 0).2.1,(γ 0).2.2) = γ 0 := Prod.ext q.start.symm rfl
    rw [hd,q.detector_at q.zero (q.scale_at q.zero),energy_self]
  · intro t ht x p hd
    rw [q.detector_at ht (by rfl)]
    exact (hC _ hd _ (q.in_domain ht) (q.scale_at ht).symm).pos
  choose C _ h using slot_bounds w hk hC
  let V : Slots := (fun _ => K,fun i k => C (idx i k))
  refine ⟨V,V,fun t ht x p hd => ?_⟩
  rw [q.detector_at ht (by rfl)]
  have hs := (hC _ hd _ (q.in_domain ht) (q.scale_at ht).symm).shear_slot
  have hv (i : Site) (k : Fin 2) := h (idx i k) _ hd _ (q.in_domain ht) (q.scale_at ht).symm
  exact ⟨⟨fun j => (hs j).1, fun i k => (hv i k).1⟩,
    ⟨fun j => (hs j).2, fun i k => (hv i k).2⟩⟩

#print axioms path

end Segment
end ADM.Quantum.Motion.Moving
