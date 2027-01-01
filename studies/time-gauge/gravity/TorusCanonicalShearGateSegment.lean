import TorusCanonicalShearGateMixer

/-! # Either sign of physical shear momentum on an exact Einstein segment -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

namespace Counter
open TorusAtlas.Homogeneous (datum datum_eq datum_zero datum_pure local_trajectory initialSpeed
  reading_exact)
open AntiWick.Infinite.Packet (Localized Shear.label)
open ADM.Slice.Kick (packet_start seat_localized pulse_close error_limit)

structure Ray (u : Atlas s c) (a : ℝ) (j : Fin 5) (p T ε : ℝ)
    (γ : ℝ → TorusAtlas.State) : Prop where
  segment : Segment u a T ε γ
  initial : γ 0 = datum s j p
  duration : 0 < T

variable (r : Ray u a j p T ε γ)

include r in
theorem Ray.bound (w : Window u a) (ht : |t| ≤ T) :
    |pointer u a γ j t| ≤ 1/4 := by
  rw [pointer,TorusAtlas.Homogeneous.signal,
    reading_exact (r.segment.solution.inside t (abs_lt.mp (ht.trans_lt r.segment.margin))),
    abs_mul,abs_of_pos (inv_pos.mpr w.pos),inv_mul_le_iff₀ w.pos]
  have h := Osgood.hom_center ((norm_fst_le _).trans (r.segment.small _ ht)) j
  rw [show a * (1/4) = a/4 by ring]
  exact h

include r in
theorem Ray.label (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Motion.label β ρ γ 0 = AntiWick.Infinite.Packet.Shear.label j (ADM.Slice.Kick.start ρ p) := by
  funext i
  rcases i with g|⟨i,k⟩
  · rw [Motion.label,AntiWick.Infinite.Packet.Chart.canonical_eq,r.initial,datum_eq]
    by_cases he : g = j
    · subst g
      apply Complex.ext <;> simp [AntiWick.Infinite.Packet.Shear.label,ADM.Slice.Kick.start,
        TorusAtlas.Clip.encode,AntiWick.Infinite.Packet.Chart.unitFrame,-Complex.ofReal_div]
    · have hn : (Sum.inl g : AllMode) ≠ Sum.inl j := by simpa
      apply Complex.ext <;> simp [AntiWick.Infinite.Packet.Shear.label,Pi.single_eq_of_ne hn,
        TorusAtlas.Clip.encode,Pi.single_eq_of_ne he]
  · rw [r.segment.no_wave β ρ (by simpa using r.duration.le)]
    simp [AntiWick.Infinite.Packet.Shear.label]

include r in
theorem Ray.launch (ha : 0 < a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Localized (Motion.label β ρ γ 0) (fun h => pulse a ρ j h p vacuum) := by
  have h₀ : Localized (Motion.label β ρ γ 0) (fun h => ADM.Slice.Kick.packet ρ j h p) := by
    simp_rw [r.label β ρ,packet_start]
    exact seat_localized j _
  refine AntiWick.Infinite.Packet.Capped.localized_of_close h₀
    (fun _ _ => (pulse_norm _ _ _ _ _ _).trans vacuum_unit) ?_
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ (error_limit a ρ p)
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [norm_sub_rev]
  have hv := pulse_close ha ρ j hh p
  have hv0 := le_trans (norm_nonneg _) hv
  unfold ADM.Slice.Kick.error
  linarith only [hv,hv0]

#print axioms Ray.launch
#print axioms Ray.bound
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
