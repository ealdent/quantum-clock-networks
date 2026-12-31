import SliceWeylBandCompare

/-! # Arbitrarily narrow separated gravitational probes distinguish two evolutions. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Recoil
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm lineFreq)
open Scalar (omega sincTime)
open Smear (Profile)
open Slot
open Fock (Mode)
open scoped InnerProduct Real
variable {δ ε t r x y : ℝ} {p : Profile δ} {q : Profile ε} {k : Momentum}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open Fock (PCore port payloadGround pricedFlow priced_ground priced_core priced_law
  encodeCore imageCore)
set_option synthInstance.maxSize 4500
set_option synthInstance.maxHeartbeats 370000

/-- Divide out only the transverse probe coefficient of each slab.
The support in the normal coordinate is unchanged. -/
def calibrated (p : Profile δ) (x t : ℝ) : ℝ :=
  (commutator p p x 0 t).im / p.a 1 ^ 4

theorem compensated (hd : 0 < δ) (hu : δ ≤ 1) (hδ : δ+δ < distance) :
    let p := Smear.profile hd hu
    ∃ x : ℝ, distance < |Real.sin (x/2)| ∧
      ∀ᶠ t : ℝ in 𝓝[≠] 0,
        δ+δ+|t|/2 < |Real.sin (x/2)| ∧
        Commute (actual p 0 x) (encodeCore.conj (detector p t 0)) ∧
        4 * (Real.sqrt 2 - 1) < calibrated p x t / t ∧
        ¬Commute (actual p 0 x) (actual p t 0) := by
  let p := Smear.profile hd hu
  obtain ⟨x,hx,hv⟩ := full_combined hd hu hδ
  have hp : height < initial (p.combine p) x := by
    simpa only [initial,Smear.Profile.combine_a,pow_two] using hv
  refine ⟨x,hx,?_⟩
  filter_upwards [response p p (hδ.trans hx) hp] with t ht
  refine ⟨ht.1,ht.2.1,?_,ht.2.2.2⟩
  dsimp only [calibrated]
  rw [div_right_comm,lt_div_iff₀ (pow_pos p.one 4)]
  apply lt_of_eq_of_lt _ ht.2.2.1
  rw [gain,Smear.Profile.combine_a,height_eq]
  ring
#print axioms compensated

end Tidal.Recoil

end ADM.Slice
