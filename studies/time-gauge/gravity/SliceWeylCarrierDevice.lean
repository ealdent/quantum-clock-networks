import SliceWeylCarrier

/-! # Compare the actual physical and kinematic proper-frame device commutators. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000
open Quantum.LatticeTT (turn pol)
open scoped ComplexConjugate
set_option maxRecDepth 3000
open Slot
open WaveSharp (angle_sub angle_neg angle_add)
variable {ε r : ℝ} {q : Profile ε} {u v : Slot}
open Quantum.HJ.Flow
open DeSitter (eta)
open Fock (Core embed six)
open Quantum.AntiWick.Infinite (neutral)
namespace Carrier

variable {K : Set (ℝ × ℝ)} {h b : ℝ}

/-- An electric or magnetic reading on the physical image domain. -/
def device (R : ℕ) (p : Profile δ) (c h : ℝ) (u : Slot) (x : X) (t : ℝ) :
    Module.End ℂ ↥(six.live R) :=
  (scale c h t : ℂ) • (six.free R (-eta c t) *
    six.observe R (packet p u 0 x) (packet_sum p u 0 x) (packet_zero p u 0 x) *
    six.free R (eta c t))

theorem device_bracket (R : ℕ) (p : Profile δ) (q : Profile ε) (c h : ℝ)
    (u v : Slot) (x y : X) (a : Core) (z : ℝ × ℝ) :
    ((device R p c h u x z.1 * device R q c h v y z.2 -
      device R q c h v y z.2 * device R p c h u x z.1) (six.identify R a)).val =
      tetrad R p q c h u v x y a z := by
  simp only [device,Module.End.mul_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_smul,smul_smul,Submodule.coe_sub,Submodule.coe_smul_of_tower,tetrad,bracket,
    smul_sub,factor,Complex.ofReal_mul]
  rw [mul_comm (scale c h z.2 : ℂ) (scale c h z.1 : ℂ)]
  rfl

theorem device_limit (p : Profile δ) (q : Profile ε) (c : ℝ) (hh : 0 ≤ h) (u v : Slot)
    (x y : X) (a : Core) (hK : IsCompact K) (hb : 0 < b) :
    ∀ᶠ R : ℕ in atTop, ∀ z ∈ K,
      ‖((device R p c h u x z.1 * device R q c h v y z.2 -
          device R q c h v y z.2 * device R p c h u x z.1) (six.identify R a)).val -
        (six.identify R ((tidal p c hh u z.1 x * tidal q c hh v z.2 y -
          tidal q c hh v z.2 y * tidal p c hh u z.1 x) a)).val‖ < b := by
  filter_upwards [uniform_tetrad p q c h u v x y a hK hb] with R hR z hz
  rw [device_bracket,tidal_ccr,LinearMap.smul_apply,Module.End.one_apply,map_smul,
    Submodule.coe_smul_of_tower]
  exact hR z hz

#print axioms device_bracket
#print axioms device_limit

end Carrier
end Tidal

end ADM.Slice
