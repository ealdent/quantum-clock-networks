import SliceWeylLines
import SliceWeylBounded

/-! # Spectral amplitudes produced from the radiative vacuum -/
noncomputable section
namespace ADM.Slice.Tidal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega)
open Projector
open Smear (Profile)
open Slot
variable {δ t : ℝ} {p : Profile δ} {k : Momentum} {b : Slot}

namespace Fock
open WaveSharp.Particles (ket ket_unit)
open Bounded (meter meter_exact ground_below)

def oneGraviton (m : Mode) (hm : m.1 ≠ 0) : Space :=
  ⟨j (ket {code m}),ket_mem (by
    rintro ⟨k,hk,hz⟩
    rw [Multiset.mem_singleton.mp hk,code.symm_apply_apply] at hz
    exact hm hz)⟩

theorem oneGraviton_norm (m : Mode) (hm : m.1 ≠ 0) : ‖oneGraviton m hm‖ = 1 :=
  ket_unit _

theorem oneGraviton_coeff (m : Mode) (hm : m.1 ≠ 0) (v : Space) :
    ⟪oneGraviton m hm,v⟫_ℂ = incl v (code m ::ₘ 0) := by
  rw [← incl.inner_map_map]
  exact Quantum.AntiWick.basis_left _ _

theorem oneGraviton_field (p : Profile δ) (b : Slot) (t : ℝ) (y : X)
    (m : Mode) (hm : m.1 ≠ 0) :
    ⟪oneGraviton m hm,embed (read p b t y ground)⟫_ℂ = packet p b t y m := by
  rw [oneGraviton_coeff]
  exact vacuum_coeff (packet_sum p b t y) m

theorem oneGraviton_meter {N : ℕ} (hn : 1 ≤ N) (p : Profile δ) (b : Slot) (t : ℝ) (y : X)
    (m : Mode) (hm : m.1 ≠ 0) :
    ⟪oneGraviton m hm,meter N p b t y (embed ground)⟫_ℂ = packet p b t y m := by
  rw [meter_exact p b t y ground_below hn,oneGraviton_field]



#print axioms oneGraviton_norm
#print axioms oneGraviton_coeff
#print axioms oneGraviton_field
#print axioms oneGraviton_meter

end Fock

end ADM.Slice.Tidal
