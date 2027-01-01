import SliceWeylOneGraviton

/-! # Vanishing of the equal-number matrix elements of a field -/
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
open WaveSharp
open WaveSharp.Particles (ket ket_coeff)
open Bounded (meter meter_exact ground_below Below)
open Quantum.AntiWick (basis basis_left)

theorem equal_number {a : Mode → ℂ} (ha : Summable (fun m => ‖a m‖^2))
    {μ ν : Occ} (h : μ.card = ν.card) : j (field a ha (ket μ)) ν = 0 := by
  rw [← basis_left]
  have hs := (Particles.term_sum (reindex_sum ha) (ket μ)).hasSum.mapL
    (innerSL ℂ (basis Momentum ν))
  refine hs.unique (hasSum_zero.congr_fun fun k => ?_)
  change ⟪basis Momentum ν,Particles.term (reindex a) k (ket μ)⟫_ℂ = 0
  have hne : k ::ₘ ν ≠ μ := by
    intro e
    have he := congrArg Multiset.card e
    rw [Multiset.card_cons] at he
    omega
  rw [basis_left,Particles.term,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
    lp.coeFn_smul,Pi.smul_apply,Particles.lower_apply,ket_coeff,if_neg hne,mul_zero,
    smul_zero,add_zero,Particles.raise_apply]
  by_cases hm : k ∈ ν
  · have hn : ν.erase k ≠ μ := by
      intro e
      have he := congrArg Multiset.card (Multiset.cons_erase hm)
      rw [e,Multiset.card_cons] at he
      omega
    rw [ket_coeff,if_neg hn,mul_zero,smul_zero]
  rw [Multiset.count_eq_zero.mpr hm]
  simp [Particles.amp]

theorem ground_meter (p : Profile δ) (b : Slot) (t : ℝ) (y : X) :
    ⟪embed ground,meter 2 p b t y (embed ground)⟫_ℂ = 0 := by
  rw [meter_exact p b t y ground_below (by decide),←incl.inner_map_map]
  change ⟪basis Momentum 0,j (field _ (packet_sum p b t y) (ket 0))⟫_ℂ = 0
  rw [basis_left,equal_number _ rfl]

def quantum (m : Mode) (hm : m.1 ≠ 0) : Core :=
  ⟨oneGraviton m hm,(ket {code m}).property⟩

theorem below_one (m : Mode) (hm : m.1 ≠ 0) : Below 1 (quantum m hm) := by
  intro μ hμ
  change j (ket {code m}) μ = 0
  rw [ket_coeff,if_neg]
  intro h
  simp [h] at hμ

theorem one_one_meter (p : Profile δ) (b : Slot) (t : ℝ) (y : X)
    (m l : Mode) (hm : m.1 ≠ 0) (hl : l.1 ≠ 0) :
    ⟪oneGraviton m hm,meter 2 p b t y (oneGraviton l hl)⟫_ℂ = 0 := by
  rw [oneGraviton_coeff]
  change incl (meter 2 p b t y (embed (quantum l hl))) _ = _
  rw [meter_exact p b t y (below_one l hl) le_rfl]
  exact equal_number (packet_sum p b t y) (μ := {code l}) (ν := {code m}) rfl

#print axioms equal_number
#print axioms ground_meter
#print axioms below_one
#print axioms one_one_meter

end Fock

end ADM.Slice.Tidal
