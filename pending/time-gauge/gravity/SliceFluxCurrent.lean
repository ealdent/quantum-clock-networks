import SliceFluxPolarization

/-! # The spin-two flux through any time graph -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
theorem characteristic (hp : p ≠ 0) (a : Fin 2) (B : Polarization) :
    radial p (transfer (plane p a) B) = freq p * energy (plane p a) B := by
  simp only [radial,transfer,mul_add,Finset.sum_add_distrib,sum_turn]
  rw [first_curl hp,pair_comm _ B.2,pair_mul,pair_comm B.2,turn_skew,
    second_curl hp,pair_mul,pair_comm B.1,energy]
  ring

/-- The two plane waves may have opposite wavevectors, equal frequencies
    or different polarizations. No radiative mode has been discarded. -/
theorem mode_flux (T : R) (hp : p ≠ 0) (hq : q ≠ 0)
    (a b : Fin 2) (r s : ℝ) :
    avg (face T (energy (plane p a) (plane q b)) (transfer (plane p a) (plane q b)) *
      (C T (freq p) p r * C T (freq q) q s)) =
      if p = q ∧ a = b then 2 * Real.cos (r-s) else 0 := by
  have hq' := characteristic hq b (plane p a)
  rw [transfer_sym,energy_sym] at hq'
  have h := orthogonality T hp hq r s _ _ (characteristic hp a (plane q b)) hq'
  by_cases e : p = q
  · subst q
    rw [if_pos rfl] at h
    rw [energy_plane hp] at h ⊢
    by_cases g : a = b
    · rw [if_pos g] at h ⊢
      rw [if_pos ⟨rfl,g⟩]
      linarith only [h]
    rw [if_neg g] at h ⊢
    rw [if_neg (fun e => g e.2)]
    linarith only [h]
  rw [if_neg e] at h
  rw [if_neg (fun f => e f.1)]
  linarith only [h]

#print axioms characteristic
#print axioms mode_flux

end ADM.Slice.GraphFlux
