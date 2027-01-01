import SliceFluxConserve

/-! # The two physical spin-two polarizations form a paired curl system -/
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
/-- Real electric and magnetic components in the marked tetrad, after
    stripping off the common scale factor. -/
abbrev Polarization := Tensor ℝ × Tensor ℝ

def basisVector (i : I) : Lattice := fun j => if i=j then 1 else 0

def energy (A B : Polarization) := pair A.1 B.1 + pair A.2 B.2

def transfer (A B : Polarization) (i : I) :=
  pair (turn (basisVector i) A.1) B.2 + pair (turn (basisVector i) B.1) A.2

theorem energy_sym (A B : Polarization) : energy A B = energy B A := by
  rw [energy,energy,pair_comm A.1,pair_comm A.2]

theorem transfer_sym (A B : Polarization) : transfer A B = transfer B A := by
  funext i
  rw [transfer,transfer,add_comm]

theorem sum_turn (p : Lattice) (A B : Tensor ℝ) :
    (∑ i, (p i:ℝ) * pair (turn (basisVector i) A) B) = pair (turn p A) B := by
  simp [pair,turn,basisVector,Fin.sum_univ_three]
  ring

def plane (p : Lattice) (d : Fin 2) : Polarization :=
  (pol p d,orthogonalPartner p (pol p d))

theorem first_curl (hp : p ≠ 0) (d : Fin 2) :
    turn p (plane p d).1 = (freq p) • (plane p d).2 := by
  simp only [plane,orthogonalPartner,smul_smul,mul_inv_cancel₀ (freq_pos hp).ne',one_smul]

theorem turn_smul (p : Lattice) (z : ℝ) (A : Tensor ℝ) :
    turn p (z • A) = z • turn p A := by
  funext i j
  fin_cases i <;> simp [turn] <;> ring

theorem second_curl (hp : p ≠ 0) (d : Fin 2) :
    turn p (plane p d).2 = (-freq p) • (plane p d).1 := by
  simp only [plane,orthogonalPartner,turn_smul,turn_twice (pol_tt hp _),smul_smul,← freq_sq]
  rw [show (freq p)⁻¹ * (-(freq p ^ 2)) = -freq p by field_simp [(freq_pos hp).ne']]

theorem energy_plane (hp : p ≠ 0) (a b : Fin 2) :
    energy (plane p a) (plane p b) = if a=b then 4 else 0 := by
  have hf := (freq_pos hp).ne'
  have e : freq p * pair (plane p a).2 (plane p b).2 =
      freq p * pair (plane p a).1 (plane p b).1 := by
    have g := turn_skew p (plane p a).1 (plane p b).2
    rw [first_curl hp,second_curl hp,pair_comm _ (plane p b).2,pair_mul,
      pair_comm (plane p b).2,pair_mul,neg_mul,neg_neg] at g
    exact g
  rw [energy,mul_left_cancel₀ hf e]
  change pair (pol p a) (pol p b) + pair (pol p a) (pol p b) = _
  rw [pol_pair hp]
  split <;> norm_num

#print axioms energy_sym
#print axioms transfer_sym
#print axioms sum_turn
#print axioms first_curl
#print axioms turn_smul
#print axioms second_curl
#print axioms energy_plane

end ADM.Slice.GraphFlux
