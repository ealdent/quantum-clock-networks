import LatticeTTChern
import ShapeWitness

/-! # The signed and squared tensor symbols

The Hessian of the Chern label and its kinetic self-pairing are distinct
operators. The latter carries a factor two from the two first variations. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

theorem mode_half_turn (p : Lattice) (A : Tensor ℝ) (r : ℝ) :
    mode p A (r + Real.pi/2 + Real.pi/2) = -mode p A r := by
  funext j
  rcases j with _ | ⟨i,j⟩
  · exact (neg_zero : -(0:R) = 0).symm
  change A i j • sine p _ = -(A i j • sine p r)
  rw [phase_quarter,cosine_quarter,smul_neg]

variable {p : Lattice} {A : Tensor ℝ}

theorem chern_square (h : TT p A) (r : ℝ) :
    region.hess (flat 0) Chern.label (region.hess (flat 0) Chern.label (mode p A r)) =
      (freq p)^6 • mode p A r := by
  rw [chern_hessian h,map_smul,chern_hessian h.turn,turn_twice h,mode_scale,mode_half_turn,
    ← freq_sq]
  module

theorem paired_hessian (h : TT p A) (r : ℝ) :
    HJ.hessianAt (flat 0) (HJ.pairAt 1 (HJ.ofLabel Chern.label) (HJ.ofLabel Chern.label))
      (mode p A r) = (2 * (freq p)^6) • mode p A r := by
  have hz : HJ.momentumAt (flat 0) (HJ.ofLabel Chern.label) = 0 := by
    rw [HJ.momentumAt_label]
    exact ShapeTime.flat_momentum 0
  have ek : (kernel 1).A (flat 0) (region.hess (flat 0) Chern.label (mode p A r)) =
      region.hess (flat 0) Chern.label (mode p A r) := by
    rw [chern_hessian h,map_smul,kernel_mode h.turn]
  rw [HJ.hessianAt_pair _ _ _ _ hz hz,HJ.hessianAt_label]
  change region.hess (flat 0) Chern.label ((kernel 1).A (flat 0)
      (region.hess (flat 0) Chern.label (mode p A r))) +
    region.hess (flat 0) Chern.label ((kernel 1).A (flat 0)
      (region.hess (flat 0) Chern.label (mode p A r))) = _
  rw [ek,chern_square h,← two_smul ℝ,smul_smul]

/-- Two amplitudes of equal norm related by a quarter turn in the
transverse plane and a quarter-period shift in position. -/
def helicity (p : Lattice) (A : Tensor ℝ) (r e : ℝ) :=
  mode p A r - e • mode p (orthogonalPartner p A) (r + Real.pi/2)

theorem chern_partner (hp : p ≠ 0) (h : TT p A) (r : ℝ) :
    region.hess (flat 0) Chern.label (mode p A r) =
    -((freq p)^3) • mode p (orthogonalPartner p A) (r + Real.pi/2) := by
  rw [chern_hessian h,orthogonalPartner,mode_scale,smul_smul,← freq_sq]
  congr 1
  field_simp [(freq_pos hp).ne']

theorem helicity_eigen (hp : p ≠ 0) (h : TT p A) (r : ℝ) {e : ℝ} (he : e^2 = 1) :
    region.hess (flat 0) Chern.label (helicity p A r e) =
      (e * (freq p)^3) • helicity p A r e := by
  have ht := (partner_normalized hp h).1
  have hv : turn p (orthogonalPartner p A) = -(freq p) • A := by
    have hs (c : ℝ) : turn p (c • turn p A) = c • turn p (turn p A) := by
      funext i j
      fin_cases i <;> simp [turn] <;> ring
    rw [orthogonalPartner,hs,turn_twice h,smul_smul,← freq_sq]
    congr 1
    field_simp [(freq_pos hp).ne']
  rw [helicity,map_sub,map_smul,chern_partner hp h,chern_hessian ht,hv,
    mode_scale,mode_half_turn,← freq_sq,smul_sub,smul_smul (e * (freq p)^3) e,
    show e * (freq p)^3 * e = (freq p)^3 by
      rw [mul_right_comm,← sq,he,one_mul]]
  module

#print axioms chern_square
#print axioms paired_hessian
#print axioms helicity_eigen
end ADM.Quantum.LatticeTT
