import SliceFluxTrace

/-! # Linearity and symmetry of the tidal pairing -/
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
theorem parity (T : R) (F G : Data) : density T F G = density T G F := by
  unfold density crossing dot
  rw [pair_comm F.1,pair_comm F.2]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm (pair _ G.2)]

theorem rotate_add (i : I) (A B : Tensor R) :
    rotate i (A+B) = rotate i A + rotate i B := by
  funext j k
  fin_cases j <;> simp [rotate,smul_add] <;> abel

theorem rotate_scale (i : I) (z : ℝ) (A : Tensor R) :
    rotate i (z • A) = z • rotate i A := by
  funext j k
  fin_cases j <;> simp [rotate,smul_sub,smul_smul,mul_comm]

theorem pair_scale (z : ℝ) (A B : Tensor R) :
    pair A (z • B) = z • pair A B := by
  simp only [pair,Pi.smul_apply,mul_smul_comm,Finset.smul_sum]

theorem density_add (T : R) (F G H : Data) :
    density T (F+G) H = density T F H + density T G H := by
  simp only [density,dot,crossing,Prod.fst_add,Prod.snd_add,rotate_add,pair_add,
    show ∀ A B D : Tensor R, pair (A+B) D = pair A D + pair B D from
      fun A B D => by rw [pair_comm, pair_add, pair_comm D A, pair_comm D B]]
  simp only [mul_add,Finset.sum_add_distrib]
  abel

theorem density_scale (T : R) (z : ℝ) (F G : Data) :
    density T (z • F) G = z • density T F G := by
  simp only [density,dot,crossing,Prod.smul_fst,Prod.smul_snd,rotate_scale,pair_scale,
    show ∀ A B : Tensor R, pair (z • A) B = z • pair A B from
      fun A B => by rw [pair_comm,pair_scale,pair_comm B A],
    smul_sub,← smul_add,mul_smul_comm,Finset.smul_sum]

def test (T : R) (G : Data) : Data →ₗ[ℝ] ℝ where
  toFun F := flux T F G
  map_add' F H := by simp [flux,density_add]
  map_smul' z F := by simp [flux,density_scale]

theorem test_apply (T : R) (G F : Data) : test T G F = flux T F G := rfl

theorem flux_sym (T : R) (F G : Data) : flux T F G = flux T G F := by
  rw [flux,parity,flux]

#print axioms parity
#print axioms rotate_add
#print axioms rotate_scale
#print axioms pair_scale
#print axioms density_add
#print axioms density_scale
#print axioms test_apply
#print axioms flux_sym

end ADM.Slice.GraphFlux
