import LatticeTTRotation
import ChernHelicityVariation

/-! # Fourier contraction of the linearized Chern–Simons response

An arbitrary symmetric test tensor B is retained. Its Fourier coefficient
enters the Christoffel symbol, and only the incoming mode is assumed TT.
The orientation is the periodic coordinate frame (0,1,2). -/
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

def rate (p : Lattice) (A : Tensor ℝ) : Connection ℝ := fun l i j =>
  ((p i:ℝ) * A l j + (p j:ℝ) * A i l - (p l:ℝ) * A i j) / 2

def curlRate (p : Lattice) (A : Tensor ℝ) (j k a b : I) :=
  (p j:ℝ) * rate p A a k b - (p k:ℝ) * rate p A a j b

def cell (p : Lattice) (A B : Tensor ℝ) (i j k : I) :=
  ∑ a, ∑ b, rate p B a i b * curlRate p A j k b a

private def row (p : Lattice) (A : Tensor ℝ) (i : I) :=
  ∑ a, (p a:ℝ) * A i a

private theorem cell_eq (p : Lattice) (A : Tensor ℝ) {B : Tensor ℝ} (hB : Sym B) (i j k : I) :
    2 * cell p A B i j k =
      row p B i * ((p j:ℝ)*row p A k - (p k:ℝ)*row p A j) -
      freqSq p * ∑ a, ((p j:ℝ)*A k a - (p k:ℝ)*A j a) * B i a := by
  simp only [cell,curlRate,rate,row,freqSq,Fin.sum_univ_three,hB 0 1,hB 0 2,hB 1 2]
  ring

theorem mixed_symbol {p : Lattice} {A B : Tensor ℝ} (h : TT p A) (hb : Sym B) :
    2 * ADM.Chern.cyc (cell p A B) = -(freqSq p) * pair (turn p A) B := by
  have e (i : I) : row p A i = 0 := by
    unfold row
    simp_rw [h.1 i]
    exact h.2.2 i
  rw [ADM.Chern.cyc,mul_add,mul_add,cell_eq _ _ hb,cell_eq _ _ hb,cell_eq _ _ hb]
  simp only [e,mul_zero,sub_zero,zero_sub,pair,Fin.sum_univ_three]
  simp [turn]
  ring

#print axioms mixed_symbol
end ADM.Quantum.LatticeTT
