import SignalInfo.GMT.Equivalence

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- A density matrix in a countable orthonormal basis. Positivity is
tested on finite coordinate sections. The trace is an actual series. -/
structure Density where
  ρ : ℕ → ℕ → ℂ
  pos : ∀ m : ℕ, (Matrix.of fun i j : Fin m => ρ i j).PosSemidef
  diag : ∀ i, 0 ≤ ρ i i
  mass : HasSum (fun i => (ρ i i).re) 1

namespace Density
def tail (X : Density) (m : ℕ) := 1 - ∑ i ∈ range m, (X.ρ i i).re

theorem tail_nonneg (X : Density) (m : ℕ) : 0 ≤ X.tail m := by
  apply sub_nonneg.mpr
  exact (X.mass.summable.sum_le_tsum (range m) fun i _ =>
    (Complex.nonneg_iff.mp (X.diag i)).1).trans_eq X.mass.tsum_eq

theorem tail_zero (X : Density) : Tendsto X.tail atTop (𝓝 0) := by
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub X.mass.tendsto_sum_nat

def cut (X : Density) (m : ℕ) : CMat (Fin m ⊕ Unit) :=
  fromBlocks (Matrix.of fun i j : Fin m => X.ρ i j) 0 0 (D fun _ => X.tail m)

theorem cutPos (X : Density) (m : ℕ) : (X.cut m).PosSemidef := by
  have a : (D (fun _ : Unit => X.tail m)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun _ => Complex.nonneg_iff.mpr ⟨X.tail_nonneg m,rfl⟩
  obtain ⟨A,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (X.pos m).nonneg
  obtain ⟨B,f⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp a.nonneg
  have t := posSemidef_conjTranspose_mul_self (fromBlocks A 0 0 B)
  rw [cut,e,f]
  simpa only [fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,star_eq_conjTranspose] using t

theorem cutMass (X : Density) (m : ℕ) : (X.cut m).trace = 1 := by
  have e (i : ℕ) : X.ρ i i = ((X.ρ i i).re : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (X.diag i)).2.symm
  simp only [cut,Matrix.trace,Fintype.sum_sum_type,diag_apply,fromBlocks_apply₁₁,
    fromBlocks_apply₂₂,of_apply,D,diagonal_apply_eq]
  have s : (∑ i : Fin m, X.ρ i i) = ∑ i : Fin m, ((X.ρ i i).re : ℂ) :=
    sum_congr rfl fun i _ => e i
  rw [s,Fintype.sum_unique (ι := Unit)]
  rw [← Complex.ofReal_sum,← Complex.ofReal_add,tail,Finset.sum_range,add_sub_cancel,
    Complex.ofReal_one]

end Density

def flagged (R : Fin n → Density) (m : ℕ) : Ensemble n (Fin m ⊕ Unit) :=
  ⟨fun i => (R i).cut m, fun i => (R i).cutPos m, fun i => (R i).cutMass m⟩

def fidelity (R : Fin n → Density) (i j : Fin n) : ℝ :=
  liminf (fun m => fidelities (flagged R m) i j) atTop

def information (R : Fin n → Density) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) : EReal :=
  limsup (fun m => ((flagged R m).chi hp : EReal)) atTop

end SignalRead.Extension
