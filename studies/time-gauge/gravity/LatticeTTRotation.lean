import LatticeTTProject

/-! # The real cross product action on transverse metric amplitudes

For each column, turn applies the cross product with the wave vector.
On the TT space its square is minus the frequency squared. -/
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

def turn (p : Lattice) (A : Tensor ℝ) : Tensor ℝ :=
  fun i j =>
    ![(p 1:ℝ)*A 2 j - (p 2:ℝ)*A 1 j,
      (p 2:ℝ)*A 0 j - (p 0:ℝ)*A 2 j,
      (p 0:ℝ)*A 1 j - (p 1:ℝ)*A 0 j] i

variable {p : Lattice} {A : Tensor ℝ}

theorem turn_transverse (p : Lattice) (A : Tensor ℝ) (j : I) :
    radial p (turn p A) j = 0 := by
  simp [turn,radial,Fin.sum_univ_three]
  ring

theorem turn_trace (p : Lattice) (hs : Sym A) : diag (turn p A) = 0 := by
  simp [turn,diag,Fin.sum_univ_three,hs 0 1,hs 0 2,hs 1 2]

theorem turn_sym (h : TT p A) : Sym (turn p A) := by
  have hs := h.1
  have ht := h.2.1
  have h₀ := h.2.2 0
  have h₁ := h.2.2 1
  have h₂ := h.2.2 2
  simp only [diag,Fin.sum_univ_three,hs 0 1,hs 0 2,hs 1 2] at ht h₀ h₁ h₂
  have e₀ : turn p A 1 2 = turn p A 2 1 := by
    simp [turn,hs 0 1,hs 0 2]
    linear_combination h₀ - (p 0:ℝ)*ht
  have e₁ : turn p A 2 0 = turn p A 0 2 := by
    simp [turn,hs 1 2]
    linear_combination h₁ - (p 1:ℝ)*ht
  have e₂ : turn p A 0 1 = turn p A 1 0 := by
    simp [turn]
    linear_combination h₂ - (p 2:ℝ)*ht
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact e₀ | exact e₀.symm | exact e₁ | exact e₁.symm | exact e₂ | exact e₂.symm

theorem TT.turn (h : TT p A) : TT p (LatticeTT.turn p A) :=
  ⟨turn_sym h,turn_trace p h.1,turn_transverse p A⟩

theorem turn_twice (h : TT p A) : turn p (turn p A) = -(freqSq p) • A := by
  funext i j
  have e : turn p (turn p A) i j = (p i:ℝ) * radial p A j - freqSq p * A i j := by
    fin_cases i <;> simp [turn,radial,freqSq,Fin.sum_univ_three] <;> ring
  rw [e,show radial p A j = 0 from h.2.2 j,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem turn_skew (p : Lattice) (A B : Tensor ℝ) :
    pair (turn p A) B = - pair A (turn p B) := by
  simp [pair,turn,Fin.sum_univ_three]
  ring

theorem turn_norm (h : TT p A) :
    pair (turn p A) (turn p A) = freqSq p * pair A A := by
  rw [turn_skew,turn_twice h,pair_mul,neg_mul,neg_neg]

theorem turn_orthogonal (p : Lattice) (A : Tensor ℝ) : pair A (turn p A) = 0 := by
  have e := turn_skew p A A
  rw [pair_comm] at e
  linarith

theorem TT.scale (h : TT p A) (c : ℝ) : TT p (c • A) := by
  refine ⟨fun i j => ?_,?_,fun j => ?_⟩
  · simp only [Pi.smul_apply,h.1 i j]
  · simp only [diag,Pi.smul_apply,← Finset.smul_sum]
    rw [show ∑ i, A i i = 0 from h.2.1,smul_zero]
  · simp only [Pi.smul_apply,mul_smul_comm,← Finset.smul_sum,h.2.2,smul_zero]

def orthogonalPartner (p : Lattice) (A : Tensor ℝ) : Tensor ℝ :=
  (freq p)⁻¹ • turn p A

theorem partner_normalized (hp : p ≠ 0) (h : TT p A) :
    TT p (orthogonalPartner p A) ∧ pair A (orthogonalPartner p A) = 0 ∧
      pair (orthogonalPartner p A) (orthogonalPartner p A) = pair A A := by
  refine ⟨h.turn.scale _,?_,?_⟩
  · rw [orthogonalPartner,pair_mul,turn_orthogonal,mul_zero]
  · rw [orthogonalPartner,pair_mul,pair_comm,pair_mul,turn_norm h,← freq_sq]
    field_simp [(freq_pos hp).ne']

#print axioms TT.turn
#print axioms turn_twice
#print axioms partner_normalized
end ADM.Quantum.LatticeTT
