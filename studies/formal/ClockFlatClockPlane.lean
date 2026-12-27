import Formal.ClockOrbitReadResult

/-!
On a set S of at least two labels, subtract the mean
of the selected coordinates and put zero elsewhere.
The resulting Hermitian projector has a single missing
direction within the selected sector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FlatClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

def plane (S : Finset Z) : Mat Z :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then
    (if i = j then 1 else 0) - (S.card : ℂ)⁻¹ else 0

omit [Fintype Z] in
theorem inside (p : i ∈ S) (q : j ∈ S) :
    plane S i j = (if i = j then 1 else 0) - (S.card : ℂ)⁻¹ :=
  if_pos ⟨p,q⟩

omit [Fintype Z] in
theorem outside (p : i ∉ S) (j : Z) : plane S i j = 0 :=
  if_neg (fun b => p b.1)

omit [Fintype Z] in
theorem column (p : j ∈ S) : ∑ i ∈ S, plane S i j = 0 := by
  have b : (S.card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨j,p⟩).ne'
  have r : ∑ i ∈ S, plane S i j = ∑ i ∈ S, ((if i = j then (1:ℂ) else 0) - (S.card : ℂ)⁻¹) :=
    sum_congr rfl fun _ e => inside e p
  rw [r,sum_sub_distrib,sum_ite_eq',if_pos p,sum_const,nsmul_eq_mul,mul_inv_cancel₀ b,sub_self]

omit [Fintype Z] in
theorem herm (S : Finset Z) : (plane S).conjTranspose = plane S := by
  ext i j : 1
  simp [plane,and_comm,eq_comm]
  split_ifs <;> simp

theorem project (p : i ∈ S) (v : Z → ℂ) :
    op (plane S) v i = v i - (S.card : ℂ)⁻¹ * ∑ j ∈ S, v j := by
  rw [BinarySign.apply,← sum_subset (subset_univ S) (fun j _ q =>
    show plane S i j * v j = 0 from by simp [plane,q])]
  have t := sum_congr (show S=S from rfl)
    (fun j (q : j ∈ S) => congrArg (fun z : ℂ => z * v j) (inside p q))
  rw [t]
  simp only [sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,if_pos p,← mul_sum]

theorem psd (S : Finset Z) : (plane S).PosSemidef := by
  have g := Matrix.posSemidef_self_mul_conjTranspose (plane S)
  rw [herm] at g
  suffices h : plane S * plane S = plane S by rwa [h] at g
  ext i j : 1
  rw [Matrix.mul_apply]
  by_cases p : i ∈ S
  · by_cases q : j ∈ S
    · have a := project p (fun z => plane S z j)
      rw [BinarySign.apply,column q,mul_zero,sub_zero] at a
      exact a
    simp [plane,q]
  simp [plane,p]

end ClockNetwork.FlatClock
