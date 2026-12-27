import Formal.ClockDateRiskRoot

/-!
The support of a sum covers each summand. A comparison with its complement uses positivity and works even when the ambient space has many unused energy sectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateRisk
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader
variable {f g : ℝ → ℝ} {x y η : ℝ} {R K : Mat Z}

structure Family (P : I → Mat Z) : Prop where
  pos : ∀ i, (P i).PosSemidef
  proj : ∀ i, P i * P i = P i

theorem sum_pos (h : Family P) : (base P).PosSemidef := positive h.pos

theorem form (a : A.IsHermitian) : (A*A).PosSemidef := by
  simpa only [a.eq] using Matrix.posSemidef_conjTranspose_mul_self A

theorem outside (a : A.PosSemidef) (b : A*A = A) : (1-A).PosSemidef := by
  have t := form ((Matrix.isHermitian_one).sub a.isHermitian)
  rwa [sub_mul,one_mul,mul_sub,mul_one,b,sub_self,sub_zero] at t

theorem uncovered (a : A.PosSemidef) : (1-space A).PosSemidef :=
  outside (supp a) (square a)

theorem contains (h : Family P) (i : I) : space (base P) * P i = P i := by
  let V := 1-space (base P)
  have v : V.PosSemidef := uncovered (sum_pos h)
  have w : ∀ j, 0 ≤ V * P j * V := by
    intro j
    simpa only [v.isHermitian.eq] using ((h.pos j).mul_mul_conjTranspose_same V).nonneg
  have z : V * base P = 0 := by unfold V; rw [sub_mul,one_mul,fixes_sum (sum_pos h),sub_self]
  have t := single_le_sum (f:=fun j => V * P j * V) (fun j _ => w j) (mem_univ i)
  rw [← sum_mul,← mul_sum,← base,z,zero_mul] at t
  have l : P i * V = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul,(h.pos i).isHermitian.eq,v.isHermitian.eq,
      ← mul_assoc,mul_assoc V,h.proj]
    exact le_antisymm t (w i)
  have b := congrArg Matrix.conjTranspose l
  rw [Matrix.conjTranspose_mul,(h.pos i).isHermitian.eq,v.isHermitian.eq,
    Matrix.conjTranspose_zero] at b
  exact (sub_eq_zero.mp (by simpa only [V,sub_mul,one_mul] using b :
    P i - space (base P) * P i = 0)).symm

end ClockNetwork.DateRisk
