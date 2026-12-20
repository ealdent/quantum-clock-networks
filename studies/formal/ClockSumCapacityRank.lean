import Formal.ClockTimeReadRank
import Formal.ClockFiniteLadderResult

/-!
Factor any matrix through its column space. The tensor power then factors through words on a rank-sized alphabet, even when the state is singular.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SumCapacity
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open FiniteLadder
attribute [-instance] Fintype.decidablePiFintype
variable {u : Fin d → Z} {D L : ℕ}


theorem factor (ρ : Mat Z) :
    ∃ (U : Matrix Z (Fin ρ.rank) ℂ) (V : Matrix (Fin ρ.rank) Z ℂ), ρ = U * V := by
  let P := LinearMap.range ρ.mulVecLin
  let C (j : Z) : P := ⟨op ρ (Meter.ket j),Meter.ket j,rfl⟩
  let B := Module.finBasis ℂ P
  refine ⟨fun i k => (B k).val i,fun k j => B.repr (C j) k,?_⟩
  ext i j
  have a := congrArg (fun v : P => v.val i) (B.sum_repr (C j))
  dsimp only at a
  rw [Matrix.mul_apply,← TimeRead.row ρ i j]
  change (C j).val i = _
  rw [← a]
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem power (ρ : Mat Z) (I : Type) [Fintype I] :
    (plain ρ I).rank ≤ ρ.rank ^ Fintype.card I := by
  obtain ⟨U,V,a⟩ := factor ρ
  let P : Matrix (I → Z) (I → Fin ρ.rank) ℂ := fun x t => ∏ k, U (x k) (t k)
  let Q : Matrix (I → Fin ρ.rank) (I → Z) ℂ := fun t y => ∏ k, V (t k) (y k)
  have b : plain ρ I = P * Q := by
    ext x y
    rw [Batch.plain,Matrix.mul_apply]
    conv_lhs =>
      arg 2
      ext k
      rw [a,Matrix.mul_apply]
    simp only [Fintype.prod_sum,prod_mul_distrib,P,Q]
  rw [b]
  refine (Matrix.rank_mul_le_left _ _).trans (P.rank_le_card_width.trans ?_)
  simp

end ClockNetwork.SumCapacity
