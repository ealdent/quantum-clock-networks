import Formal.ClockStationaryBudget

/-!
Every preparation energy t forces an actual marker eigenvalue −at.
A nonzero row of the encoded eigenvector supplies the witness.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Witness Selection
variable {F K : Operator X} {a : ℝ} {R : Operator Y}
variable (f : SymmetricOp F) (s : SymmetricOp K) {V : Offset.Map X (X × Y)}
variable (w : faithful F K a R V)
include f s w

theorem reaction {u : X → ℂ} {t : ℝ} (e : Eigen K t u) :
    Eigen (joined 0 R) (-(a*t)) (V u) := by
  have z := combined f s a
  have p := (preserve V w.2.1 z (joined_sym _ _ z (zero_herm Y))).mp w.2.2.2 u
  have q := w.2.2.1 u
  rw [joined_parts,LinearMap.add_apply,← p,LinearMap.add_apply,LinearMap.smul_apply,
    e,map_add,map_smul,map_smul,smul_smul,add_assoc] at q
  have d : ((a:ℂ)*t) • V u + joined 0 R (V u) = 0 := by
    exact add_left_cancel (show V (F u) + _ = V (F u) + 0 from
      q.symm.trans (add_zero _).symm)
  rw [Eigen,Complex.ofReal_neg,Complex.ofReal_mul,neg_smul]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans d)

theorem forced {t : ℝ} (x : Spectrum.Level K t) : Spectrum.Level R (-(a*t)) := by
  obtain ⟨u,p,e⟩ := x
  have k : V u ≠ 0 := by rw [Ne,← weight_zero,w.2.1,weight_zero];exact p
  obtain ⟨i,h⟩ : ∃ i, (fun y => V u (i,y)) ≠ 0 := by
    by_contra! b
    exact k (funext fun ⟨i,j⟩ => congrFun (b i) j)
  refine ⟨_,h,funext fun j => ?_⟩
  have v := congrFun (reaction f s w e) (i,j)
  simpa [joined] using v

end ClockNetwork.Stationary
