import Formal.ClockStorageLight

/-!
An energy difference visible to a test commuting with a second law
persists within a single eigenspace of that second law.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Grouped Reservoir Selection
variable {F K P : Operator X}
theorem cover (B : Reservoir.Basis F I) (t : ℝ) (g : Spectrum.Level F t) :
    ∃ i : Set.range B.energy, t = i.val := by
  obtain ⟨u,n,h⟩ := g
  by_contra b
  apply n
  apply coeff_eq B
  intro i
  have a : B.energy i ≠ t := fun e => b ⟨Set.rangeFactorization B.energy i,e.symm⟩
  have z := coordinate B t u i
  rw [Grouped.fixed B t u h,if_neg a] at z
  exact z.trans (by simp [Reservoir.component,Family.coefficients,dot])

variable {E : Y → ℝ} (D : Bands F E)
variable (L : Link K P) (p : SymmetricOp P) (h : Commute P F)
include D p h in
theorem active : ∃ i, dot (D.part i L.u) (P (D.part i L.v)) ≠ 0 := by
  by_contra! m
  apply L.visible
  rw [← D.total L.u,dot_sum_left]
  apply sum_eq_zero
  intro i _
  have a := m i
  rw [← commute_apply _ _ (D.commute P p h i),D.herm,D.idem] at a
  exact a

variable (a : ℝ) (s : SymmetricOp K) (w : Commute K F)
include s w in
theorem joint_energy {x : ℝ} {u : X → ℂ} (t : Eigen K x u) (i : Y) :
    Eigen (F+(a:ℂ) • K) (E i+a*x) (D.part i u) := by
  rw [Eigen,LinearMap.add_apply,LinearMap.smul_apply,D.value,
    ← commute_apply _ _ (D.commute K s w i),t,map_smul,smul_smul,← add_smul]
  simp only [Complex.ofReal_add,Complex.ofReal_mul]

include p h s w in
theorem scaled (f : SymmetricOp F) (a : ℝ) :
    ∃ M : Link (F+(a:ℂ) • K) P, M.gap = a * L.gap := by
  let B := Reservoir.energyBasis f
  let D : Bands F (fun i : Set.range B.energy => i.val) :=
    fromLevels f Subtype.val_injective (cover B)
  obtain ⟨i,q⟩ := active D L p h
  refine ⟨⟨_,_,_,_,joint_energy D a s w L.first i,joint_energy D a s w L.second i,q⟩,?_⟩
  simp only [Link.gap]
  ring

end ClockNetwork.Storage
