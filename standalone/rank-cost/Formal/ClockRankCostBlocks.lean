import Formal.ClockRankCostClock

/-!
The link definition is equivalent to the spectral-projector
criterion. This also gives a finite expression for the set of
visible differences from any family of complete bands.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage Selection
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
variable {H P : Operator X} {E : I → ℝ} (B : Bands H E) (s : SymmetricOp H)

omit [DecidableEq I] in
theorem block (P : Operator X) (i j : I) :
    B.part i * P * B.part j ≠ 0 ↔
      ∃ u v, Eigen H (E i) u ∧ Eigen H (E j) v ∧ dot u (P v) ≠ 0 := by
  constructor
  · intro e
    by_contra! q
    apply e
    apply LinearMap.ext
    intro v
    apply Apparatus.equal
    intro u
    rw [Module.End.mul_apply,Module.End.mul_apply,LinearMap.zero_apply,B.herm,
      q _ _ (B.value i u) (B.value j v)]
    simp [dot]
  rintro ⟨u,v,w,g,z⟩ e
  apply z
  have a := DFunLike.congr_fun e v
  rw [Module.End.mul_apply,Module.End.mul_apply,B.keeps j v g,LinearMap.zero_apply] at a
  have c := B.herm i u (P v)
  rw [B.keeps i u w,a] at c
  rw [← c]
  simp [dot]

omit [DecidableEq I] in
theorem criterion (P : Operator X) (e : ∀ t, Spectrum.Level H t → ∃ i, t = E i) :
    visible H P = {t | ∃ i j, B.part i * P * B.part j ≠ 0 ∧ t = E i - E j} := by
  ext t
  constructor
  · rintro ⟨L,rfl⟩
    have l := Challenge.endpoints L
    obtain ⟨i,g⟩ := e _ ⟨L.u,l.1,L.first⟩
    obtain ⟨j,h⟩ := e _ ⟨L.v,l.2,L.second⟩
    refine ⟨i,j,(block B P i j).mpr ⟨L.u,L.v,g ▸ L.first,h ▸ L.second,L.visible⟩,?_⟩
    rw [Link.gap,g,h]
  rintro ⟨i,j,d,rfl⟩
  obtain ⟨u,v,a,b,z⟩ := (block B P i j).mp d
  exact ⟨⟨u,v,E i,E j,a,b,z⟩,rfl⟩

end ClockNetwork.RankCost
