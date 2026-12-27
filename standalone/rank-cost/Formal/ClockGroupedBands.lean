import Formal.ClockSpectrumExtrema

/-!
Resolve a Hermitian operator by distinct energies. A band includes
every vector of a degenerate eigenspace. Empty bands are harmless.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Reservoir Selection

structure Bands (K : Operator X) (E : I → ℝ) where
  part : I → Operator X
  herm : ∀ i, SymmetricOp (part i)
  total : ∀ u, ∑ i, part i u = u
  value : ∀ i u, Eigen K (E i) (part i u)
  keeps : ∀ i u, Eigen K (E i) u → part i u = u
  distinct : Function.Injective E

namespace Bands
variable {K : Operator X} {E : I → ℝ} (P : Bands K E)

omit [DecidableEq I] in
theorem idem (i : I) (u : X → ℂ) : P.part i (P.part i u) = P.part i u :=
  P.keeps i _ (P.value i u)

omit [DecidableEq I] in
theorem commute (F : Operator X) (s : SymmetricOp F) (h : Commute F K) (i : I) :
    Commute (P.part i) F := by
  have g (u : X → ℂ) : P.part i (F (P.part i u)) = F (P.part i u) := by
    apply P.keeps
    rw [Eigen,commute_apply _ _ h.symm,P.value i u,map_smul]
  apply LinearMap.ext
  intro u
  apply Apparatus.equal
  intro x
  simp only [Module.End.mul_apply]
  rw [P.herm i,s,← g x,← P.herm i,← s,← P.herm i,g]

omit [DecidableEq I] in
theorem acts (s : SymmetricOp K) (i : I) (u : X → ℂ) :
    P.part i (K u) = (E i:ℂ) • P.part i u := by
  rw [commute_apply _ _ (P.commute K s (Commute.refl _) i),P.value i u]

theorem split (s : SymmetricOp K) (i j : I) (u : X → ℂ) :
    P.part i (P.part j u) = if i=j then P.part i u else 0 := by
  by_cases e : i=j
  · subst j
    rw [if_pos rfl,P.idem]
  rw [if_neg e]
  have g := P.acts s i (P.part j u)
  rw [P.value j u,map_smul] at g
  have h : (E j:ℂ) ≠ E i := by exact_mod_cast P.distinct.ne (Ne.symm e)
  exact (smul_eq_zero.mp (show ((E j:ℂ)-E i) • P.part i (P.part j u)=0 by
    rw [sub_smul,g,sub_self])).resolve_left (sub_ne_zero.mpr h)
end Bands

end ClockNetwork.Grouped
