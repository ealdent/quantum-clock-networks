import Formal.ClockSelectorComplete

/-!
A quantitative bound on discarded mass. Apply the mode
projections one by one. Each loses exactly its squared residual
and cannot increase another cell's residual. The sum of the
individual leakage penalties pays for the entire complement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

variable (C : Family Bool Y) (i : Fin m) (u : ArraySpace m Y → ℂ)

theorem twice : onSite (accept C) i (onSite (accept C) i u) = onSite (accept C) i u := by
  have e : accept C * accept C = accept C := LinearMap.ext fun v => double_accept v C
  exact DFunLike.congr_fun ((lift_product _ _ i).symm.trans
    (congrArg (fun F => onSite F i) e)) u

theorem loss_one :
    weight (onSite (accept C) i u) + (leakage C i).cost u = weight u := by
  apply Complex.ofReal_injective
  rw [Test.cost,leaks,Complex.ofReal_add,← dot_self,← dot_self,← dot_self,
    dot_sub_r,dot_sub_l,dot_sub_l,← onSite_sym _ (accept_sym C) i u u,
    ← onSite_sym _ (accept_sym C) i u (onSite _ _ _),twice]
  ring

theorem shrink : weight (onSite (accept C) i u) ≤ weight u := by
  linarith [loss_one C i u,(leakage C i).nonneg u]

theorem off_site (j : Fin m) (h : i ≠ j) :
    (leakage C j).cost (onSite (accept C) i u) ≤ (leakage C j).cost u := by
  have a : onSite (accept C) j (onSite (accept C) i u) =
      onSite (accept C) i (onSite (accept C) j u) :=
    DFunLike.congr_fun (apart (accept C) (accept C) j i h.symm).eq u
  rw [Test.cost,leaks,a,← map_sub,Test.cost,leaks]
  exact shrink ..

theorem partial_bound (s : Finset (Fin m)) :
    ∃ v, (∀ i, i ∈ s ∨ onSite (accept C) i u = u → onSite (accept C) i v = v) ∧
    (basis C m).coefficients v = (basis C m).coefficients u ∧
    weight u ≤ weight v + ∑ i ∈ s, (leakage C i).cost u := by
  induction s using Finset.induction_on generalizing u with
  | empty => exact ⟨u,by simp,rfl,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨v,p,k,r⟩ := ih (onSite (accept C) j u)
    have extra : weight u ≤ weight v + ∑ i ∈ insert j s, (leakage C i).cost u := by
      rw [sum_insert hj]
      have a := sum_le_sum (s:=s) fun i h =>
        off_site C j u i (fun g => hj (g.symm ▸ h))
      linarith [loss_one C j u]
    have b : (basis C m).coefficients (onSite (accept C) j u) = (basis C m).coefficients u := by
      funext a
      change dot (string C a) _ = dot (string C a) u
      rw [onSite_sym _ (accept_sym C) j,accepted]
    refine ⟨v,?_,k.trans b,extra⟩
    intro i h
    apply p
    by_cases e : i = j
    · subst i; exact .inr (twice ..)
    rcases h with h|h
    · exact .inl ((mem_insert.mp h).resolve_left e)
    right
    exact (DFunLike.congr_fun (apart (accept C) (accept C) i j e).eq u).trans
      (congrArg (onSite (accept C) j) h)

theorem ambient :
    weight u ≤ weight ((basis C m).coefficients u) + ∑ i, (leakage C i).cost u := by
  obtain ⟨v,p,k,r⟩ := partial_bound C u univ
  rw [parseval C v (fun i => p i (.inl (mem_univ _))),k] at r
  exact r

end ClockNetwork.Selection
