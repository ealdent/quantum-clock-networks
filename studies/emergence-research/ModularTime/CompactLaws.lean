import ModularTime.WidthRatio

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

abbrev Pair (r : ℕ) := (Fin r → ℝ) × (Fin r → ℝ)

def laws (r : ℕ) (W : ℝ) : Set (Pair r) :=
  (Set.Icc 0 (fun _ => W) ×ˢ Set.Icc 0 (fun _ => 1)) ∩
  {v | ∑ i, v.2 i = 1} ∩ {v | null v.1 v.2}

variable {r : ℕ} {W β s : ℝ} {x : Fin r → ℝ} {c d : Fin r → ℂ}

theorem bounded (r : ℕ) (W : ℝ) : IsCompact (laws r W) := by
  have k : IsClosed {v : Pair r | null v.1 v.2} := by
    unfold null
    exact isClosed_eq (by fun_prop) continuous_const
  exact ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (by fun_prop) continuous_const)).inter_right k

theorem located (g : feasible W β s x c d) : (x,population d) ∈ laws r W := by
  obtain ⟨_,a,l,_,n,u,_,_⟩ := g
  have p (i) : 0 ≤ population d i := sq_nonneg _
  have w (i) : population d i ≤ 1 :=
    (single_le_sum (fun j _ => p j) (mem_univ i)).trans_eq n
  exact ⟨⟨⟨⟨a,l⟩,p,w⟩,n⟩,u⟩

theorem score_cont (r : ℕ) (W : ℝ) :
    ContinuousOn (fun v : Pair r => score v.1 v.2) (laws r W) := by
  apply ContinuousOn.div (by unfold variance mean;fun_prop) (by unfold second;fun_prop)
  rintro ⟨x,q⟩ ⟨⟨⟨⟨a,_⟩,k,_⟩,n⟩,u⟩
  exact (second_pos (x := x) (q := q) a k n u).ne'

namespace Arc
variable (P : Arc)

theorem uniform (h : P.twin) (m : r < 4) :
    ∃ b < P.threshold, ∀ z ∈ laws r (2*P.T), score z.1 z.2 ≤ b := by
  by_cases j : (laws r (2*P.T)).Nonempty
  · obtain ⟨⟨x,q⟩,u,v⟩ := (bounded r (2*P.T)).exists_isMaxOn j (score_cont _ _)
    obtain ⟨⟨⟨⟨a,f⟩,l,_⟩,n⟩,g⟩ := u
    exact ⟨score x q,P.gap_at_three h a f l n g
      (second_pos (x := x) (q := q) a l n g) (by simpa using m),fun _ k => v k⟩
  exact ⟨0,P.fraction.1,fun z k => False.elim (j ⟨z,k⟩)⟩

end Arc

end Bandwidth

end ModularTime.Krylov
end
