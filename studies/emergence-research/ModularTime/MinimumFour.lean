import ModularTime.CompactLaws

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

def realized (r : ℕ) (W β : ℝ) : Prop :=
  ∃ (s : ℝ) (x : Fin r → ℝ) (c d : Fin r → ℂ), feasible W β s x c d

namespace Arc
variable (P : Arc)

theorem separates (h : P.twin) :
    ∃ b : ℝ, 0 < b ∧ b < P.threshold ∧
    ∀ α p : ℝ, 0 < α → 0 < p → p < 1 → b < α/p → α/p < P.threshold →
      IsLeast {r | realized r (2*P.T) (α/p)} 4 := by
  choose v e z using (fun n : Fin 4 => P.uniform h n.isLt)
  obtain ⟨i,_,k⟩ := exists_max_image univ v univ_nonempty
  obtain ⟨b,l,u⟩ := exists_between (max_lt P.fraction.1 (e i))
  obtain ⟨a,c⟩ := max_lt_iff.mp l
  refine ⟨b,a,u,?_⟩
  intro α p A B m t y
  obtain ⟨s,j,f⟩ := P.four A B m h y
  refine ⟨⟨s,P.line,export_setup B j (fun i => (P.line_mem i).1)
    (fun i => (P.line_mem i).2) P.weights_sum (P.line_null h) f⟩,?_⟩
  rintro r ⟨w,x,d,g,hg⟩
  by_contra! d4
  have f' := z ⟨r,d4⟩ _ (located hg)
  exact ((score_bound (div_pos A B) hg).trans_le (f'.trans (k ⟨r,d4⟩ (mem_univ _)))).not_ge
    (c.trans t).le

end Arc

/-- Infinitely many widths with a nonempty open interval of ratios
requiring four levels. Every smaller finite rank is ruled out in complex
spectral coordinates. The construction has four levels and a fifth ambient one. -/
theorem minimum_four (n : ℕ) (k : 1 ≤ n) :
    ∃ W b B, (2*(n:ℝ)+2)*π < W ∧ W < (2*(n:ℝ)+3)*π ∧
      (0:ℝ) < b ∧ b < B ∧ B < 1 ∧
      ∀ α p : ℝ, 0 < α → 0 < p → p < 1 → b < α/p → α/p < B →
        IsLeast {r | realized r W (α/p)} 4 := by
  have j : π ≤ (n:ℝ)*π := le_mul_of_one_le_left pi_pos.le (by exact_mod_cast k)
  obtain ⟨P,g,f⟩ := Arc.synchronized j (sin_nat_mul_pi n)
  obtain ⟨b,v,t,r⟩ := P.separates f
  refine ⟨2*P.T,b,P.threshold,?_,?_,v,t,P.fraction.2,r⟩
  · rw [Arc.T,g,show P.φ = P.θ from f]
    linarith [P.angle]
  rw [Arc.T,g]
  linarith [P.edge]

end Bandwidth

end ModularTime.Krylov
end
