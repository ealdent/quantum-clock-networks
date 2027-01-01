import LapseShellGrowth

/-! # Forced growth, including after deleting any finite set of modes -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

namespace Array

variable {d a : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Array d E) {A b : ℝ}

theorem necessary (hd : 0 < d) (hm : s.Mass a) (hb : 0 < b) (hk : s.Contact b)
    (hV : ∀ k, power (s.back k) ≤ A)
    (hδ : s.Drift (d+a) A) (C : ℝ) :
    ∃ᶠ k in cofinite, ∃ i, C * height k^(d+a-1) < s.skew k i := by
  by_contra hh
  rw [not_frequently,eventually_cofinite] at hh
  let T := {k | ¬ ¬ ∃ i, C * height k^(d+a-1) < s.skew k i}
  have ht : T.Finite := hh
  obtain ⟨M,hM⟩ := ((ht.prod (Set.finite_univ (α:=Fin d))).image
    (fun p => s.skew p.1 p.2)).bddAbove
  let B := max (max A 0) (max C M)
  have ha : A ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hn : 0 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hc : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB : M ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine s.obstruction hd hm hb hk (A:=B) ?_ ?_ ?_
  · intro k
    exact ((hV k).trans ha).trans (le_mul_of_one_le_right hn
      (one_le_pow₀ (height_one k)))
  · exact fun k i => (hδ k i).trans (mul_le_mul_of_nonneg_right ha
      (pow_nonneg (height_pos k).le _))
  intro k i
  have he : s.skew k i ≤ B * height k^(d+a-1) := by
    by_cases ht : k ∈ T
    · have hl : s.skew k i ≤ M := hM ⟨(k,i),⟨ht,Set.mem_univ _⟩,rfl⟩
      exact (hl.trans hB).trans (le_mul_of_one_le_right hn
        (one_le_pow₀ (height_one k)))
    have hl : s.skew k i ≤ C * height k^(d+a-1) :=
      le_of_not_gt (fun hi => ht (not_not.mpr ⟨i,hi⟩))
    exact hl.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg (height_pos k).le _))
  refine (mul_le_mul_of_nonneg_left he (height_pos k).le).trans_eq ?_
  rw [mul_left_comm,←pow_succ',Nat.sub_add_cancel (show 1 ≤ d+a by omega)]

omit [InnerProductSpace ℂ E] in
theorem drift_of_bound (hd : 2 ≤ d+a)
    (hδ : ∀ k i, s.defect k i ≤ A) : s.Drift (d+a) A := by
  intro k i
  have hn : 0 ≤ A := (add_nonneg (power_nonneg _) (power_nonneg _)).trans (hδ k i)
  exact (mul_le_mul_of_nonneg_left (hδ k i) (sq_nonneg _)).trans
    ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (height_one k) hd) hn))

theorem critical_skew (hd : 0 < d) (h : 2 ≤ d+a)
    (hm : s.Mass a) (hb : 0 < b) (hk : s.Contact b)
    (hV : ∀ k, power (s.back k) ≤ A)
    (hδ : ∀ k i, s.defect k i ≤ A) (C : ℝ) :
    ∃ᶠ k in cofinite, ∃ i, C * height k^(d+a-1) < s.skew k i :=
  s.necessary hd hm hb hk hV (s.drift_of_bound h hδ) C

end Array
#print axioms Array.necessary
#print axioms Array.critical_skew
end ADM.LapseShell
