import SignalInfo.GMT.Statements

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open Filter Topology
section
variable {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
variable (hyp : EntropyBound) [NeZero n] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
include hyp sp

theorem strictBound (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1) :
    ∃ G ∈ Feasible p c, (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) ∧
      ceiling hp c (seriesEntropy G) := by
  obtain ⟨G,h,K,k,off,eq,best⟩ := certificate hp sp sym lt
  refine ⟨G,h,best,?_⟩
  intro E _ _ _ R r
  rw [← eq]
  apply (hyp R hp sp k off).trans
  unfold cert price
  apply sub_le_sub_left
  refine add_le_add le_rfl (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
  by_cases a : i ≠ j
  · rw [if_pos a,if_pos a]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (r i j a) (Real.sqrt_nonneg _)) (off i j a)
  · simp [a]

/-- As in SignalRead.closed_bound, compactness is needed only in the
fixed alphabet size. Here the strict bound takes (iii) as a hypothesis. -/
theorem limitBound (sym : ∀ i j, c i j = c j i) (le : ∀ i j, i ≠ j → c i j ≤ 1) :
    ∃ G ∈ Feasible p c, (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) ∧
      ceiling hp c (seriesEntropy G) := by
  have a (k : ℕ) (i j : Fin n) : slack c k i j = slack c k j i := by
    unfold slack; rw [sym i j]
  have t (k : ℕ) (i j : Fin n) : slack c k i j < c i j :=
    sub_lt_self _ (by positivity)
  have u (k : ℕ) (i j : Fin n) (ne : i ≠ j) : slack c k i j < 1 :=
    (t k i j).trans_le (le i j ne)
  have lo (k : ℕ) (i j : Fin n) (_ : i ≠ j) : slack c 0 i j ≤ slack c k i j := by
    unfold slack
    apply sub_le_sub_left
    exact one_div_le_one_div_of_le (by positivity) (by simp)
  choose G f max cap using fun k => strictBound hyp hp sp (a k) (u k)
  have in0 (k : ℕ) := loosen (lo k) (f k)
  obtain ⟨H,h,φ,inc,lim⟩ := (feasible_isCompact hp sp).tendsto_subseq in0
  have ent : Tendsto (fun k => seriesEntropy (G (φ k))) atTop (𝓝 (seriesEntropy H)) :=
    (seriesEntropy_continuousOn sp H h).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall fun k => in0 (φ k)⟩)
  have entry (i j : Fin n) : Tendsto (fun k => G (φ k) i j) atTop (𝓝 (H i j)) :=
    ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp lim)
  refine ⟨H,⟨h.1,h.2.1,?_⟩,?_,?_⟩
  · intro i j ne
    have m : Tendsto (fun k => slack c (φ k) i j) atTop (𝓝 (c i j)) := by
      have e := tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop
      simpa only [sub_zero] using (tendsto_const_nhds (x := c i j)).sub e
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul m) (entry i j)
      (fun k => (f (φ k)).2.2 i j ne)
  · intro A hA
    exact ge_of_tendsto' ent fun k => max (φ k) A
      (loosen (fun i j _ => (t (φ k) i j).le) hA)
  · intro E _ _ _ R req
    exact ge_of_tendsto' ent fun k => cap (φ k) E R
      (fun i j ne => (t (φ k) i j).le.trans (req i j ne))

end

theorem entropyToOptimum (hyp : EntropyBound) : SignalOptimum := by
  intro n _ p hp sp c sym _ le
  obtain ⟨G,h,best,cap⟩ := limitBound hyp hp sp sym le
  obtain ⟨x,u,_,g,o,s⟩ := real_signals hp sp h
  exact ⟨G,h,best,cap,x,u,g,o,s⟩

theorem optimumToEntropy (hyp : SignalOptimum) : EntropyBound := by
  intro n _ E _ _ _ R p hp sp K k off
  obtain ⟨G,_,_,cap,x,u,_,ob,s⟩ := hyp hp sp (c := fidelities R)
    (fun _ _ => root_symm _ _) (fun _ _ _ => root_ge _ _)
    (fun i j _ => root_le (R.ps i) (R.ps j) (R.tr i) (R.tr j))
  apply (cap E R (fun _ _ _ => le_rfl)).trans
  rw [← s,pure_chi]
  apply pure_bound k off hp sp x u
  intro i j ne
  have a := ob i j ne
  rw [pure_root,closeness] at a
  exact a

/-- Separate witness for (iv), independent of the conditional reductions. -/
theorem attained : SignalOptimum := by
  intro n _ p hp sp c sym _ le
  obtain ⟨G,h,best,_,cap,v⟩ := SignalRead.optimum hp sp sym le
  exact ⟨G,h,best,cap,v⟩

end SignalRead.GMT
