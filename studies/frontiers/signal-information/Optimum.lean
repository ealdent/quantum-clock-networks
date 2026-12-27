import Frontiers.signal_information.extensions.Rays

/-! Transfer the primal-dual bound to mixed ensembles. The compactness
argument keeps the dimension of the optimizer fixed at the alphabet size.
Only the thresholds change. No continuity of arbitrarily large ensembles
and no uniform minimum eigenvalue is needed. -/
namespace SignalRead
open SignalInfo SignalLab Matrix Finset Topology Filter
open scoped Matrix.Norms.Operator
noncomputable section

variable {n : ℕ} {p : Fin n → ℝ} {c b : Fin n → Fin n → ℝ}

def obeys {E : Type} [Fintype E] [DecidableEq E] (R : Ensemble n E)
    (c : Fin n → Fin n → ℝ) :=
  ∀ i j, i ≠ j → c i j ≤ root (R.state i) (R.state j)

def ceiling (hp : ∀ i, 0 < p i) (c : Fin n → Fin n → ℝ) (s : ℝ) :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble n E),
    obeys R c → R.chi hp ≤ s

theorem loosen (h : ∀ i j, i ≠ j → b i j ≤ c i j)
    {G : RMat (Fin n)} (f : G ∈ Feasible p c) : G ∈ Feasible p b :=
  ⟨f.1, f.2.1, fun i j ne => (mul_le_mul_of_nonneg_left (h i j ne) (Real.sqrt_nonneg _)).trans
    (f.2.2 i j ne)⟩

variable [NeZero n] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
include sp

theorem strict_bound (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1) :
    ∃ G ∈ Feasible p c, (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) ∧
      (∀ i j, 0 ≤ G i j) ∧ ceiling hp c (seriesEntropy G) := by
  obtain ⟨G,h,_,_,_,_,best⟩ := certificate hp sp sym lt
  obtain ⟨pos,off,tight,nonneg⟩ := maximizer_kkt hp sp sym lt h best
  refine ⟨G,h,best,nonneg,?_⟩
  intro E _ _ _ R r
  rw [← exact_price h sp pos tight]
  apply R.mixed_bound hp sp sym r (matLog_isHermitian _) off
  rw [exp_matLog _ pos,tr_one sp h]
  exact zero_lt_one

def slack (c : Fin n → Fin n → ℝ) (k : ℕ) (i j : Fin n) :=
  c i j - 1 / ((k:ℝ)+1)

theorem closed_bound (sym : ∀ i j, c i j = c j i) (le : ∀ i j, i ≠ j → c i j ≤ 1) :
    ∃ G ∈ Feasible p c, (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) ∧
      (∀ i j, 0 ≤ G i j) ∧ ceiling hp c (seriesEntropy G) := by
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
  choose G f max pos cap using fun k => strict_bound hp sp (a k) (u k)
  have in0 (k : ℕ) := loosen (lo k) (f k)
  obtain ⟨H,h,φ,inc,lim⟩ := (feasible_isCompact hp sp).tendsto_subseq in0
  have ent : Tendsto (fun k => seriesEntropy (G (φ k))) atTop (𝓝 (seriesEntropy H)) :=
    (seriesEntropy_continuousOn sp H h).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall fun k => in0 (φ k)⟩)
  have entry (i j : Fin n) : Tendsto (fun k => G (φ k) i j) atTop (𝓝 (H i j)) :=
    ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp lim)
  refine ⟨H,⟨h.1,h.2.1,?_⟩,?_,fun i j => ge_of_tendsto' (entry i j) (fun k => pos (φ k) i j),?_⟩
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

/-- Complete finite mixed-state answer. The same choice of pure
signals attains the maximum over every finite output dimension. -/
theorem optimum (sym : ∀ i j, c i j = c j i) (le : ∀ i j, i ≠ j → c i j ≤ 1) :
    ∃ G ∈ Feasible p c, (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) ∧
      (∀ i j, 0 ≤ G i j) ∧ ceiling hp c (seriesEntropy G) ∧
      ∃ (x : Vectors n n) (u : Units x), gram p x = toComplex G ∧
        obeys (pureSignals u) c ∧ (pureSignals u).chi hp = seriesEntropy G := by
  obtain ⟨G,h,best,pos,cap⟩ := closed_bound hp sp sym le
  obtain ⟨x,u,g,s,o⟩ := realize_bound hp sp h
  refine ⟨G,h,best,pos,cap,x,u,g,?_,(pure_chi u hp).trans s⟩
  intro i j ne
  rw [pure_root]
  exact o i j ne

end
end SignalRead
