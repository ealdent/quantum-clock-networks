import SignalInfo.Extension.Countable

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}

def feasible (R : Fin n → Density) (c : Fin n → Fin n → ℝ) :=
  ∀ i j, i ≠ j → c i j ≤ fidelity R i j

theorem fidelityBounds (R : Fin n → Density) (i j : Fin n) :
    0 ≤ fidelity R i j ∧ fidelity R i j ≤ 1 := by
  let f m := fidelities (flagged R m) i j
  have a (m : ℕ) : 0 ≤ f m := root_ge _ _
  have b (m : ℕ) : f m ≤ 1 := root_le ((flagged R m).ps i) ((flagged R m).ps j)
    ((flagged R m).tr i) ((flagged R m).tr j)
  refine ⟨le_liminf_of_le (isCoboundedUnder_ge_of_le atTop b) (Eventually.of_forall a),?_⟩
  apply liminf_le_of_le (isBoundedUnder_of_eventually_ge (Eventually.of_forall a))
  intro r hr
  obtain ⟨m,hm⟩ := hr.exists
  exact hm.trans (b m)

theorem slackEventually {R : Fin n → Density} (r : feasible R c) (k : ℕ) :
    ∀ᶠ m in atTop, obeys (flagged R m) (slack c k) := by
  unfold obeys
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases ne : i = j
  · exact Eventually.of_forall fun _ e => (e ne).elim
  have h : slack c k i j < fidelity R i j :=
    (sub_lt_self _ (by positivity : 0 < 1 / ((k : ℝ) + 1))).trans_le (r i j ne)
  have b : ∀ᶠ m in atTop, 0 ≤ fidelities (flagged R m) i j :=
    Eventually.of_forall fun _ => root_ge _ _
  exact (eventually_lt_of_lt_liminf h (isBoundedUnder_of_eventually_ge b)).mono
    fun _ hm _ => hm.le

/-- No monotonicity or convergence assumption on the flagged information
is needed for the upper bound. Compactness is used only on n by n matrices. -/
theorem countableUpper [NeZero n] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (le : ∀ i j, i ≠ j → c i j ≤ 1) :
    ∃ G ∈ Feasible p c, (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) ∧
      ∀ R : Fin n → Density, feasible R c → information R hp ≤ ↑(seriesEntropy G) := by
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
  choose G f max cap using fun k => strictBound (optimumToEntropy attained) hp sp (a k) (u k)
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
  · intro R r
    apply ge_of_tendsto' (EReal.tendsto_coe.mpr ent)
    intro k
    apply limsup_le_of_le (by isBoundedDefault)
    exact (slackEventually r (φ k)).mono fun m hm =>
      EReal.coe_le_coe_iff.mpr (cap (φ k) _ (flagged R m) hm)

/-- Transfer the bound to any values realized as limits of the cuts. -/
theorem limitTransfer [NeZero n] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (le : ∀ i j, i ≠ j → c i j ≤ 1)
    (R : Fin n → Density) (F : Fin n → Fin n → ℝ) (s : ℝ)
    (hf : ∀ i j, Tendsto (fun m => fidelities (flagged R m) i j) atTop (𝓝 (F i j)))
    (hs : Tendsto (fun m => (flagged R m).chi hp) atTop (𝓝 s))
    (ob : ∀ i j, i ≠ j → c i j ≤ F i j) :
    ∃ G ∈ Feasible p c, s ≤ seriesEntropy G := by
  obtain ⟨G,h,_,cap⟩ := countableUpper hp sp sym le
  have r : feasible R c := fun i j ne => (ob i j ne).trans_eq (hf i j).liminf_eq.symm
  exact ⟨G,h,EReal.coe_le_coe_iff.mp ((EReal.tendsto_coe.mpr hs).limsup_eq.symm.le.trans
    (cap R r))⟩

end SignalRead.Extension
