import SplitRecoveryScale

/-! # Sharpness at every ambient vector, including infinite-support states -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 700000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {x y : ℕ → H} {v : H}

/-- The scale in the lower bound is optimal even when the target lies outside the
polynomial space. This controls the norms of the images, without asserting vector convergence. -/
theorem Moments.sharp (h : Moments A V) (hJ : Realizes J) (v : H) :
    ∃ u : ℕ → Poly β κ,
      Tendsto (fun j => J (u j)) atTop (𝓝 v) ∧
      Tendsto (fun j => ‖J (A j (u j))‖) atTop (𝓝 (Real.sqrt V * ‖v‖)) := by
  classical
  let δ (k : ℕ) := 1 / ((k:ℝ) + 1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (k : ℕ) : 0 < δ k := by unfold δ; positivity
  let q (a : H) := Real.sqrt V * ‖a‖
  have hq : Continuous q := continuous_const.mul continuous_norm
  let P (k j : ℕ) (u : Poly β κ) := dist (J u) v < δ k ∧ dist ‖J (A j u)‖ (q v) < δ k
  have ok (k : ℕ) : ∀ᶠ j in atTop, ∃ u, P k j u := by
    obtain ⟨ε,he,hw⟩ := Metric.continuousAt_iff.mp (hq.continuousAt (x:=v)) (δ k / 2)
      (half_pos (hp k))
    obtain ⟨u,hu⟩ := hJ.dense.exists_dist_lt v (lt_min he (hp k))
    rw [dist_comm] at hu
    filter_upwards [Metric.tendsto_nhds.mp (h.first_norm hJ u) (δ k / 2) (half_pos (hp k))]
      with j hj
    refine ⟨u,(lt_min_iff.mp hu).2,?_⟩
    have hh := add_lt_add hj (hw (lt_min_iff.mp hu).1)
    rw [add_halves] at hh
    exact (dist_triangle _ (q (J u)) _).trans_lt hh
  let k (j : ℕ) := Nat.findGreatest (fun l => ∃ u, P l j u) j
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro l
    filter_upwards [ok l,eventually_ge_atTop l] with j hj hl
    exact Nat.le_findGreatest hl hj
  let u (j : ℕ) := if a : ∃ w, P (k j) j w then a.choose else 0
  have hu : ∀ᶠ j in atTop, P (k j) j (u j) := by
    filter_upwards [ok 0] with j hj
    have hw : ∃ w, P (k j) j w :=
      Nat.findGreatest_spec (P:=fun l => ∃ w, P l j w) (Nat.zero_le j) hj
    rw [show u j = hw.choose from dif_pos hw]
    exact hw.choose_spec
  refine ⟨u,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_⟩
  · intro ε he
    filter_upwards [hu,(hd.comp hk).eventually_lt_const he] with j hj he'
    exact hj.1.trans he'
  · intro ε he
    filter_upwards [hu,(hd.comp hk).eventually_lt_const he] with j hj he'
    exact hj.2.trans he'

/-- Strong convergence of the rescaled outputs cannot attain this bound, even
after a scalar shift allowed to vary with the cutoff. -/
theorem Graph.no_shifted_limit (hg : Graph J A x y) (h : Moments A V)
    (hJ : Realizes J) (h₁ : Centered A) (hx : Tendsto x atTop (𝓝 v)) (hv : v ≠ 0)
    (z : ℕ → ℂ) (w : H) : ¬ Tendsto (fun j => y j - z j • x j) atTop (𝓝 w) := by
  intro hb
  have hp := mul_pos (Real.sqrt_pos.mpr h.positive) (norm_pos_iff.mpr hv)
  obtain ⟨j,hj⟩ := (hg.uniform h hJ h₁ hx hb hp).exists
  have he := hj (z j)
  simp at he

#print axioms Moments.sharp
#print axioms Graph.no_shifted_limit
end ADM.SplitWick.Recovery
