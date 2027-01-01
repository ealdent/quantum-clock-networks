import SignalInfo.Sharp.SeparationData

/-! Strict separation for the weighted problem. Only support tests with
unit entropy coefficient are needed, including when a putative separator
would assign entropy zero weight. -/
noncomputable section
namespace SignalRead.Sharp
open SignalInfo Matrix Finset Filter Topology

variable {n : ℕ} {p : Fin n → ℝ} {u c : ℝ}

private theorem coordinates (f : ScoreSpace n →L[ℝ] ℝ) :
    ∃ (d : Fin n → ℝ) (t r : ℝ), ∀ (x : Fin n → ℝ) (y z : ℝ),
      f (x,y,z) = (∑ i, d i * x i) + t * y + r * z := by
  let e (i : Fin n) : ScoreSpace n := (Pi.single i 1,0,0)
  refine ⟨fun i => f (e i),f (0,1,0),f (0,0,1),fun x y z => ?_⟩
  have sum : (∑ i, x i • e i) = (x,0,0) := by
    ext j <;> simp [e,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  have eq : (x,y,z) = (∑ i, x i • e i) + y • ((0,1,0) : ScoreSpace n) +
      z • ((0,0,1) : ScoreSpace n) := by
    rw [sum]
    simp
  rw [eq,map_add,map_add,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

private theorem decreasingRay {a z q : ℝ} (b : ∀ x : ℝ, 0 ≤ x → z - a*x < q) :
    0 ≤ a := by
  by_contra! h
  have gap : 0 ≤ q-z := by linarith [b 0 le_rfl]
  have neg : 0 < -a := by linarith
  have bad := b ((q-z)/(-a)) (div_nonneg gap neg.le)
  linarith only [bad,mul_div_cancel₀ (q-z) neg.ne']

private theorem scaleTest (L : RMat (Fin n) →ₗ[ℝ] ℝ)
    (tests : ∀ (d : Fin n → ℝ) (t : ℝ), 0 ≤ t →
      ∃ G ∈ freeDensities n, (∑ i, d i * p i) + t * u + c ≤
        (∑ i, d i * G i i) + t * L G + seriesEntropy G)
    (d : Fin n → ℝ) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    ∃ G ∈ freeDensities n, (∑ i, d i * p i) + t * u + r * c ≤
      (∑ i, d i * G i i) + t * L G + r * seriesEntropy G := by
  obtain ⟨G,g,h⟩ := tests (fun i => d i / r) (t/r) (div_nonneg ht hr.le)
  refine ⟨G,g,?_⟩
  have eq (x : ℝ) : r * (x / r) = x := mul_div_cancel₀ x hr.ne'
  have h' := mul_le_mul_of_nonneg_left h hr.le
  simp only [mul_add,mul_sum,← mul_assoc,eq] at h'
  exact h'

/-- Each supporting test can use its own free-diagonal density. Strict
separation yields a single witness for the prescribed diagonal and
both lower bounds. No positivity assumption on the target entropy
or on the score is needed here. -/
theorem weightedSeparation [NeZero n] (L : RMat (Fin n) →ₗ[ℝ] ℝ)
    (tests : ∀ (d : Fin n → ℝ) (t : ℝ), 0 ≤ t →
      ∃ G : RMat (Fin n), G.PosSemidef ∧ G.trace = 1 ∧ (∀ i j, 0 ≤ G i j) ∧
        (∑ i, d i * p i) + t * u + c ≤ (∑ i, d i * G i i) + t * L G + seriesEntropy G) :
    ∃ G ∈ programSet p c, u ≤ L G := by
  have planes (d : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
      ∃ G ∈ freeDensities n, (∑ i, d i * p i) + t * u + c ≤
        (∑ i, d i * G i i) + t * L G + seriesEntropy G := by
    obtain ⟨G,g,tr,nn,h⟩ := tests d t ht
    exact ⟨G,⟨g,tr,nn⟩,h⟩
  suffices inside : (p,u,c) ∈ scoreRegion L by
    obtain ⟨G,⟨g,_,nn⟩,e,b,s⟩ := inside
    refine ⟨G,⟨⟨g,fun i => congrFun e.symm i,fun i j _ => ?_⟩,s⟩,b⟩
    simpa using nn i j
  by_contra outside
  obtain ⟨f,q,below,above⟩ :=
    geometric_hahn_banach_closed_point (scoreRegionConvex L) (scoreRegionClosed L) outside
  obtain ⟨d,t,r,expansion⟩ := coordinates f
  rw [expansion] at above
  have sep (G : RMat (Fin n)) (g : G ∈ freeDensities n) (y z : ℝ)
      (hy : y ≤ L G) (hz : z ≤ seriesEntropy G) :
      (∑ i, d i * G i i) + t * y + r * z < q := by
    have b := below (G.diag,y,z) ⟨G,g,rfl,hy,hz⟩
    rw [expansion] at b
    exact b
  obtain ⟨A,a,_⟩ := planes 0 0 le_rfl
  obtain ⟨M,m,top⟩ := (freeDensitiesCompact n).exists_isMaxOn ⟨A,a⟩ freeEntropyContinuous
  let z := (∑ i, d i * M i i) + t * L M + r * seriesEntropy M
  have ht : 0 ≤ t := by
    refine decreasingRay (z := z) (q := q) fun x hx => ?_
    unfold z
    linarith only [sep M m (L M-x) _ (sub_le_self _ hx) le_rfl]
  have hr : 0 ≤ r := by
    refine decreasingRay (z := z) (q := q) fun x hx => ?_
    unfold z
    linarith only [sep M m _ (seriesEntropy M-x) le_rfl (sub_le_self _ hx)]
  -- Perturb the entropy coefficient by ε > 0. Compactness bounds the
  -- extra term uniformly even if the test witness changes with ε.
  let ε (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim' : Tendsto (fun k => q + ε k * (seriesEntropy M-c)) atTop (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).add
      (lim.mul (tendsto_const_nhds (x := seriesEntropy M-c)))
  apply above.not_ge
  refine ge_of_tendsto' lim' fun k => ?_
  have pos : 0 < ε k := by unfold ε; positivity
  obtain ⟨G,g,h⟩ := scaleTest L planes d ht (add_pos_of_nonneg_of_pos hr pos)
  have b := sep G g _ _ le_rfl le_rfl
  linarith only [h,b,mul_le_mul_of_nonneg_left (top g) pos.le]

end SignalRead.Sharp
