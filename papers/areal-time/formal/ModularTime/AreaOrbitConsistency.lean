import ModularTime.AreaOrbitFinite

/-! Exact vanishing-error criterion below the single-reading threshold.
The access hypotheses say that at fixed required signal-to-noise
ratio a band retains a positive fraction of the available signal. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Filter Topology
set_option maxHeartbeats 1250000
variable {I J : Type*} {f : Filter I} {Z U δ : I → ℝ} {g C : ℝ}
  {L S R : I → J → ℝ}

def offered (S L R δ g : ℝ) := min R (precision S L δ g)

theorem growing_iff (hg : 0 ≤ g) (hd : ∀ i, 0 ≤ δ i) (hu : ∀ i, 1 ≤ U i)
    (hs : ∀ i j, 1 ≤ S i j) (hb : ∀ i j, S i j ≤ C)
    (hl : ∀ i j, S i j ≤ L i j) (hcap : ∀ i j, 1 ≤ R i j → L i j ≤ U i)
    (hnear : ∀ X : ℝ, 1 ≤ X → ∃ c > 0, ∃ D : ℝ, ∀ i, D ≤ U i →
      ∃ j, X ≤ R i j ∧ c*U i ≤ L i j)
    (hz : ∀ i j, offered (S i j) (L i j) (R i j) (δ i) g ≤ Z i)
    (hopt : ∀ i, 1 < Z i → ∃ j, Z i ≤ offered (S i j) (L i j) (R i j) (δ i) g) :
    Tendsto Z f atTop ↔ Tendsto U f atTop ∧ Tendsto (fun i => δ i/U i) f (𝓝 0) := by
  constructor
  · intro h
    have he : ∀ᶠ i in f, Z i ≤ U i ∧ δ i/U i ≤ (Z i)⁻¹ := by
      filter_upwards [h.eventually (eventually_gt_atTop 1),
        h.eventually (eventually_gt_atTop C)] with i hi hc
      obtain ⟨j,hj⟩ := hopt i hi
      obtain ⟨h1,h2⟩ := le_min_iff.mp hj
      have hu' := hcap i j (hi.le.trans h1)
      rcases (feasible (hs i j) (hl i j) (hd i) hg hi.le).mp h2 with h'|⟨h3,h4⟩
      · exact False.elim (hc.not_ge (h'.trans (hb i j)))
      have h5 : δ i*Z i ≤ U i :=
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (hd i)
          (one_le_rpow hi.le hg)) (zero_le_one.trans hi.le)).trans (h4.trans hu')
      refine ⟨h3.trans hu',?_⟩
      rw [← one_div,div_le_div_iff₀ (zero_lt_one.trans_le (hu i)) (zero_lt_one.trans hi),one_mul]
      exact h5
    refine ⟨tendsto_atTop.mpr fun x => ?_,?_⟩
    · filter_upwards [he,tendsto_atTop.mp h x] with i hi hx
      exact hx.trans hi.1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp h) (Eventually.of_forall fun i =>
        div_nonneg (hd i) (zero_le_one.trans (hu i))) (he.mono fun _ hh => hh.2)
  rintro ⟨hU,hδ⟩
  refine tendsto_atTop.mpr fun x => ?_
  let X := max 1 x
  have hx : 1 ≤ X := le_max_left _ _
  have hp := zero_lt_one.trans_le hx
  obtain ⟨c,hc,D,hD⟩ := hnear X hx
  have hr : 0 < X^g*X := by positivity
  filter_upwards [tendsto_atTop.mp hU D,tendsto_atTop.mp hU (X/c),
    hδ.eventually (gt_mem_nhds (div_pos hc hr))] with i hi hi' hd'
  obtain ⟨j,h1,h2⟩ := hD i hi
  apply le_trans (show x ≤ X from le_max_right _ _) (le_trans _ (hz i j))
  apply le_min h1
  apply (feasible (hs i j) (hl i j) (hd i) hg hx).mpr
  have h := (div_lt_div_iff₀ (zero_lt_one.trans_le (hu i)) hr).mp hd'
  exact Or.inr ⟨((div_le_iff₀ hc).mp hi').trans ((mul_comm _ _).le.trans h2),
    (mul_assoc _ _ _).le.trans (h.le.trans h2)⟩

end ModularTime.Gowdy.Typical
