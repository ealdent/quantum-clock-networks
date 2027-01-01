import TorusGravitonSurveyBase
import TorusGravitonDecode

/-! # A deterministic decoder with two observation tolerances -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set

/-- One choice of radii and one total reader work for all target accuracies. -/
structure Fit (U : Set Scene) (g : Scene → Tag → ℂ) (J : ℕ → Scene → ℝ)
    (F : Scene → Edge.Parameters) where
  radius : ℕ → ℝ
  pos : ∀ m, 0 < radius m
  read : ℕ → (Tag → ℂ) → ℝ → Scene
  mem : ∀ m y z, read m y z ∈ U
  accurate : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ r ∈ U, ∀ y z,
    dist y (g r) < radius m → |z - J m r| < 1 / Real.sqrt (m + 1 : ℝ) →
    dist (F (read m y z)) (F r) < ε

variable {U : Set Scene} {g : Scene → Tag → ℂ} {J : ℕ → Scene → ℝ}
  {F : Scene → Edge.Parameters}

/-- Keep the scalar constraint closed. On this compact set of pairs, the
excess over the worst equal-signature error vanishes when the signatures agree. -/
private theorem pair_radius {j : Scene → ℝ} {t η : ℝ}
    (hU : IsCompact U) (hne : U.Nonempty) (hg : ContinuousOn g U)
    (hj : ContinuousOn j U) (hF : ContinuousOn F U) (ht : 0 ≤ t) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ U, ∀ q ∈ U, dist (g r) (g q) < 2 * δ →
      |j r - j q| ≤ t → ∃ a ∈ U, ∃ b ∈ U, g a = g b ∧ |j a - j b| ≤ t ∧
        dist (F r) (F q) ≤ dist (F a) (F b) + η := by
  let K := {p ∈ U ×ˢ U | |j p.1 - j p.2| ≤ t}
  have hsub : K ⊆ U ×ˢ U := inter_subset_left
  have hJ : ContinuousOn (fun p => |j p.1 - j p.2|) (U ×ˢ U) :=
    (continuous_fst.sub continuous_snd).abs.comp_continuousOn (hj.prodMap hj)
  have hK : IsCompact K := (hU.prod hU).of_isClosed_subset
    (hJ.preimage_isClosed_of_isClosed (hU.prod hU).isClosed (isClosed_Iic (a := t)))
    hsub
  let G (p : Scene × Scene) := dist (g p.1) (g p.2)
  let L (p : Scene × Scene) := dist (F p.1) (F p.2)
  have hG : ContinuousOn G K :=
    (continuous_fst.dist continuous_snd).comp_continuousOn ((hg.prodMap hg).mono hsub)
  have hL : ContinuousOn L K :=
    (continuous_fst.dist continuous_snd).comp_continuousOn ((hF.prodMap hF).mono hsub)
  let E := {p ∈ K | G p = 0}
  have hE : IsCompact E := hK.of_isClosed_subset
    (hG.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := 0)))
    inter_subset_left
  obtain ⟨r₀, hr₀⟩ := hne
  have he : E.Nonempty :=
    ⟨(r₀, r₀), ⟨⟨hr₀, hr₀⟩, by simpa using ht⟩, dist_self _⟩
  obtain ⟨w, hw, hmax⟩ := hE.exists_isMaxOn he (hL.mono fun _ hp => hp.1)
  have hc : ContinuousOn (fun p => max (L p - L w) 0) K :=
    (hL.sub continuousOn_const).sup continuousOn_const
  obtain ⟨d, hd, hm⟩ := compact_modulus hK hG hc (fun _ _ => dist_nonneg)
    (fun p hp hz => max_eq_right (sub_nonpos.mpr (hmax ⟨hp, hz⟩))) η hη
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro r hr q hq hclose hjq
  rw [two_mul, add_halves] at hclose
  have hb := hm (r, q) ⟨⟨hr, hq⟩, hjq⟩ hclose
  refine ⟨w.1, hw.1.1.1, w.2, hw.1.1.2, dist_eq_zero.mp hw.2, hw.1.2, ?_⟩
  exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans ((le_abs_self _).trans hb))

/-- A reader selects a feasible scene whenever one exists, with an arbitrary
fixed fallback in the compact set. Only the scalar resolution is prescribed. -/
theorem fit (hU : IsCompact U) (hne : U.Nonempty) (hg : ContinuousOn g U)
    (hJ : ∀ m, ContinuousOn (J m) U) (hF : ContinuousOn F U)
    (hsep : ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ r ∈ U, ∀ q ∈ U,
      g r = g q → |J m r - J m q| ≤ 2 / Real.sqrt (m + 1 : ℝ) → dist (F r) (F q) < ε) :
    Nonempty (Fit U g J F) := by
  classical
  choose δ hδ hpair using fun m : ℕ =>
    pair_radius hU hne hg (hJ m) hF (t := 2 / Real.sqrt (m + 1 : ℝ))
      (η := 1 / (m + 1 : ℝ)) (by positivity) (by positivity)
  let candidates (m : ℕ) (y : Tag → ℂ) (z : ℝ) :=
    {q ∈ U | dist y (g q) < δ m ∧ |z - J m q| < 1 / Real.sqrt (m + 1 : ℝ)}
  let read (m : ℕ) (y : Tag → ℂ) (z : ℝ) :=
    if h : (candidates m y z).Nonempty then h.choose else hne.choose
  have mem (m y z) : read m y z ∈ U := by
    unfold read
    split
    · next h => exact h.choose_spec.1
    · exact hne.choose_spec
  refine ⟨⟨δ, hδ, read, mem, ?_⟩⟩
  intro ε hε
  filter_upwards [hsep (ε / 2) (half_pos hε),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))]
    with m hm hs r hr y z hy hz
  have hc : (candidates m y z).Nonempty := ⟨r, hr, hy, hz⟩
  have hread : read m y z ∈ candidates m y z := by
    unfold read
    rw [dif_pos hc]
    exact hc.choose_spec
  obtain ⟨hy', hz'⟩ := hread.2
  have h₁ : dist (g (read m y z)) (g r) < 2 * δ m := by
    rw [two_mul]
    exact (dist_triangle_left _ _ y).trans_lt (add_lt_add hy' hy)
  have h₂ : |J m (read m y z) - J m r| ≤ 2 / Real.sqrt (m + 1 : ℝ) := by
    rw [← Real.dist_eq] at hz' hz ⊢
    exact (dist_triangle_left _ _ z).trans ((add_lt_add hz' hz).le.trans_eq
      (by rw [← add_div, one_add_one_eq_two]))
  obtain ⟨a, ha, b, hb, he, hj, hbound⟩ :=
    hpair m _ (mem m y z) r hr h₁ h₂
  exact hbound.trans_lt ((add_lt_add (hm a ha b hb he hj) hs).trans_eq (add_halves ε))

#print axioms fit

end ADM.Quantum.Osgood.Pair.Survey
