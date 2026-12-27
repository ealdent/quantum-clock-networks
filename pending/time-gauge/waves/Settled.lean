import Inside

/- Every solution settles, for every kind of homogeneous space. -/
namespace Settled
open Filter Topology Complex MeasureTheory Packet Paths Exact Runs Shared Fixed Trial Smooth Level Stands Undress Weigh Spread Cutoff Second Slowly Tight Local Inside Every
open scoped ContDiff

variable {n N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {w : World n V} {C a b : ℝ} {e : Fin N → Shape n} {f v ρ g u σ : ℝ → Shape n → V}

/-- What is known of every solution as a whole. -/
theorem rough (F : Fair w C a b e) (r : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) {ε : ℝ} (ε0 : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in atTop, Rough w f v M ε s := by
  obtain ⟨M₁, p₁, h₁⟩ := slowly F r hf Q ε0
  obtain ⟨M₂, p₂, h₂⟩ := calm F.smooth r hf Q
  have c0 := w.c0
  have cM := mul_nonneg c0 p₁
  refine ⟨M₁ + M₂ + w.c * M₁, by linarith, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with s k₁ k₂ s1
  have s0 : 0 < s := by linarith
  have P : ∀ p : ℝ, 0 < s ^ p := fun p => Real.rpow_pos_of_pos s0 p
  obtain ⟨of, -, -⟩ := ok_all F.smooth r hf s0
  have K : w.c * ‖pack (kin (f s))‖ ≤ M₁ * s ^ (w.r + 2 + ε) := by
    have k := mul_le_mul_of_nonneg_left k₁.2.2 (P (w.r + 2)).le
    have e1 : s ^ (w.r + 2) * (thin w s * ‖pack (kin (f s))‖) = w.c * ‖pack (kin (f s))‖ := by
      have : s ^ (w.r + 2) * s ^ (-(w.r + 2)) = 1 := by rw [← Real.rpow_add s0, add_neg_cancel, Real.rpow_zero]
      simp only [thin]; linear_combination (w.c * ‖pack (kin (f s))‖) * this
    have e2 : s ^ (w.r + 2 + ε) = s ^ (w.r + 2) * s ^ ε := Real.rpow_add s0 _ _
    rw [e1] at k; rw [e2]; linarith
  refine ⟨s1, by linarith [k₂.1], by linarith [k₂.2], fun j => ?_, K.trans (mul_le_mul_of_nonneg_right (by linarith) (P _).le)⟩
  have sq : (w.c * ‖pack (dir (axis j) (f s))‖) ^ 2 ≤ ((M₁ + M₂ + w.c * M₁) * s ^ (w.r / 2 + 1 + ε)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (Actual.slope_le of j) (sq_nonneg w.c)
    have h2 : ‖pack (f s)‖ * (w.c * ‖pack (kin (f s))‖) ≤ M₂ * (M₁ * s ^ (w.r + 2 + ε)) := mul_le_mul k₂.1 K (by positivity) p₂
    have h3 := mul_le_mul_of_nonneg_left h2 c0
    have h4 : s ^ (w.r + 2 + ε) ≤ (s ^ (w.r / 2 + 1 + ε)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul s0.le]; exact less s1 (by push_cast; linarith)
    have h5 : w.c * M₁ * M₂ ≤ (M₁ + M₂ + w.c * M₁) ^ 2 := by nlinarith [mul_nonneg cM p₂, mul_nonneg p₁ p₂, mul_nonneg p₁ cM]
    have h6 := mul_le_mul h5 h4 (P _).le (sq_nonneg _)
    rw [mul_pow, mul_pow]
    linarith
  exact (sq_le_sq₀ (by positivity) (by have := P (w.r / 2 + 1 + ε); positivity)).mp sq

variable [CompleteSpace V]

omit [CompleteSpace V] in
/-- The still state of the part inside is the part inside of the still state. -/
theorem cut_still (hU : ContDiff ℝ ∞ w.U) {R : ℝ} (R0 : 0 < R) (ε s : ℝ) :
    still (near w hU R) ε (fun s => put (cut R) (f s)) (fun s => put (cut R) (v s)) s = put (cut R) (still w ε f v s) := by
  funext x
  have gr : grow ε (fun s => put (cut R) (f s)) (fun s => put (cut R) (v s)) s x = ((cut R x : ℝ) : ℂ) • grow ε f v s x := by simp only [grow, put]; module
  by_cases h : cut R x = 0
  · have z : grow ε (fun s => put (cut R) (f s)) (fun s => put (cut R) (v s)) s x = 0 := by rw [gr, h, ofReal_zero, zero_smul]
    rw [still, dress_zero _ _ _ _ z, put, h, ofReal_zero, zero_smul]
  · have same : (near w hU R).U x = w.U x := held_same R0 h
    show exp (-(I * ε * ((-phase w s + -bend w s * (near w hU R).U x : ℝ) : ℂ))) • turn w.H (ε * -Clock.time w.k w.q s) (grow ε (fun s => put (cut R) (f s)) (fun s => put (cut R) (v s)) s x) =
      ((cut R x : ℝ) : ℂ) • (exp (-(I * ε * ((-phase w s + -bend w s * w.U x : ℝ) : ℂ))) • turn w.H (ε * -Clock.time w.k w.q s) (grow ε f v s x))
    rw [gr, map_smul, same, smul_comm]

omit [CompleteSpace V] in
theorem put_split {g : Shape n → ℝ} (hg : ContDiff ℝ ∞ g) {f : Shape n → V} (o : Ok f) : pack f = pack (put g f) + pack (put (fun x => 1 - g x) f) := by
  ext x; rw [add_at, o.at_, (put_ok hg o).at_, (put_ok (contDiff_const.sub hg) o).at_, put, put]; push_cast; module

/-- The still state is as small at large amplitudes as the solution. -/
theorem still_outer (T : Firm w C) {ε K R s : ℝ} (hε : ε * ε = 1) (R0 : 0 < R) (of : Ok (f s)) (ov : Ok (v s))
    (h : ∀ j, ‖pack (put (coord j) (f s))‖ ≤ K ∧ ‖pack (put (coord j) (v s))‖ ≤ K) : ‖pack (put (fun x => 1 - cut R x) (still w ε f v s))‖ ≤ n * K / R := by
  have o := still_ok (w := w) (ε := ε) T of ov
  have og := grow_ok (ε := ε) of ov
  have each : ∀ j, ‖pack (put (coord j) (still w ε f v s))‖ ≤ K := fun j => by
    have hc := coord_smooth (n := n) j
    have e1 : ‖pack (put (coord j) (still w ε f v s))‖ = ‖pack (put (coord j) (grow ε f v s))‖ := norm_same (put_ok hc o) (put_ok hc og) fun x => by
      rw [norm_put, norm_put, still, norm_dress w.sym]
    have e2 : pack (put (coord j) (grow ε f v s)) = (1 / 2 : ℂ) • (pack (put (coord j) (f s)) + (I * ε : ℂ) • pack (put (coord j) (v s))) := by
      ext x; rw [(put_ok hc og).at_, smul_at, add_at, smul_at, (put_ok hc of).at_, (put_ok hc ov).at_]; simp only [put, grow]; module
    rw [e1, e2]; exact mix hε (h j).1 (h j).2
  refine (outer R0 o).trans ?_
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  calc _ ≤ 1 / R * (n * K) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- **Every solution settles, for every fair energy of the shape.** With its
    phases and the one time taken out, the solution as a whole changes less and
    less. -/
theorem settled (F : Fair w C a b e) (r : w.Runs f v ρ) (hf : Sm f) {A m : ℝ} (Q : Mild w f ρ A m) {ε : ℝ} (hε : ε * ε = 1) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ b, S ≤ b → ∀ t, b ≤ t → ‖pack (still w ε f v t) - pack (still w ε f v b)‖ ≤ δ := by
  have T := F.toFirm
  have fast := w.fast
  have r0 := w.r0
  obtain ⟨η, hη⟩ : ∃ η, η = (3 * w.q - 2 * w.r - 1) / 4 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; linarith
  obtain ⟨M, M0, hM⟩ := rough F r hf Q η0
  choose K K0 hK using fun j => tight T.smooth r hf Q M0 (by rw [hη]; linarith : w.r / 2 + 1 + η < w.q + 1) j (hM.mono fun s h => h.slope j)
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ j, K j := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; exact Finset.sum_nonneg fun j _ => K0 j
  -- the amplitude R beyond which little is left
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + 4 * (n * L) / δ := ⟨_, rfl⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have R0 : 0 < R := by rw [hR]; positivity
  have out : n * L / R ≤ δ / 4 := by
    rw [div_le_iff₀ R0, hR]
    have : δ / 4 * (1 + 4 * (n * L) / δ) = δ / 4 + n * L := by field_simp
    rw [this]; linarith
  obtain ⟨S₁, M', B, m', Kn⟩ := inside T.smooth r hf Q η0 (by rw [hη]; linarith) M0 hM R0
  obtain ⟨G, TT⟩ := near_tame T.smooth R0
  have RR : (near w T.smooth R).Runs (fun s => put (cut R) (f s)) (fun s => put (cut R) (v s)) (leaked w (cut R) f ρ) := weighed T.smooth r hf (cut_smooth R) fun x hx => held_same R0 hx
  obtain ⟨B', B'0, hB⟩ := rests TT RR Kn hε
  have dec : ∀ᶠ b : ℝ in atTop, B' * b ^ (-((m' - 1) / 2)) ≤ δ / 2 := dies B' (by have := Kn.one; linarith) (by linarith)
  obtain ⟨S₂, hS⟩ := eventually_atTop.mp (dec.and (eventually_all.mpr hK))
  refine ⟨max S₁ S₂, Kn.S1.trans (le_max_left _ _), fun b hb t ht => ?_⟩
  have b1 := (le_max_left _ _).trans hb
  have b2 := (le_max_right _ _).trans hb
  have one : ∀ s, max S₁ S₂ ≤ s → Ok (still w ε f v s) ∧ ‖pack (put (fun x => 1 - cut R x) (still w ε f v s))‖ ≤ δ / 4 := fun s hs => by
    have s1 := Kn.S1.trans ((le_max_left _ _).trans hs)
    obtain ⟨of, ov, -⟩ := ok_all T.smooth r hf (by linarith : 0 < s)
    refine ⟨still_ok T of ov, (still_outer T (K := L) hε R0 of ov fun j => ?_).trans out⟩
    have h1 := (hS s ((le_max_right _ _).trans hs)).2 j
    have h2 := Finset.single_le_sum (f := K) (fun j _ => K0 j) (Finset.mem_univ j)
    rw [hL]
    exact ⟨h1.1.trans h2, h1.2.trans h2⟩
  obtain ⟨o1, x1⟩ := one b hb
  obtain ⟨o2, x2⟩ := one t (hb.trans ht)
  have inn := (hB b b1 t ht).trans (hS b b2).1
  rw [cut_still T.smooth R0, cut_still T.smooth R0] at inn
  rw [put_split (cut_smooth R) o1, put_split (cut_smooth R) o2]
  revert inn x1 x2
  generalize pack (put (cut R) (still w ε f v t)) = X₁
  generalize pack (put (cut R) (still w ε f v b)) = X₂
  generalize pack (put (fun x => 1 - cut R x) (still w ε f v t)) = Y₁
  generalize pack (put (fun x => 1 - cut R x) (still w ε f v b)) = Y₂
  intro x1 x2 inn
  rw [show X₁ + Y₁ - (X₂ + Y₂) = (X₁ - X₂) + (Y₁ - Y₂) by abel]
  have := (norm_add_le (X₁ - X₂) (Y₁ - Y₂)).trans (add_le_add inn (norm_sub_le Y₁ Y₂))
  linarith

#print axioms rough
#print axioms cut_still
#print axioms settled
end Settled
