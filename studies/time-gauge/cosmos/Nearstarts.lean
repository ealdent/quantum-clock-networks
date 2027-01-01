import Nearsize

/- **The starts of histories near the size at which the start is given.**

What a state says at a start is its sum against a packet (`Manystarts.begun`), and the square of this is the weight of the start (`Mostgood.heft`). The window of a start has a fixed radius `R`, which may be larger than `d`. But for large `K` a packet is only about `1 / √K` wide, so it sees hardly more than the sizes near its start.

**What is proved.**
1. `near_sum`: the starts with sizes within `d` of `a₀` say nearly only what the state says within `3 d`. All the rest counts with the factor `1 / (d² K)`.
2. `near_starts`: let `e` be the amount of the state at the size `a₀` (`Nearsize.amount`). Finitely many starts in the slab have together at least the weight `c d e`, and any starts in the slab at most `C d e`. A question `Z` that sees nothing at the size `a₀` sees in them at most `C ‖Z‖² d³ e`.
3. `hardly_starts`: so the squares of what `Z` sees in the answers at any starts in the slab add up to at most `C ‖Z‖² d²` times the weight of finitely many starts in the same slab.

The numbers `c` and `C` do not depend on `d`, on `K`, on the state or on `Z`.

**What this does not show.** `d` is chosen first, and then `K` has to be large enough, at least `1 / d⁵`. This power is not the best. The windows of the starts have to stay in the range of sizes where the potential is positive. This is the condition `inside`, and `Smallwindow.at_rest` gives it. -/
namespace Nearstarts
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Goodwave Historywave Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldbalance Nearsize
open Fieldenergy (join join_cont)

variable {n : ℕ}

section
variable {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

/-! ### The starts near the size `a₀` -/

/-- A question can be asked before or after the packet. -/
theorem begun_ask [CompleteSpace W] [CompleteSpace W'] {R : ℝ} (R0 : 0 < R) (K : ℝ) (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) {Ψ : (Fin (n + 1) → ℝ) → W} (cΨ : Continuous Ψ) (Z : W →L[ℂ] W') (a k : Fin (n + 1) → ℝ) : Z (begun K R M₀ Ψ a k []) = begun K R M₀ (fun q => Z (Ψ q)) a k [] := by
  have i : Integrable fun q => lens K R M₀ a k [] q • Ψ q := box_integrable (δ := R) (a := a) ((lens_cont K R M₀ a k []).smul cΨ) fun q hq => by
    have := lens_size K R M₀ a k [] q
    rw [share_out R0 K M₀ [] (x := q - a) (box_far R0 hq)] at this
    rw [norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this), zero_smul]
  rw [begun_lens, begun_lens, ← Z.integral_comp_comm i]
  simp only [map_smul]

/-- The part of the sizes within `2 d` of `a₀`. It falls to zero at the distance `3 d`. -/
noncomputable def close (a₀ d : ℝ) (q : Fin (n + 1) → ℝ) : ℝ := max 0 (min 1 (3 - |q 0 - a₀| / d))

/-- This part is continuous. -/
theorem close_cont (a₀ d : ℝ) : Continuous (close (n := n) a₀ d) := by unfold close; fun_prop

/-- It is between zero and one. -/
theorem close_bounds (a₀ d : ℝ) (q : Fin (n + 1) → ℝ) : 0 ≤ close a₀ d q ∧ close a₀ d q ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Starts with sizes within `d` of `a₀` see the rest of the sizes only through the edge of their packets. -/
theorem close_far {a₀ d : ℝ} (d0 : 0 < d) {a x : Fin (n + 1) → ℝ} (h : |a 0 - a₀| ≤ d) : 1 - close a₀ d (a + x) ≤ d⁻¹ * √(far x) := by
  have t : |(a + x) 0 - a₀| ≤ d + √(far x) := by
    have e : (a + x) 0 - a₀ = (a 0 - a₀) + x 0 := by show a 0 + x 0 - a₀ = _; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add h (one_le x 0))
  have t' := mul_le_mul_of_nonneg_left t (inv_pos.mpr d0).le
  rw [mul_add, inv_mul_cancel₀ d0.ne', inv_mul_eq_div] at t'
  have s : 0 ≤ d⁻¹ * √(far x) := by positivity
  have m : 1 - d⁻¹ * √(far x) ≤ close a₀ d (a + x) := le_max_of_le_right (le_min (by linarith) (by linarith))
  linarith

/-- **The starts with sizes within `d` of `a₀` say nearly only what the state says within `3 d`.** The rest is at most `C / (d² K)` times the state in the whole region `B`, in which the windows of the starts are. -/
theorem near_sum [CompleteSpace W] {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (pos : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Φ : (Fin (n + 1) → ℝ) → W, Continuous Φ → ∀ (a₀ d : ℝ), 0 < d → ∀ (s₀ k₀ : Fin (n + 1) → ℝ) (B : Set (Fin (n + 1) → ℝ)), IsCompact B → ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)),
      (∀ z ∈ F, |spot K s₀ z.1 0 - a₀| ≤ d ∧ {q | far (q - spot K s₀ z.1) ≤ R ^ 2} ⊆ B) →
        ∑ z ∈ F, ‖begun K R M₀ Φ (spot K s₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ C * (∫ q in B ∩ {q | |q 0 - a₀| ≤ 3 * d}, ‖Φ q‖ ^ 2) + C / (d ^ 2 * K) * ∫ q in B, ‖Φ q‖ ^ 2 := by
  obtain ⟨C₁, C₁0, all⟩ := all_starts (W := W) pos R0 0
  obtain ⟨C₂, C₂0, win⟩ := Wholeweight.windows (W := W) pos R0
  refine ⟨2 * C₁ + 2 * C₂, by positivity, fun K K1 Φ cΦ a₀ d d0 s₀ k₀ B cB F hF => ?_⟩
  have K0 : 0 < K := by linarith
  have cc := close_cont (n := n) a₀ d
  have cn : Continuous fun q => ‖Φ q‖ ^ 2 := cΦ.norm.pow 2
  have iB : IntegrableOn (fun q => ‖Φ q‖ ^ 2) B := cn.continuousOn.integrableOn_compact cB
  have cI : Continuous fun q => (close a₀ d q : ℂ) • Φ q := (Complex.continuous_ofReal.comp cc).smul cΦ
  have mS : IsClosed {q : Fin (n + 1) → ℝ | |q 0 - a₀| ≤ 3 * d} := isClosed_le (by fun_prop) continuous_const
  have one := all K K1 (fun q => (close a₀ d q : ℂ) • Φ q) cI s₀ k₀ F B cB.measurableSet ((cI.norm.pow 2).continuousOn.integrableOn_compact cB) (fun z hz => (hF z hz).2) [] le_rfl
  have one' : ∫ q in B, ‖(close a₀ d q : ℂ) • Φ q‖ ^ 2 ≤ ∫ q in B ∩ {q | |q 0 - a₀| ≤ 3 * d}, ‖Φ q‖ ^ 2 := by
    have cBS : IsCompact (B ∩ {q : Fin (n + 1) → ℝ | |q 0 - a₀| ≤ 3 * d}) := cB.inter_right mS
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero cB.measurableSet (inter_subset_left : B ∩ {q : Fin (n + 1) → ℝ | |q 0 - a₀| ≤ 3 * d} ⊆ B) fun q hq => ?_]
    · refine integral_mono ((cI.norm.pow 2).continuousOn.integrableOn_compact cBS) (cn.continuousOn.integrableOn_compact cBS) fun q => ?_
      obtain ⟨c0, c1⟩ := close_bounds a₀ d q
      show ‖(close a₀ d q : ℂ) • Φ q‖ ^ 2 ≤ ‖Φ q‖ ^ 2
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c0]
      exact mul_le_of_le_one_left (norm_nonneg _) c1
    · have h : 3 * d < |q 0 - a₀| := not_le.mp fun h => hq.2 ⟨hq.1, h⟩
      have : 3 - |q 0 - a₀| / d ≤ 0 := by rw [sub_nonpos, le_div_iff₀ d0]; exact h.le
      have z : close a₀ d q = 0 := max_eq_left ((min_le_right _ _).trans this)
      rw [z]; simp
  obtain ⟨H, hH⟩ : ∃ H : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℂ, H = fun a x => (cut R (far x) : ℂ) * (1 - close a₀ d (a + x) : ℝ) := ⟨_, rfl⟩
  have back : ∀ a q : Fin (n + 1) → ℝ, a + (q - a) = q := fun a q => by abel
  have cH : ∀ a, Continuous fun q => H a (q - a) := fun a => by
    simp only [hH, back]
    exact (Wholeweight.cut_back R a).mul (Complex.continuous_ofReal.comp (continuous_const.sub cc))
  have two := win K K1 Φ s₀ k₀ F B cB.measurableSet iB (fun z hz => (hF z hz).2) H (fun z _ => (cH _).smul cΦ) (fun a x hx => by rw [hH]; simp [(cut_far R0 hx).1]) d⁻¹ (inv_pos.mpr d0).le 1 le_rfl (fun z hz x _ => by
    have c := (cut_le R (far x)).1
    obtain ⟨c0, c1⟩ := close_bounds a₀ d (spot K s₀ z.1 + x)
    rw [hH, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - close a₀ d (spot K s₀ z.1 + x)), pow_one]
    exact (mul_le_of_le_one_left (by linarith) c).trans (close_far d0 (hF z hz).1))
  have split : ∀ z ∈ F, ‖begun K R M₀ Φ (spot K s₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ 2 * ‖begun K R M₀ (fun q => (close a₀ d q : ℂ) • Φ q) (spot K s₀ z.1) (push K R k₀ z.2) []‖ ^ 2 + 2 * ‖∫ q, (Wholeweight.glow K M₀ (push K R k₀ z.2) (q - spot K s₀ z.1) * H (spot K s₀ z.1) (q - spot K s₀ z.1)) • Φ q‖ ^ 2 := fun z _ => by
    obtain ⟨a, ha⟩ : ∃ a, a = spot K s₀ z.1 := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = push K R k₀ z.2 := ⟨_, rfl⟩
    rw [← ha, ← hk]
    have cg : Continuous fun q => Wholeweight.glow K M₀ k (q - a) := (Wholeweight.glow_cont K M₀ k).comp (by fun_prop)
    have out : ∀ q, (∃ i, R < |q i - a i|) → (cut R (far (q - a)) : ℂ) = 0 := fun q hq => by rw [(cut_far R0 (box_far R0 (x := q - a) hq)).1]; simp
    have i₁ : Integrable fun q => (Wholeweight.glow K M₀ k (q - a) * (cut R (far (q - a)) : ℂ)) • (close a₀ d q : ℂ) • Φ q := box_integrable (δ := R) (a := a) ((cg.mul (Wholeweight.cut_back R a)).smul cI) fun q hq => by rw [out q hq, mul_zero, zero_smul]
    have i₂ : Integrable fun q => (Wholeweight.glow K M₀ k (q - a) * H a (q - a)) • Φ q := box_integrable (δ := R) (a := a) ((cg.mul (cH a)).smul cΦ) fun q hq => by rw [hH]; simp only [out q hq, zero_mul, mul_zero, zero_smul]
    have e : begun K R M₀ Φ a k [] = begun K R M₀ (fun q => (close a₀ d q : ℂ) • Φ q) a k [] + ∫ q, (Wholeweight.glow K M₀ k (q - a) * H a (q - a)) • Φ q := by
      rw [Wholeweight.begun_glow, Wholeweight.begun_glow, ← integral_add i₁ i₂]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [hH, back]
      rw [smul_smul, ← add_smul]
      congr 1
      push_cast
      ring
    rw [e]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (begun K R M₀ (fun q => (close a₀ d q : ℂ) • Φ q) a k []) (∫ q, (Wholeweight.glow K M₀ k (q - a) * H a (q - a)) • Φ q)) 2
    refine this.trans (add_sq_le.trans_eq ?_)
    ring
  refine (Finset.sum_le_sum split).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have i1 : 0 ≤ ∫ q in B ∩ {q | |q 0 - a₀| ≤ 3 * d}, ‖Φ q‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have i2 : 0 ≤ ∫ q in B, ‖Φ q‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have o := one.trans (mul_le_mul_of_nonneg_left one' C₁0)
  have t : C₂ * (d⁻¹ ^ 2 / K ^ 1) = C₂ / (d ^ 2 * K) := by rw [pow_one]; field_simp
  rw [t] at two
  have t1 : (2 * C₁ + 2 * C₂) / (d ^ 2 * K) = 2 * (C₁ / (d ^ 2 * K)) + 2 * (C₂ / (d ^ 2 * K)) := by ring
  have t2 : 0 ≤ C₁ / (d ^ 2 * K) := by positivity
  rw [t1]
  nlinarith [mul_nonneg C₂0 i1, mul_nonneg t2 i2]

/-- **Finitely many starts carry a fixed part of the state.** `Q` is a closed and bounded set, and `k₀` is a bounded set that contains all places near `Q`. -/
theorem enough [CompleteSpace W] (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) {R : ℝ} (R0 : 0 < R) :
    ∃ c K₀, 0 < c ∧ 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ : (Fin (n + 1) → ℝ) → W, Continuous Ψ → ∀ (s₀ b₀ : Fin (n + 1) → ℝ) (Q k₀ : Set (Fin (n + 1) → ℝ)), IsCompact Q → Bornology.IsBounded k₀ → (∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card (Fin (n + 1)) / K → a ∈ k₀) →
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ k₀) ∧ c * ∫ q in Q, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ b₀ x) := by
  classical
  obtain ⟨c, K₀, c0, K1, h⟩ := nothing_missed (W := W) M₀ R0
  refine ⟨c / 2, K₀, by positivity, K1, fun K hK Ψ cΨ s₀ b₀ Q k₀ cQ bk inside => ?_⟩
  have K0 : 0 < K := by linarith
  have finite := Manytones.places_few bk K0 s₀
  obtain ⟨sm, low⟩ := h K hK Ψ cΨ s₀ b₀ Q cQ finite.toFinset fun m ⟨q, hq, hm⟩ => finite.mem_toFinset.mpr (inside q hq _ hm)
  have pick : ∀ m : Fin (n + 1) → ℤ, ∃ N : Finset (Fin (n + 1) → ℤ), (∑' k, ‖begun K R M₀ Ψ (spot K s₀ m) (push K R b₀ k) []‖ ^ 2) / 2 ≤ ∑ k ∈ N, ‖begun K R M₀ Ψ (spot K s₀ m) (push K R b₀ k) []‖ ^ 2 := fun m => by
    have t0 : 0 ≤ ∑' k, ‖begun K R M₀ Ψ (spot K s₀ m) (push K R b₀ k) []‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    rcases t0.eq_or_lt with z | p
    · exact ⟨∅, by rw [← z]; simp⟩
    · obtain ⟨N, hN⟩ := ((sm m).hasSum.eventually (lt_mem_nhds (by linarith : (∑' k, ‖begun K R M₀ Ψ (spot K s₀ m) (push K R b₀ k) []‖ ^ 2) / 2 < ∑' k, ‖begun K R M₀ Ψ (spot K s₀ m) (push K R b₀ k) []‖ ^ 2))).exists
      exact ⟨N, hN.le⟩
  choose N hN using pick
  refine ⟨finite.toFinset ×ˢ finite.toFinset.biUnion N, fun x hx => finite.mem_toFinset.mp (Finset.mem_product.mp hx).1, ?_⟩
  rw [Finset.sum_product]
  have : ∀ m ∈ finite.toFinset, (∑' k, ‖begun K R M₀ Ψ (spot K s₀ m) (push K R b₀ k) []‖ ^ 2) / 2 ≤ ∑ k ∈ finite.toFinset.biUnion N, heft K R M₀ Ψ (start K R s₀ b₀ (m, k)) := fun m hm =>
    (hN m).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem N hm) fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ (Finset.sum_le_sum this)
  rw [← Finset.sum_div]
  linarith

/-- A box with less in it. -/
theorem box_less {a a' b b' ρ ρ' : ℝ} (h₁ : a' ≤ a) (h₂ : b ≤ b') (h₃ : ρ ≤ ρ') : (box a b ρ : Set (Fin (n + 1) → ℝ)) ⊆ box a' b' ρ' := fun _ hq =>
  ⟨⟨h₁.trans hq.1.1, hq.1.2.trans h₂⟩, fun x => (hq.2 x).trans h₃⟩

/-- The starts within `d` of `a₀`, for `K` large enough for `d`: the large box counts only with the factor `d³`. -/
theorem near_box [CompleteSpace W] {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (pos : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Φ : (Fin (n + 1) → ℝ) → W, Continuous Φ → ∀ a₀ d : ℝ, 0 < d → 1 / d ^ 5 ≤ K → ∀ (s₀ k₀ : Fin (n + 1) → ℝ) (α β r₁ r₂ X Y : ℝ), ∫ q in box α β r₂, ‖Φ q‖ ^ 2 ≤ X → ∫ q in box (a₀ - 3 * d) (a₀ + 3 * d) r₂, ‖Φ q‖ ^ 2 ≤ Y → ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)),
      (∀ z ∈ F, spot K s₀ z.1 ∈ box (a₀ - d) (a₀ + d) r₁ ∧ {q | far (q - spot K s₀ z.1) ≤ R ^ 2} ⊆ box α β r₂) →
        ∑ z ∈ F, ‖begun K R M₀ Φ (spot K s₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ C * (Y + d ^ 3 * X) := by
  obtain ⟨C, C0, near⟩ := near_sum (W := W) pos R0
  refine ⟨C, C0, fun K K1 Φ cΦ a₀ d d0 hK s₀ k₀ α β r₁ r₂ X Y hX hY F hF => ?_⟩
  have K0 : 0 < K := by linarith
  have cn : Continuous fun q => ‖Φ q‖ ^ 2 := cΦ.norm.pow 2
  have cut : (box α β r₂ : Set (Fin (n + 1) → ℝ)) ∩ {q | |q 0 - a₀| ≤ 3 * d} ⊆ box (a₀ - 3 * d) (a₀ + 3 * d) r₂ := fun q hq => by
    have := abs_le.mp (show |q 0 - a₀| ≤ 3 * d from hq.2)
    exact ⟨⟨by linarith, by linarith⟩, hq.1.2⟩
  have edge : 1 / (d ^ 2 * K) ≤ d ^ 3 := by
    rw [div_le_iff₀ (by positivity)] at hK ⊢
    linarith
  have s := near K K1 Φ cΦ a₀ d d0 s₀ k₀ _ (Everyfield.box_compact α β r₂) F fun z hz => ⟨abs_le.mpr ⟨by linarith [(hF z hz).1.1.1], by linarith [(hF z hz).1.1.2]⟩, (hF z hz).2⟩
  have i := (setIntegral_mono_set (cn.continuousOn.integrableOn_compact (Everyfield.box_compact (a₀ - 3 * d) (a₀ + 3 * d) r₂)) (.of_forall fun _ => sq_nonneg _) cut.eventuallyLE).trans hY
  have j : C / (d ^ 2 * K) * ∫ q in box α β r₂, ‖Φ q‖ ^ 2 ≤ C * d ^ 3 * X := by
    refine mul_le_mul ?_ hX (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left edge C0
  refine s.trans ((add_le_add (mul_le_mul_of_nonneg_left i C0) j).trans (le_of_eq (by ring)))

/-- A question answers at most its size times the state. -/
theorem asked_less {Z : W →L[ℂ] W'} {Ψ : (Fin (n + 1) → ℝ) → W} (cΨ : Continuous Ψ) {B : Set (Fin (n + 1) → ℝ)} (cB : IsCompact B) {X : ℝ} (h : ∫ q in B, ‖Ψ q‖ ^ 2 ≤ X) : ∫ q in B, ‖Z (Ψ q)‖ ^ 2 ≤ ‖Z‖ ^ 2 * X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [← integral_const_mul]
  refine integral_mono (((Z.continuous.comp cΨ).norm.pow 2).continuousOn.integrableOn_compact cB) ((continuous_const.mul (cΨ.norm.pow 2)).continuousOn.integrableOn_compact cB) fun q => ?_
  show ‖Z (Ψ q)‖ ^ 2 ≤ ‖Z‖ ^ 2 * ‖Ψ q‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Z.le_opNorm _) 2

/-- Finitely many starts in the slab within `d` of `a₀` carry a fixed part of what the slab within `d / 2` holds. -/
theorem slab_enough [CompleteSpace W] (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) {R : ℝ} (R0 : 0 < R) :
    ∃ c K₀, 0 < c ∧ 1 ≤ K₀ ∧ ∀ (a₀ d r X : ℝ), 0 < d → d ≤ 1 → ∀ K, K₀ ≤ K → (n + 1) / (d / 2) ^ 2 ≤ K → ∀ Ψ : (Fin (n + 1) → ℝ) → W, Continuous Ψ → X ≤ ∫ q in box (a₀ - d / 2) (a₀ + d / 2) r, ‖Ψ q‖ ^ 2 → ∀ s₀ b₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧ c * X ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ b₀ x) := by
  obtain ⟨c, K₁, c0, K11, enough⟩ := enough (W := W) M₀ R0
  refine ⟨c, K₁, c0, K11, fun a₀ d r X d0 d1 K k₁ k₂ Ψ cΨ low s₀ b₀ => ?_⟩
  obtain ⟨G, hG, sum⟩ := enough K k₁ Ψ cΨ s₀ b₀ (box (a₀ - d / 2) (a₀ + d / 2) r) (box (a₀ - d) (a₀ + d) (r + 1)) (Everyfield.box_compact _ _ _) (Everyfield.box_compact _ _ _).isBounded (Fieldway.spots_inside (by positivity : 0 < d / 2) (by linarith) (by linarith) (by linarith) (by linarith [K11.trans k₁]) k₂)
  exact ⟨G, hG, (mul_le_mul_of_nonneg_left low c0.le).trans sum⟩

/-- **The starts near the size `a₀`.** Let `e` be the amount of the state at the size `a₀` (`amount`), and let the windows of all starts in the large box have sizes between `α` and `β` (`inside`). For `K` large enough for `d`:
1. the slab of sizes within `d` of `a₀`, with fields of at most `r`, holds at least `c d e` and at most `C d e` of the state;
2. finitely many starts with sizes within `d` of `a₀` have together at least the weight `c d e`;
3. any starts in the large box have together at most the weight `C e`, and those with sizes within `d` of `a₀` at most `C d e`;
4. a question `Z` that sees nothing at the size `a₀` sees in the answers at starts within `d` of `a₀` at most `C ‖Z‖² d³ e`.
The numbers `c` and `C` do not depend on `d`, on `K`, on the state or on `Z`. -/
theorem near_starts [CompleteSpace W] (W' : Type*) [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W'] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {α α₂ β₂ β v C a₀ R₀ R₁ r r₂ R : ℝ} (P Θ : ℝ) (flat : Fieldflow.Tame α β v C V E) (a₂ : α ≤ α₂) (b₂ : β₂ ≤ β) (h₀ : a₀ ∈ Ioo α₂ β₂) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hr₂ : r ≤ r₂) (hR : R₀ + 2 * (β - α) + 3 + √n * (r₂ + 3) ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (pos : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (R0' : 0 < R) (inside : (Metric.cthickening R (box α₂ β₂ (r + 1)) : Set (Fin (n + 1) → ℝ)) ⊆ box α β r₂) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ d, 0 < d → 3 * d ≤ 1 → α₂ ≤ a₀ - 3 * d → a₀ + 3 * d ≤ β₂ → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → ∀ s₀ b₀ : Fin (n + 1) → ℝ,
      (c * (d * amount K a₀ R₀ Ψ Ψ₁) ≤ ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ∧ ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ≤ C' * (d * amount K a₀ R₀ Ψ Ψ₁)) ∧
      (∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧ c * (d * amount K a₀ R₀ Ψ Ψ₁) ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ b₀ x)) ∧
      (∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ b₀ x) ≤ C' * amount K a₀ R₀ Ψ Ψ₁) ∧
      ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ b₀ x) ≤ C' * (d * amount K a₀ R₀ Ψ Ψ₁) ∧
        ∀ Z : W →L[ℂ] W', (∀ f, Z (Ψ (join a₀ f)) = 0 ∧ Z (Ψ₁ 0 (join a₀ f)) = 0) → ∑ x ∈ F, ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R b₀ x.2) [])‖ ^ 2 ≤ C' * ‖Z‖ ^ 2 * (d ^ 3 * amount K a₀ R₀ Ψ Ψ₁) := by
  have h₀' : a₀ ∈ Ioo α β := ⟨a₂.trans_lt h₀.1, h₀.2.trans_le b₂⟩
  obtain ⟨L, U, A, L0, U0, A0, slab⟩ := slab W' P Θ flat h₀' R0 hr hr₂ hR
  obtain ⟨C₁, C₁0, all⟩ := all_starts (W := W) pos R0' 0
  obtain ⟨C₂, C₂0, near⟩ := near_box (W := W) pos R0'
  obtain ⟨C₃, C₃0, near'⟩ := near_box (W := W') pos R0'
  obtain ⟨c, K₁, c0, K11, enough⟩ := slab_enough (W := W) M₀ R0'
  have x1 := mul_nonneg C₁0 U0
  have x2 := mul_nonneg C₂0 U0
  have x3 := mul_nonneg C₃0 A0
  have x4 := mul_nonneg C₃0 U0
  obtain ⟨X, X0, X1, X2, X3, X4⟩ : ∃ X, 0 < X ∧ U ≤ X ∧ C₁ * U ≤ X ∧ 4 * (C₂ * U) ≤ X ∧ 27 * (C₃ * A) + C₃ * U ≤ X := ⟨U + C₁ * U + 4 * (C₂ * U) + (27 * (C₃ * A) + C₃ * U) + 1, by positivity, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨min (c / (2 * L)) (1 / L), X, by positivity, X0, fun d d0 d1 hα hβ => ?_⟩
  obtain ⟨K₂, K21, s₁⟩ := slab (d / 2) (by positivity) (by linarith) (by linarith) (by linarith)
  obtain ⟨K₃, K31, s₂⟩ := slab d d0 (by linarith) (by linarith) (by linarith)
  obtain ⟨K₄, K41, s₃⟩ := slab (3 * d) (by positivity) d1 (by linarith) (by linarith)
  refine ⟨max K₁ (max K₂ (max K₃ (max K₄ (max ((n + 1) / (d / 2) ^ 2) (1 / d ^ 5))))), K11.trans (le_max_left _ _), fun K hK Ψ Ψ₁ Ψ₂ so st s₀ b₀ => ?_⟩
  simp only [max_le_iff] at hK
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hK
  have low := (s₁ K k₂ Ψ Ψ₁ Ψ₂ so st).1
  obtain ⟨low', whole, mid, -⟩ := s₂ K k₃ Ψ Ψ₁ Ψ₂ so st
  obtain ⟨-, -, mid', few⟩ := s₃ K k₄ Ψ Ψ₁ Ψ₂ so st
  have K1 := K11.trans k₁
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have cn : Continuous fun q => ‖Ψ q‖ ^ 2 := cΨ.norm.pow 2
  have e0 := amount_nonneg K a₀ R₀ Ψ Ψ₁
  clear s₁ s₂ s₃ slab
  generalize amount K a₀ R₀ Ψ Ψ₁ = e at low low' whole mid mid' few e0 ⊢
  have cB : IsCompact (box α β r₂ : Set (Fin (n + 1) → ℝ)) := Everyfield.box_compact α β r₂
  have de := mul_nonneg d0.le e0
  have win : ∀ a ∈ (box α₂ β₂ (r + 1) : Set (Fin (n + 1) → ℝ)), {q | far (q - a) ≤ R ^ 2} ⊆ box α β r₂ := fun a ha => (Wholeweight.ball_near R0' ha).trans inside
  have sub : (box (a₀ - d) (a₀ + d) (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ box α₂ β₂ (r + 1) := box_less (by linarith) (by linarith) le_rfl
  refine ⟨⟨?_, ?_⟩, ?_, fun F hF => ?_, fun F hF => ⟨?_, fun Z zero => ?_⟩⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) de).trans ?_
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀' L0).mpr low'
  · have less : (box (a₀ - d) (a₀ + d) r : Set (Fin (n + 1) → ℝ)) ⊆ box (a₀ - d) (a₀ + d) r₂ := box_less le_rfl le_rfl hr₂
    have b := setIntegral_mono_set ((show Continuous fun q => ‖Ψ q‖ ^ 2 from cn).continuousOn.integrableOn_compact (μ := volume) (Everyfield.box_compact (a₀ - d) (a₀ + d) r₂)) (.of_forall fun _ => sq_nonneg _) less.eventuallyLE
    exact b.trans (mid.trans (mul_le_mul_of_nonneg_right X1 de))
  · obtain ⟨G, hG, sum⟩ := enough a₀ d r (d / 2 * e / L) d0 (by linarith) K k₁ k₅ Ψ cΨ ((div_le_iff₀' L0).mpr low) s₀ b₀
    exact ⟨G, hG, ((mul_le_mul_of_nonneg_right (min_le_left _ _) de).trans (le_of_eq (by field_simp))).trans sum⟩
  · have s := all K K1 Ψ cΨ s₀ b₀ F _ cB.measurableSet (cn.continuousOn.integrableOn_compact cB) (fun x hx => win _ (hF x hx)) [] le_rfl
    refine s.trans ((mul_le_mul_of_nonneg_left whole C₁0).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right X2 e0
  · have s := near K K1 Ψ cΨ a₀ d d0 k₆ s₀ b₀ α β (r + 1) r₂ _ _ whole mid' F fun x hx => ⟨hF x hx, win _ (sub (hF x hx))⟩
    refine s.trans ?_
    have d3 : d ^ 3 ≤ d := by
      have : d ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d3 (mul_nonneg U0 e0)) C₂0
    have t' := mul_le_mul_of_nonneg_right X3 de
    linarith
  · have s := near' K K1 (fun q => Z (Ψ q)) (Z.continuous.comp cΨ) a₀ d d0 k₆ s₀ b₀ α β (r + 1) r₂ _ _ (asked_less cΨ cB whole) (few Z zero) F fun x hx => ⟨hF x hx, win _ (sub (hF x hx))⟩
    simp only [← begun_ask R0' K M₀ cΨ Z] at s
    refine s.trans ?_
    have t := mul_le_mul_of_nonneg_right X4 (by positivity : 0 ≤ ‖Z‖ ^ 2 * (d ^ 3 * e))
    linarith

/-- **What is not in the content at one size is hardly in the answers at the starts near this size.** `F` are any finitely many starts with sizes within `d` of `a₀` and fields of at most `r + 1`. What `Z` sees in the answers at these starts is at most `C ‖Z‖² d²` of the weight of finitely many starts `G` in the same box. The number `C` does not depend on `d`, on `K`, on the state or on `Z`. -/
theorem hardly_starts [CompleteSpace W] (W' : Type*) [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W'] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {α α₂ β₂ β v C a₀ R₀ R₁ r r₂ R : ℝ} (P Θ : ℝ) (flat : Fieldflow.Tame α β v C V E) (a₂ : α ≤ α₂) (b₂ : β₂ ≤ β) (h₀ : a₀ ∈ Ioo α₂ β₂) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hr₂ : r ≤ r₂) (hR : R₀ + 2 * (β - α) + 3 + √n * (r₂ + 3) ≤ R₁)
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (pos : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) (R0' : 0 < R) (inside : (Metric.cthickening R (box α₂ β₂ (r + 1)) : Set (Fin (n + 1) → ℝ)) ⊆ box α β r₂) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ d, 0 < d → 3 * d ≤ 1 → α₂ ≤ a₀ - 3 * d → a₀ + 3 * d ≤ β₂ → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ → ∀ s₀ b₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box (a₀ - d) (a₀ + d) (r + 1)) → ∀ Z : W →L[ℂ] W', (∀ f, Z (Ψ (join a₀ f)) = 0 ∧ Z (Ψ₁ 0 (join a₀ f)) = 0) →
          ∑ x ∈ F, ‖Z (begun K R M₀ Ψ (spot K s₀ x.1) (push K R b₀ x.2) [])‖ ^ 2 ≤ C' * ‖Z‖ ^ 2 * d ^ 2 * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ b₀ x) := by
  obtain ⟨c, C', c0, C0, h⟩ := near_starts W' P Θ flat a₂ b₂ h₀ R0 hr hr₂ hR pos R0' inside
  refine ⟨C' / c, by positivity, fun d d0 d1 hα hβ => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h d d0 d1 hα hβ
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ Ψ₂ so st s₀ b₀ => ?_⟩
  obtain ⟨-, ⟨G, hG, sum⟩, -, few⟩ := h K hK Ψ Ψ₁ Ψ₂ so st s₀ b₀
  refine ⟨G, hG, fun F hF Z zero => ((few F hF).2 Z zero).trans ?_⟩
  have := mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ C' / c * ‖Z‖ ^ 2 * d ^ 2)
  refine le_trans (le_of_eq ?_) this
  field_simp
end

#print axioms begun_ask
#print axioms close_cont
#print axioms close_bounds
#print axioms close_far
#print axioms near_sum
#print axioms enough
#print axioms box_less
#print axioms near_box
#print axioms asked_less
#print axioms slab_enough
#print axioms near_starts
#print axioms hardly_starts
end Nearstarts
