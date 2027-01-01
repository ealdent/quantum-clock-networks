import Holding

/- Sums over all waves that have come in, on the growing or the shrinking part of a solution. The
   weights in the sum are those of the size t, and this is what makes the past count less
   and less. -/
namespace Sums
open Filter Topology Complex Bracket Comoving Pairs Throng Onward Holding ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Bounds for both parts on a range D of sizes: N for their length, R/s for the energy of all waves on
    them, and r R/s² for its rate of change. -/
def Bounds [CompleteSpace F] (W : Sky F) (a : Bool → ℝ → F) (N R : ℝ) (D : Set ℝ) : Prop :=
  ∀ σ, ∀ s ∈ D, ‖a σ s‖ ≤ N ∧ ‖W.K s (a σ s)‖ ≤ R / s ∧ ‖W.K' s (a σ s)‖ ≤ W.r * R / s ^ 2

/-- The energy of the matter in units of the pace. -/
noncomputable def heat (W : Sky F) : ℝ := ‖W.H‖ / W.k ^ 2
/-- What one part adds to the other is at most (fromR R + fromN N)/s². Here w is one over the size at the start. -/
noncomputable def fromR (W : Sky F) (w : ℝ) : ℝ := 2 * W.r + 16 / 3 * heat W * w ^ 2
noncomputable def fromN (W : Sky F) (w : ℝ) : ℝ := 4 / 3 * (heat W * w) + 8 / 3 * (W.r / 2 + 2 * heat W * w ^ 2) * (heat W * w)
/-- What a sum over the waves collects. Y bounds how fast its waves turn. -/
noncomputable def collects (W : Sky F) (N R w Y : ℝ) : ℝ :=
  W.k * Y * (R + (heat W + (2 * W.e₁ + W.e₂)) * w * N) + (W.ν + w ^ 2) * (fromR W w * R + fromN W w * N) + (W.ν / w + w) * N
/-- The next bound for the energy of all waves. -/
noncomputable def nextR (W : Sky F) (N R w : ℝ) : ℝ :=
  2 * W.e₁ * collects W N R w (W.ε₁ + W.ε₂) + W.e₂ * collects W N R w (2 * W.ε₁) + Real.sqrt (W.ε₁ * W.e₁) * N

variable [CompleteSpace F] {W : Sky F} {x y : ℝ → F} {s₁ : ℝ} {B B' : ℝ → F →L[ℂ] F}

omit [CompleteSpace F] in
theorem heat0 (W : Sky F) : 0 ≤ heat W := by unfold heat; positivity

theorem Q_on (h : W.Holds) {s N R : ℝ} (hs : W.s₀ ≤ s) {g : F} (h1 : ‖g‖ ≤ N) (h2 : ‖W.K s g‖ ≤ R / s) (h3 : ‖W.K' s g‖ ≤ W.r * R / s ^ 2) :
    ‖W.Q s g‖ ≤ (R + heat W * (1 / s) * N) / s ∧ ‖W.Q' s g‖ ≤ (W.r * R + 2 * heat W * (1 / s) * N) / s ^ 2 := by
  have p := h.pos hs; have kp := h.k0
  have hg : ‖W.H g‖ ≤ ‖W.H‖ * N := (W.H.le_opNorm g).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  unfold Sky.Q Sky.Q' heat
  simp only [add_apply, smul_apply]
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ R / s + 1 / (W.k * s) ^ 2 * (‖W.H‖ * N) := add_le_add h2 (mul_le_mul_of_nonneg_left hg (by positivity))
      _ = _ := by field_simp
  · refine (norm_add_le _ _).trans ?_
    have e : ‖((-2 / (W.k ^ 2 * s ^ 3) : ℝ) : ℂ)‖ = 2 / (W.k ^ 2 * s ^ 3) := by
      rw [norm_real, neg_div, norm_neg, Real.norm_of_nonneg (by positivity)]
    rw [norm_smul, e]
    calc _ ≤ W.r * R / s ^ 2 + 2 / (W.k ^ 2 * s ^ 3) * (‖W.H‖ * N) := add_le_add h3 (mul_le_mul_of_nonneg_left hg (by positivity))
      _ = _ := by field_simp

theorem Q'_le (h : W.Holds) {s : ℝ} (hs : W.s₀ ≤ s) : ‖W.Q' s‖ ≤ (W.r / 2 + 2 * heat W * (1 / s) ^ 2) / s := by
  have p := h.pos hs; have kp := h.k0; have rp := h.r0
  have e : ‖((-2 / (W.k ^ 2 * s ^ 3) : ℝ) : ℂ)‖ = 2 / (W.k ^ 2 * s ^ 3) := by
    rw [norm_real, neg_div, norm_neg, Real.norm_of_nonneg (by positivity)]
  have b : 2 * W.ε₁ + W.ε₂ ≤ 1 / 2 := by
    have := h.small
    have : 0 ≤ 1 / (W.k * W.s₀) ^ 2 * ‖W.H‖ := by positivity
    linarith
  unfold Sky.Q' heat
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, e]
  calc _ ≤ W.r * (1 / 2) / s + 2 / (W.k ^ 2 * s ^ 3) * ‖W.H‖ := by
        refine add_le_add ((h.K_le hs).2.trans ?_) le_rfl
        gcongr
    _ = _ := by field_simp

/-- **What one part adds to the other.** -/
theorem added (h : W.Holds) (r : Root W B B') {s N R : ℝ} (hs₁ : W.s₀ ≤ s₁) (hs : s₁ ≤ s) (N0 : 0 ≤ N) (b : Bounds W (part B x y) N R {s}) :
    ‖B' s (x s)‖ ≤ (fromR W (1 / s₁) * R + fromN W (1 / s₁) * N) / s ^ 2 := by
  have hs0 := hs₁.trans hs
  have p := h.pos hs0; have p1 := h.pos hs₁; have rp := h.r0; have η0 := heat0 W
  obtain ⟨_, sq, near, hB, _⟩ := r s hs0
  have half : ∀ T : F →L[ℂ] F, ∀ c : ℝ, (∀ σ, ‖T (part B x y σ s)‖ ≤ c) → ‖T (B s (x s))‖ ≤ c := fun T c hT => by
    rw [both B x y s, map_smul, map_add, norm_smul]
    have h1 := norm_add_le (T (part B x y true s)) (T (part B x y false s))
    have h2 := hT true
    have h3 := hT false
    norm_num; linarith
  have q := fun σ => Q_on h hs0 (b σ s rfl).1 (b σ s rfl).2.1 (b σ s rfl).2.2
  have b1 := half (W.Q s) _ fun σ => (q σ).1
  have b2 := half (W.Q' s) _ fun σ => (q σ).2
  have b3 := Q'_le h hs0
  have w1 : 1 / s ≤ 1 / s₁ := one_div_le_one_div_of_le p1 hs
  have w0 : 0 ≤ 1 / s := by positivity
  set w := 1 / s₁
  have w0' : 0 ≤ w := w0.trans w1
  calc _ ≤ 2 / 3 * ‖W.Q' s (B s (x s))‖ + 8 / 3 * ‖W.Q' s‖ * ‖W.Q s (B s (x s))‖ := Rooted.adds near sq hB (x s)
    _ ≤ 2 / 3 * ((W.r * R + 2 * heat W * w * N) / s ^ 2) + 8 / 3 * ((W.r / 2 + 2 * heat W * w ^ 2) / s) * ((R + heat W * w * N) / s) := by
      have c1 : (W.r * R + 2 * heat W * (1 / s) * N) / s ^ 2 ≤ (W.r * R + 2 * heat W * w * N) / s ^ 2 := by gcongr
      have c2 : (W.r / 2 + 2 * heat W * (1 / s) ^ 2) / s ≤ (W.r / 2 + 2 * heat W * w ^ 2) / s := by gcongr
      have c3 : (R + heat W * (1 / s) * N) / s ≤ (R + heat W * w * N) / s := by gcongr
      gcongr
      · exact b2.trans c1
      · exact b3.trans c2
      · exact b1.trans c3
    _ = _ := by unfold fromR fromN; field_simp; ring

/-- **The rate at which a sum over the waves is disturbed.** X j is d j or the number of wave j. -/
theorem pushed (h : W.Holds) {σ : Bool} {X : ℕ → F →L[ℂ] F} {y : ℕ → ℝ} {Y s : ℝ} (hs : W.s₀ ≤ s) (cH : ∀ j, Commute W.H (X j))
    (cX : ∀ i j, i ≠ j → Commute (X i) (W.w σ j s)) (hX : ∀ j, ‖br (X j) (W.w σ j s)‖ ≤ y j)
    {α : ℕ → ℂ} {c : ℝ} (hα : ∀ j, ‖α j‖ ≤ c) {m : ℕ} (hY : ∑ j ∈ Finset.range m, y j ≤ Y) (hm : W.count s ≤ m) :
    ‖br (∑ j ∈ Finset.range m, α j • X j) (W.Q s)‖ ≤ c * Y ∧
      ‖br (W.Q s) (br (∑ j ∈ Finset.range m, α j • X j) (W.Q s))‖ ≤ 2 * ((2 * W.e₁ + W.e₂) / s ^ 2) * (c * Y) := by
  have c0 : 0 ≤ c := (norm_nonneg _).trans (hα 0)
  have y0 : ∀ j, 0 ≤ y j := fun j => (norm_nonneg _).trans (hX j)
  have hK := h.K_is σ hs hm
  have cA : Commute W.H (∑ j ∈ Finset.range m, α j • X j) := Commute.sum_right _ _ _ fun j _ => (cH j).smul_right _
  have cK : Commute W.H (W.K s) := by rw [hK]; exact Commute.sum_right _ _ _ fun j _ => (h.H_w σ j hs).1
  have drop : ∀ T : F →L[ℂ] F, Commute W.H T → br T (W.Q s) = br T (W.K s) ∧ br (W.Q s) T = br (W.K s) T := fun T cT => by
    unfold br Sky.Q
    constructor
    · rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, cT.eq]; abel
    · rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, cT.eq]; abel
  have cb : Commute W.H (br (∑ j ∈ Finset.range m, α j • X j) (W.K s)) := (cA.mul_right cK).sub_right (cK.mul_right cA)
  rw [(drop _ cA).1, (drop _ cb).2, hK]
  have q : ∀ j, ‖W.w σ j s‖ ≤ (2 * W.e₁ + W.e₂) / s ^ 2 := fun j => by
    refine (h.w_le σ j hs).1.trans ?_
    calc _ ≤ 2 * (W.e₁ / s ^ 2) + W.e₂ / s ^ 2 := by linarith [h.each₁ j s hs, h.each₂ j s hs]
      _ = _ := by ring
  have q0 : 0 ≤ (2 * W.e₁ + W.e₂) / s ^ 2 := (norm_nonneg _).trans (q 0)
  obtain ⟨h1, h2⟩ := all_le (d := fun j => W.d σ j s) (δ := fun j => W.δ σ j s) (z := fun j => W.z σ j s) (h.two σ s hs) cX hX q α m
  have S : ∑ j ∈ Finset.range m, ‖α j‖ * y j ≤ c * Y := by
    calc _ ≤ ∑ j ∈ Finset.range m, c * y j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hα j) (y0 j)
      _ = c * ∑ j ∈ Finset.range m, y j := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hY c0
  refine ⟨h1.trans S, h2.trans ?_⟩
  calc _ = 2 * ((2 * W.e₁ + W.e₂) / s ^ 2) * ∑ j ∈ Finset.range m, ‖α j‖ * y j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left S (by positivity)

/-- A sum over the waves on a vector for which those that have not come in are quiet. -/
theorem few (h : W.Holds) {X : ℕ → F →L[ℂ] F} (nX : ∀ j, ‖X j‖ ≤ 1) {s : ℝ} {g : F} {α : ℕ → ℂ} {c : ℝ} (hα : ∀ j, ‖α j‖ ≤ c) (hs : W.s₀ ≤ s)
    (q : ∀ j : ℕ, W.ν * s ^ 2 ≤ j → X j g = 0) (m : ℕ) : ‖(∑ j ∈ Finset.range m, α j • X j) g‖ ≤ c * ((W.ν * s ^ 2 + 1) * ‖g‖) := by
  have c0 : 0 ≤ c := (norm_nonneg _).trans (hα 0)
  have p := h.pos hs; have νp := h.ν0
  have e : (∑ j ∈ Finset.range m, α j • X j) g = ∑ j ∈ (Finset.range m).filter (· < W.count s), α j • X j g := by
    rw [Finset.sum_filter]; simp only [sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with l
    · rfl
    · rw [q j ((Nat.le_ceil _).trans (by exact_mod_cast not_lt.mp l)), smul_zero]
  rw [e]
  refine (norm_sum_le_of_le _ (n := fun _ => c * ‖g‖) fun j _ => ?_).trans ?_
  · rw [norm_smul]
    exact mul_le_mul (hα j) (((X j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (nX j))) (norm_nonneg _) c0
  · rw [Finset.sum_const, nsmul_eq_mul]
    have card : ((Finset.range m).filter (· < W.count s)).card ≤ W.count s := by
      calc _ ≤ (Finset.range (W.count s)).card := Finset.card_le_card fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        _ = _ := Finset.card_range _
    have ceil : (W.count s : ℝ) ≤ W.ν * s ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have : (((Finset.range m).filter (· < W.count s)).card : ℝ) ≤ W.ν * s ^ 2 + 1 := (by exact_mod_cast card : _ ≤ (W.count s : ℝ)).trans ceil
    calc _ ≤ (W.ν * s ^ 2 + 1) * (c * ‖g‖) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring

/-- **One sum over the waves**, for either part of the solution. -/
theorem one_sum (h : W.Holds) (r : Root W B B') (S : Solves W x y s₁) (still : Still W x y s₁ (W.ν * s₁ ^ 2)) {σ : Bool} {X : ℕ → ℝ → F →L[ℂ] F} {u : ℕ → ℝ → ℝ} {Y : ℝ}
    (aX : ∀ j, Along (X j) W.Q (W.pace σ) W.s₀) (cH : ∀ j s, W.s₀ ≤ s → Commute W.H (X j s)) (cX : ∀ s, W.s₀ ≤ s → ∀ i j, i ≠ j → Commute (X i s) (W.w σ j s))
    (hX : ∀ s, W.s₀ ≤ s → ∀ j, ‖br (X j s) (W.w σ j s)‖ ≤ u j s) (hY : ∀ m s, W.s₀ ≤ s → ∑ j ∈ Finset.range m, u j s ≤ Y)
    (nX : ∀ j s, W.s₀ ≤ s → ‖X j s‖ ≤ 1) (qX : ∀ j s g, W.d σ j s g = 0 → X j s g = 0)
    {t N R : ℝ} (st : s₁ ≤ t) (R0 : 0 ≤ R) (b : Bounds W (part B x y) N R (Set.Icc s₁ t)) {α : ℕ → ℂ} {c : ℝ} (hα : ∀ j, ‖α j‖ ≤ c) {m : ℕ} (hm : W.count t ≤ m) :
    ‖(∑ j ∈ Finset.range m, α j • X j t) (part B x y σ t)‖ ≤ c * t * collects W N R (1 / s₁) Y := by
  have p1 := h.pos S.start; have kp := h.k0; have νp := h.ν0; have rp := h.r0; have η0 := heat0 W
  have q0 : 0 ≤ 2 * W.e₁ + W.e₂ := by linarith [h.e0₁, h.e0₂]
  have tp : 0 < t := p1.trans_le st
  have c0 : 0 ≤ c := (norm_nonneg _).trans (hα 0)
  have Y0 : 0 ≤ Y := by simpa using hY 0 W.s₀ le_rfl
  have N0 : 0 ≤ N := (norm_nonneg _).trans (b true s₁ ⟨le_rfl, st⟩).1
  set a := part B x y σ with ha
  set A : ℝ → F →L[ℂ] F := fun s => ∑ j ∈ Finset.range m, α j • X j s with hA
  have mv := moves r S σ
  have aA : Along A W.Q (W.pace σ) s₁ := (Carries.sum (fun j => Carries.smul (α j) (aX j)) m).later S.start
  set w := 1 / s₁ with hw
  have w0 : 0 < w := by positivity
  set Φ := fromR W w * R + fromN W w * N with hΦ
  have Φ0 : 0 ≤ Φ := by
    have : 0 ≤ fromR W w := by unfold fromR; positivity
    have : 0 ≤ fromN W w := by unfold fromN; positivity
    positivity
  set ρ := c * (W.k * Y * (R + (heat W + (2 * W.e₁ + W.e₂)) * w * N) + (W.ν + w ^ 2) * Φ) with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  have rate : ∀ s ∈ Set.Ico s₁ t, ‖rest A B W.Q (W.pace σ) a s + A s (B' s (x s))‖ ≤ ρ := fun s hs => by
    have hs0 := S.start.trans hs.1
    have sp := h.pos hs0
    have ws : 1 / s ≤ w := one_div_le_one_div_of_le p1 hs.1
    have cm : W.count s ≤ m := (h.count_mono hs0 hs.2.le).trans hm
    have bs := b σ s ⟨hs.1, hs.2.le⟩
    obtain ⟨h1, h2⟩ := pushed h (X := fun j => X j s) hs0 (fun j => cH j s hs0) (cX s hs0) (hX s hs0) hα (hY m s hs0) cm
    have h3 := (Q_on h hs0 bs.1 bs.2.1 bs.2.2).1
    have pa : |W.pace σ s| = W.k * s := by rw [Sky.pace, abs_mul, sign_abs, one_mul, abs_of_pos (by positivity)]
    have r1 : ‖rest A B W.Q (W.pace σ) a s‖ ≤ c * (W.k * Y * (R + (heat W + (2 * W.e₁ + W.e₂)) * w * N)) := by
      calc _ ≤ |W.pace σ s| * (‖br (A s) (W.Q s)‖ * ‖W.Q s (a s)‖ + 1 / 2 * ‖br (W.Q s) (br (A s) (W.Q s))‖ * ‖a s‖) := rest_le mv hs.1
        _ ≤ W.k * s * (c * Y * ((R + heat W * (1 / s) * N) / s) + 1 / 2 * (2 * ((2 * W.e₁ + W.e₂) / s ^ 2) * (c * Y)) * N) := by
          rw [pa]
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)) ?_) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) bs.1 (norm_nonneg _) (by positivity)
        _ = c * (W.k * Y * (R + (heat W + (2 * W.e₁ + W.e₂)) * (1 / s) * N)) := by field_simp; ring
        _ ≤ _ := by gcongr
    have r2 : ‖A s (B' s (x s))‖ ≤ c * ((W.ν + w ^ 2) * Φ) := by
      have ad := added h r S.start hs.1 N0 (fun τ s' hs' => by rw [Set.mem_singleton_iff.mp hs']; exact b τ s ⟨hs.1, hs.2.le⟩)
      have f := few h (X := fun j => X j s) (fun j => nX j s hs0) (g := B' s (x s)) hα hs0 (fun j l => qX j s _ (untouched h r hs0 l
        (stays h S hs.1 l (still σ j (le_trans (by gcongr; exact hs.1) l))).1)) m
      calc _ ≤ c * ((W.ν * s ^ 2 + 1) * ‖B' s (x s)‖) := f
        _ ≤ c * ((W.ν * s ^ 2 + 1) * (Φ / s ^ 2)) := by gcongr
        _ = c * ((W.ν + (1 / s) ^ 2) * Φ) := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add r1 r2
      _ = ρ := by rw [hρ]; ring
  have G := grows (g := fun s => A s (a s)) (r := fun s => rest A B W.Q (W.pace σ) a s + A s (B' s (x s))) (B := B) (ω := W.pace σ) (R := fun s => ρ * s) (ρ := fun _ => ρ) st
    (((aA.cont).mono Set.Icc_subset_Ici_self).clm_apply (mv.cont.mono Set.Icc_subset_Ici_self)) (fun s hs => (carried mv aA hs.1).mono (Set.Ici_subset_Ici.mpr hs.1))
    (fun s hs => mv.symm s hs.1) rate (continuousOn_const.mul continuousOn_id) (fun s _ => by simpa using ((hasDerivAt_id s).const_mul ρ).hasDerivWithinAt)
  have start : ‖A s₁ (a s₁)‖ ≤ c * ((W.ν * s₁ ^ 2 + 1) * N) := by
    have f := few h (X := fun j => X j s₁) (fun j => nX j s₁ S.start) (g := a s₁) hα S.start (fun j l => qX j s₁ _ (part_still h r S.start l (still σ j l))) m
    refine f.trans ?_
    have := (b σ s₁ ⟨le_rfl, st⟩).1
    gcongr
  have e1 : W.ν * s₁ ^ 2 + 1 ≤ t * (W.ν / w + w) := by
    have h1 : W.ν / w + w = (W.ν * s₁ ^ 2 + 1) / s₁ := by rw [hw]; field_simp
    rw [h1, mul_div_assoc', le_div_iff₀ p1, mul_comm]
    exact mul_le_mul_of_nonneg_right st (by positivity)
  calc _ ≤ ‖A s₁ (a s₁)‖ + (ρ * t - ρ * s₁) := G
    _ ≤ c * ((W.ν * s₁ ^ 2 + 1) * N) + ρ * t := by have : 0 ≤ ρ * s₁ := by positivity
                                                   linarith
    _ ≤ c * (t * (W.ν / w + w) * N) + ρ * t := by gcongr
    _ = _ := by rw [hρ, collects]; ring

/-- **All waves on one part of the solution.** The energies may be those of the waves or their rates of
    change, which are smaller by l. -/
theorem all_waves (h : W.Holds) (r : Root W B B') (S : Solves W x y s₁) (still : Still W x y s₁ (W.ν * s₁ ^ 2)) {σ : Bool} {t N R : ℝ} (st : s₁ ≤ t) (R0 : 0 ≤ R)
    (b : Bounds W (part B x y) N R (Set.Icc s₁ t)) {l : ℝ} (l0 : 0 ≤ l) {δ : ℕ → ℂ} {z : ℕ → ℝ} (h1 : ∀ j, ‖δ j‖ ≤ l * W.u j t) (h2 : ∀ j, |z j| ≤ l * W.v j t) {m : ℕ} (hm : W.count t ≤ m) :
    ‖(∑ j ∈ Finset.range m, wave (W.d σ j t) (δ j) (z j)) (part B x y σ t)‖ ≤ l * (nextR W N R (1 / s₁) / t) := by
  have ht := S.start.trans st
  have tp := h.pos ht
  have N0 : 0 ≤ N := (norm_nonneg _).trans (b true s₁ ⟨le_rfl, st⟩).1
  have tw := fun s (hs : W.s₀ ≤ s) => h.two σ s hs
  have sa : ∀ s, W.s₀ ≤ s → star (W.Q s) = W.Q s := fun s _ => h.Q_star s
  have nd : ∀ j s, W.s₀ ≤ s → ‖W.d σ j s‖ ≤ 1 := fun j s hs => d_le ((tw s hs).one j)
  have D := one_sum h r S still (σ := σ) (X := W.d σ) (u := fun j s => W.u j s + W.v j s) (Y := W.ε₁ + W.ε₂) (h.along σ) (fun j s hs => h.matter σ j s hs)
    (fun s hs i j ne => d_wave (d := fun j => W.d σ j s) (δ := fun j => W.δ σ j s) (z := fun j => W.z σ j s) (tw s hs) ne)
    (fun s hs j => br_d_le ((tw s hs).zero j) ((tw s hs).one j) (h.size₁ σ j s hs) (h.size₂ σ j s hs))
    (fun m s hs => by rw [Finset.sum_add_distrib]; exact add_le_add (h.all₁ m s hs) (h.all₂ m s hs)) nd (fun j s g q => q) st R0 b (α := δ) (c := l * (W.e₁ / t ^ 2))
    (fun j => (h1 j).trans (mul_le_mul_of_nonneg_left (h.each₁ j t ht) l0)) hm
  have Z := one_sum h r S still (σ := σ) (X := fun j s => star (W.d σ j s) * W.d σ j s) (u := fun j s => 2 * W.u j s) (Y := 2 * W.ε₁)
    (fun j => Carries.mul (Carries.star (h.along σ j) sa) (h.along σ j)) (fun j s hs => (h.apart σ j hs).2.mul_right (h.apart σ j hs).1)
    (fun s hs i j ne => num_wave (d := fun j => W.d σ j s) (δ := fun j => W.δ σ j s) (z := fun j => W.z σ j s) (tw s hs) ne)
    (fun s hs j => br_n_le ((tw s hs).zero j) ((tw s hs).one j) (h.size₁ σ j s hs))
    (fun m s hs => by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h.all₁ m s hs) (by norm_num)) (fun j s hs => n_le ((tw s hs).one j))
    (fun j s g q => by change star (W.d σ j s) (W.d σ j s g) = 0; rw [q, map_zero]) st R0 b (α := fun j => (z j : ℂ)) (c := l * (W.e₂ / t ^ 2))
    (fun j => by rw [norm_real]; exact (h2 j).trans (mul_le_mul_of_nonneg_left (h.each₂ j t ht) l0)) hm
  have sq : Real.sqrt (∑ j ∈ Finset.range m, ‖δ j‖ ^ 2) ≤ l * (Real.sqrt (W.ε₁ * W.e₁) / t) := by
    have e : l * (Real.sqrt (W.ε₁ * W.e₁) / t) = Real.sqrt (l ^ 2 * (W.ε₁ * W.e₁) / t ^ 2) := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (sq_nonneg l) (W.ε₁ * W.e₁), Real.sqrt_sq l0, Real.sqrt_sq tp.le]; ring
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    calc _ ≤ ∑ j ∈ Finset.range m, l ^ 2 * (W.e₁ / t ^ 2) * W.u j t := Finset.sum_le_sum fun j _ => by
          have u0 := h.u0 j ht
          have := h.each₁ j t ht
          calc _ ≤ (l * W.u j t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1 j) 2
            _ = l ^ 2 * W.u j t * W.u j t := by ring
            _ ≤ l ^ 2 * (W.e₁ / t ^ 2) * W.u j t := by gcongr
      _ = l ^ 2 * (W.e₁ / t ^ 2) * ∑ j ∈ Finset.range m, W.u j t := by rw [Finset.mul_sum]
      _ ≤ l ^ 2 * (W.e₁ / t ^ 2) * W.ε₁ := by have := h.e0₁; have := h.all₁ m t ht; gcongr
      _ = _ := by ring
  have na := (b σ t ⟨st, le_rfl⟩).1
  calc _ ≤ 2 * ‖(∑ j ∈ Finset.range m, δ j • W.d σ j t) (part B x y σ t)‖ + ‖(∑ j ∈ Finset.range m, (z j : ℂ) • (star (W.d σ j t) * W.d σ j t)) (part B x y σ t)‖ +
        Real.sqrt (∑ j ∈ Finset.range m, ‖δ j‖ ^ 2) * ‖part B x y σ t‖ := on_state (d := fun j => W.d σ j t) (tw t ht) m _
    _ ≤ 2 * (l * (W.e₁ / t ^ 2) * t * collects W N R (1 / s₁) (W.ε₁ + W.ε₂)) + l * (W.e₂ / t ^ 2) * t * collects W N R (1 / s₁) (2 * W.ε₁) + l * (Real.sqrt (W.ε₁ * W.e₁) / t) * N := by
      refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left D (by norm_num)) Z) (mul_le_mul sq na (norm_nonneg _) (by positivity))
    _ = _ := by unfold nextR; field_simp

/-- **From one pair of bounds to the next.** -/
theorem better (h : W.Holds) (r : Root W B B') (S : Solves W x y s₁) (still : Still W x y s₁ (W.ν * s₁ ^ 2)) {t N R n : ℝ} (R0 : 0 ≤ R) (hn : ∀ σ, ‖part B x y σ s₁‖ ≤ n)
    (b : Bounds W (part B x y) N R (Set.Icc s₁ t)) :
    Bounds W (part B x y) (n + 1 / s₁ * (fromR W (1 / s₁) * R + fromN W (1 / s₁) * N)) (nextR W N R (1 / s₁)) (Set.Icc s₁ t) := fun σ s hs => by
  have st := hs.1
  have ht := S.start.trans st
  have sp := h.pos ht; have p1 := h.pos S.start; have rp := h.r0; have η0 := heat0 W
  have N0 : 0 ≤ N := (norm_nonneg _).trans (b true s hs).1
  have bs : Bounds W (part B x y) N R (Set.Icc s₁ s) := fun τ s' hs' => b τ s' ⟨hs'.1, hs'.2.trans hs.2⟩
  refine ⟨?_, ?_, ?_⟩
  · set Φ := fromR W (1 / s₁) * R + fromN W (1 / s₁) * N with hΦ
    have Φ0 : 0 ≤ Φ := by
      have : 0 ≤ fromR W (1 / s₁) := by unfold fromR; positivity
      have : 0 ≤ fromN W (1 / s₁) := by unfold fromN; positivity
      positivity
    have mv := moves r S σ
    have G := grows (g := part B x y σ) (r := fun s => B' s (x s)) (B := B) (ω := W.pace σ) (R := fun s => -(Φ * s⁻¹)) (ρ := fun s => Φ / s ^ 2) st
      (mv.cont.mono Set.Icc_subset_Ici_self) (fun s' hs' => (mv.rate s' hs'.1).mono (Set.Ici_subset_Ici.mpr hs'.1)) (fun s' hs' => mv.symm s' hs'.1)
      (fun s' hs' => added h r S.start hs'.1 N0 fun τ s'' hs'' => by rw [Set.mem_singleton_iff.mp hs'']; exact bs τ s' ⟨hs'.1, hs'.2.le⟩)
      ((continuousOn_const.mul (continuousOn_inv₀.mono fun s' hs' => (p1.trans_le hs'.1).ne')).neg)
      (fun s' hs' => by
        have := ((hasDerivAt_inv (p1.trans_le hs'.1).ne').const_mul Φ).neg
        exact (this.congr_deriv (by ring)).hasDerivWithinAt)
    have : 0 ≤ Φ * s⁻¹ := by positivity
    have := hn σ
    simp only [one_div] at G ⊢
    linarith
  · have := all_waves h r S still (σ := σ) st R0 bs zero_le_one (δ := fun j => W.δ σ j s) (z := fun j => W.z σ j s) (fun j => by rw [one_mul]; exact h.size₁ σ j s ht)
      (fun j => by rw [one_mul]; exact h.size₂ σ j s ht) le_rfl
    rw [one_mul] at this
    rw [h.K_is σ ht le_rfl]; exact this
  · have := all_waves h r S still (σ := σ) st R0 bs (l := W.r / s) (by positivity) (δ := fun j => W.δ' σ j s) (z := fun j => W.z' σ j s) (fun j => h.size₁' σ j s ht)
      (fun j => h.size₂' σ j s ht) le_rfl
    rw [h.K'_is σ ht le_rfl]
    refine this.trans (le_of_eq ?_)
    field_simp

#print axioms added
#print axioms one_sum
#print axioms all_waves
#print axioms better
end Sums
