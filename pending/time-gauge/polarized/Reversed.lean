import Behind

/- **The opposite order.** The metric at one instant between two equal dampings is a symmetric operator. So the mean value of a product of the metric in empty space is the complex conjugate of the one for the opposite order. This holds for damped products first, and then also at sharp instants, because both sides are smooth functions of the damping. -/
namespace Reversed
open Swaps Mirror Weave Entries Relations Conjugate Shift Symmetric Glide Evolve Faithful Metric Pulse Handing Trains Presses Wakes Plans Behind
open Filter Topology Metric Set
open scoped ComplexConjugate InnerProductSpace

variable {r : ℝ}

theorem damped (hr : 1 / 2 < r) (v : Waves) : slide (ahead r (by linarith)) v ∈ Deep (1 / 2) := ⟨ahead r (by linarith), by show 1 / 2 < (r : ℂ).re; rwa [Complex.ofReal_re], v, rfl⟩

/-- The point of the wave that is made. -/
def mid (hr : 1 / 2 < r) (t : ℝ) : Right := ⟨r - t * Complex.I, by simpa using hr⟩

/-- **The metric between two dampings of the amount `r`.** -/
noncomputable def between (hr : 1 / 2 < r) (t : ℝ) (a b : Bool) (u : Waves) : Waves := ∑ c, create a c (mid hr t) (slide (ahead r (by linarith)) (feel b c t ⟨_, damped hr u⟩))

theorem between_inner (hr : 1 / 2 < r) (t : ℝ) (a b : Bool) (v u : Waves) : ⟪v, between hr t a b u⟫_ℂ = metric t a b ⟨_, damped hr v⟩ ⟨_, damped hr u⟩ := by
  have h : 1 / 2 < (ahead r (by linarith)).1.re := by show 1 / 2 < (r : ℂ).re; rwa [Complex.ofReal_re]
  rw [between, inner_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have b1 : (ahead r (by linarith)).bar = ahead r (by linarith) := ahead_bar _
  have b3 : (mid hr t).bar = spot t (ahead r (by linarith)) h := Subtype.ext (by
    show conj ((r : ℂ) - t * Complex.I) = t * Complex.I + r
    rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring)
  rw [feel_eq a c t _ h rfl, slide_inner, b1, ← inner_conj_symm, adjoint, inner_conj_symm, b3]

/-- It is symmetric. -/
theorem between_symm (hr : 1 / 2 < r) (t : ℝ) (a b : Bool) (v u : Waves) : ⟪between hr t a b v, u⟫_ℂ = ⟪v, between hr t a b u⟫_ℂ := by
  rw [← inner_conj_symm, between_inner, between_inner, metric_conj, metric_symm]

variable {n : ℕ}

/-- Products of these. The first in the list acts first. -/
noncomputable def rounds (hr : 1 / 2 < r) (t : Fin n → ℝ) (B : Row n) : List (Fin n) → Waves → Waves
  | [], u => u
  | j :: l, u => rounds hr t B l (between hr (t j) (B j).1 (B j).2 u)

theorem rounds_last (hr : 1 / 2 < r) (t : Fin n → ℝ) (B : Row n) (l : List (Fin n)) (j : Fin n) (u : Waves) : rounds hr t B (l ++ [j]) u = between hr (t j) (B j).1 (B j).2 (rounds hr t B l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih => exact ih _

/-- **The adjoint of a product is the product in the opposite order.** -/
theorem rounds_symm (hr : 1 / 2 < r) (t : Fin n → ℝ) (B : Row n) (l : List (Fin n)) (v u : Waves) : ⟪rounds hr t B l v, u⟫_ℂ = ⟪v, rounds hr t B l.reverse u⟫_ℂ := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih => rw [rounds, ih, List.reverse_cons, rounds_last, between_symm]

theorem two (hr : 1 / 2 < r) : 1 < 2 * r := by linarith

/-- The damped products of `Presses` are the same, up to one damping at the start and one at the end. -/
theorem press_between (hr : 1 / 2 < r) (t : ℝ) (a b : Bool) (u : Waves) : (press (two hr) t a b ⟨_, damped hr u⟩).1 = slide (ahead r (by linarith)) (between hr t a b u) := by
  refine ext_inner_left ℂ fun v => ?_
  have b1 : (ahead r (by linarith)).bar = ahead r (by linarith) := ahead_bar _
  rw [press_inner]
  have s := slide_inner (ahead r (by linarith)) v (between hr t a b u)
  rw [b1] at s
  rw [← s, between_inner]
  refine congrArg (fun x => metric t a b x _) (Subtype.ext ?_)
  show slide _ v = slide _ (slide _ v)
  rw [slide_add]
  refine congrArg (fun k => slide k v) (Subtype.ext ?_)
  show ((2 * r : ℝ) : ℂ) = r + r
  push_cast
  ring

theorem runs_rounds (hr : 1 / 2 < r) (t : Fin n → ℝ) (B : Row n) (l : List (Fin n)) (u : Waves) : (runs (fun _ => 2 * r) (fun _ => two hr) t l B ⟨_, damped hr u⟩).1 = slide (ahead r (by linarith)) (rounds hr t B l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons j l ih =>
    show (runs _ _ t l B (press (two hr) (t j) (B j).1 (B j).2 ⟨_, damped hr u⟩)).1 = _
    rw [show press (two hr) (t j) (B j).1 (B j).2 ⟨_, damped hr u⟩ = ⟨_, damped hr (between hr (t j) (B j).1 (B j).2 u)⟩ from Subtype.ext (press_between hr _ _ _ u), ih]
    rfl

/-- **Mean values of damped products** in the opposite order are complex conjugates. -/
theorem view_reversed (hr : 1 / 2 < r) (t : Fin n → ℝ) (l : List (Fin n)) : flip (view (fun _ => 2 * r) (fun _ => two hr) t l ⟨empty, empty_deep _⟩) = view (fun _ => 2 * r) (fun _ => two hr) t l.reverse ⟨empty, empty_deep _⟩ := by
  have e : slide (ahead r (by linarith)) empty = empty := move_vac _
  have one : ∀ l' : List (Fin n), ∀ B, view (fun _ => 2 * r) (fun _ => two hr) t l' ⟨empty, empty_deep _⟩ B = ⟪empty, rounds hr t B l' empty⟫_ℂ := fun l' B => by
    have b1 : (ahead r (by linarith)).bar = ahead r (by linarith) := ahead_bar _
    have m : (⟨empty, empty_deep _⟩ : Deep (1 / 2)) = ⟨_, damped hr empty⟩ := Subtype.ext e.symm
    show ⟪empty, (runs _ _ t l' B _).1⟫_ℂ = _
    rw [m, runs_rounds hr]
    have s := slide_inner (ahead r (by linarith)) empty (rounds hr t B l' empty)
    rw [b1] at s
    rw [← s, e]
  funext B
  show conj (view _ _ t l _ B) = _
  rw [one, one, inner_conj_symm, rounds_symm hr]

/-- The place of an instant in the list. -/
def place : List (Fin n) → Fin n → ℕ
  | [], _ => 0
  | j :: l, i => if i = j then 0 else place l i + 1

theorem place_le (l : List (Fin n)) (i : Fin n) : place l i ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih => rw [place, List.length_cons]; split_ifs <;> omega

theorem place_append {l : List (Fin n)} {i : Fin n} (h : i ∈ l) (l' : List (Fin n)) : place (l ++ l') i = place l i := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    rw [List.cons_append, place, place]
    split_ifs with e
    · rfl
    · rw [ih ((List.mem_cons.mp h).resolve_left e)]

theorem place_after {l : List (Fin n)} {i : Fin n} (h : i ∉ l) (l' : List (Fin n)) : place (l ++ l') i = l.length + place l' i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨h1, h2⟩ : i ≠ j ∧ i ∉ l := not_or.mp fun e => h (List.mem_cons.mpr e)
    rw [List.cons_append, place, if_neg h1, ih h2, List.length_cons]
    omega

/-- In the opposite order the places are counted from the other end. -/
theorem place_reverse {l : List (Fin n)} (nd : l.Nodup) {i : Fin n} (h : i ∈ l) : place l.reverse i + place l i + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
    rw [List.reverse_cons, List.length_cons, place]
    split_ifs with e
    · rw [place_after (by rw [List.mem_reverse, e]; exact h1), place, if_pos e, List.length_reverse]
    · have m := (List.mem_cons.mp h).resolve_left e
      rw [place_append (List.mem_reverse.mpr m)]
      have := ih h2 m
      omega

theorem clock_place (r : ℝ) (t : Fin n → ℝ) {l : List (Fin n)} {i : Fin n} (h : i ∈ l) : clock (fun _ => r) t l i = place l i * r + times t i := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    rw [clock, place]
    split_ifs with e
    · rw [e]; simp [times]
    · rw [ih ((List.mem_cons.mp h).resolve_left e)]
      push_cast
      ring

theorem mean_flip (θ : Fin n → ℂ) (l : List (Fin n)) : flip (mean θ l) = mean (fun i => conj (θ i)) l := by
  induction l with
  | nil => exact funext fun _ => map_one _
  | cons j l ih =>
    funext B
    have := congrFun (chain_flip (fun i => θ i - θ j) l (B j).1 (B j).2 (mean θ l)) B
    refine this.trans ?_
    rw [ih, mean]
    simp only [map_sub]

theorem mean_smooth {θ : ℂ → Fin n → ℂ} {y : ℂ} (h : ∀ i, DifferentiableAt ℂ (fun y => θ y i) y) (ne : ∀ i j, (θ y i - θ y j) ^ 2 - 1 ≠ 0) (l : List (Fin n)) (B : Row n) : DifferentiableAt ℂ (fun y => mean (θ y) l B) y := by
  induction l generalizing B with
  | nil => exact differentiableAt_const _
  | cons j l ih => exact chain_smooth (f := fun y i => θ y i - θ y j) (fun i => (h i).sub (h j)) (fun i => ne i j) ih l _ _ B

/-- **Dampings for which there is no pole**: thin ones, thick ones, and a bridge between them. -/
def bridge (n : ℕ) (T : ℝ) : Set ℂ := ({ρ | |ρ.re| < 1 / (n + 1)} ∪ {ρ | T < ρ.im}) ∪ {ρ | 1 < ρ.re}

theorem bridge_open (n : ℕ) (T : ℝ) : IsOpen (bridge n T) := ((isOpen_lt (by fun_prop) continuous_const).union (isOpen_lt continuous_const Complex.continuous_im)).union (isOpen_lt continuous_const Complex.continuous_re)

theorem bridge_whole (n : ℕ) (T : ℝ) : IsPreconnected (bridge n T) := by
  have p : (0 : ℝ) < 1 / (n + 1) := by positivity
  have c1 : Convex ℝ {ρ : ℂ | |ρ.re| < 1 / (n + 1)} := by
    have : {ρ : ℂ | |ρ.re| < 1 / ((n : ℝ) + 1)} = {ρ : ℂ | -(1 / ((n : ℝ) + 1)) < ρ.re} ∩ {ρ : ℂ | ρ.re < 1 / ((n : ℝ) + 1)} := Set.ext fun ρ => abs_lt (a := ρ.re)
    rw [this]
    exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  refine IsPreconnected.union (⟨2, T + 1⟩ : ℂ) (Or.inr (by show T < T + 1; linarith)) (by show (1 : ℝ) < 2; norm_num) (IsPreconnected.union (⟨0, T + 1⟩ : ℂ) ?_ (by show T < T + 1; linarith) c1.isPreconnected (convex_halfSpace_im_gt _).isPreconnected) (convex_halfSpace_re_gt _).isPreconnected
  show |(0 : ℝ)| < _
  rwa [abs_zero]

/-- On the bridge there is no pole. -/
theorem bridge_free {n : ℕ} {T : ℝ} {ρ : ℂ} (h : ρ ∈ bridge n T) {k m : ℕ} (hk : k ≤ n) (hm : m ≤ n) {τ : ℝ} (hτ : |τ| ≤ T) : (((k : ℂ) - m) * ρ + τ * Complex.I) ^ 2 - 1 ≠ 0 := by
  intro e
  have f : (((k : ℂ) - m) * ρ + τ * Complex.I - 1) * (((k : ℂ) - m) * ρ + τ * Complex.I + 1) = 0 := by linear_combination e
  obtain ⟨σ, hσ, s⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ((k : ℂ) - m) * ρ + τ * Complex.I = σ := by
    rcases mul_eq_zero.mp f with h | h
    · exact ⟨1, abs_one, by rw [Complex.ofReal_one]; linear_combination h⟩
    · exact ⟨-1, by simp, by push_cast; linear_combination h⟩
  let K : ℝ := (k : ℝ) - m
  have re : K * ρ.re = σ := by
    have := congrArg Complex.re s
    simpa [K] using this
  have im : K * ρ.im = -τ := by
    have := congrArg Complex.im s
    simp at this
    simp only [K]
    linarith
  have a : |K| * |ρ.re| = 1 := by rw [← abs_mul, re, hσ]
  have b : |K| * |ρ.im| = |τ| := by rw [← abs_mul, im, abs_neg]
  have big : 1 ≤ |K| := by
    have ne : (k : ℤ) - m ≠ 0 := fun z => by
      have : K = 0 := by simp only [K]; exact_mod_cast z
      rw [this, abs_zero, zero_mul] at a
      exact zero_ne_one a
    have := Int.one_le_abs ne
    simp only [K]
    exact_mod_cast this
  have small : |K| ≤ n := by
    simp only [K]
    rw [abs_le]
    have h1 : (k : ℝ) ≤ n := by exact_mod_cast hk
    have h2 : (m : ℝ) ≤ n := by exact_mod_cast hm
    have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    constructor <;> linarith
  rcases h with (h | h) | h
  · have h : |ρ.re| < 1 / (n + 1) := h
    have q : (0 : ℝ) < n + 1 := by positivity
    rw [lt_div_iff₀ q] at h
    nlinarith [abs_nonneg ρ.re]
  · have h : T < ρ.im := h
    have := le_abs_self ρ.im
    nlinarith [abs_nonneg τ, abs_nonneg ρ.im]
  · have h : 1 < ρ.re := h
    have := le_abs_self ρ.re
    nlinarith

/-- **Mean values of products of the metric at sharp instants**: the opposite order gives the complex conjugate. -/
theorem mean_reversed (t : Fin n → ℝ) (l : List (Fin n)) (nd : l.Nodup) : flip (mean (times t) l) = mean (times t) l.reverse := by
  let T : ℝ := 2 * ∑ i, |t i|
  have one : ∀ i, |t i| ≤ ∑ i, |t i| := fun i => Finset.single_le_sum (f := fun i => |t i|) (fun k _ => abs_nonneg (t k)) (Finset.mem_univ i)
  have hT : ∀ i j, |t i - t j| ≤ T := fun i j => by
    have : |t i - t j| ≤ |t i| + |t j| := abs_sub (t i) (t j)
    simp only [T]
    linarith [one i, one j]
  have pl : ∀ i, place l i ≤ n := fun i => (place_le l i).trans (by simpa using nd.length_le_card)
  funext B
  let F : ℂ → ℂ := fun ρ => mean (fun i => place l i * ρ + times (fun i => -t i) i) l B
  let G : ℂ → ℂ := fun ρ => mean (fun i => -(place l i * ρ + times (fun i => -t i) i)) l.reverse B
  have ne : ∀ ρ ∈ bridge n T, ∀ i j, ((place l i * ρ + times (fun i => -t i) i) - (place l j * ρ + times (fun i => -t i) j)) ^ 2 - 1 ≠ 0 := fun ρ hρ i j => by
    have := bridge_free hρ (pl i) (pl j) (τ := t j - t i) (hT j i)
    have e : (place l i * ρ + times (fun i => -t i) i) - (place l j * ρ + times (fun i => -t i) j) = ((place l i : ℂ) - place l j) * ρ + ((t j - t i : ℝ) : ℂ) * Complex.I := by
      simp only [times]
      push_cast
      ring
    rwa [e]
  have sF : DifferentiableOn ℂ F (bridge n T) := fun ρ hρ => (mean_smooth (θ := fun ρ i => place l i * ρ + times (fun i => -t i) i) (fun i => by fun_prop) (ne ρ hρ) l B).differentiableWithinAt
  have sG : DifferentiableOn ℂ G (bridge n T) := fun ρ hρ => (mean_smooth (θ := fun ρ i => -(place l i * ρ + times (fun i => -t i) i)) (fun i => by fun_prop) (fun i j => by
    have := ne ρ hρ j i
    rwa [show -(place l i * ρ + times (fun i => -t i) i) - -(place l j * ρ + times (fun i => -t i) j) = (place l j * ρ + times (fun i => -t i) j) - (place l i * ρ + times (fun i => -t i) i) by ring]) l.reverse B).differentiableWithinAt
  -- for thick dampings
  have thick : ∀ r : ℝ, 1 < r → F r = G r := fun r hr => by
    have hr' : 1 / 2 < r / 2 := by linarith
    have v := congrFun (view_reversed hr' t l) B
    have c : ∀ l' : List (Fin n), l'.Nodup → view (fun _ => 2 * (r / 2)) (fun _ => two hr') t l' ⟨empty, empty_deep _⟩ = mean (fun i => place l' i * r + times t i) l' := fun l' nd' => by
      rw [genuine _ t l' nd']
      refine mean_same l' fun i hi j hj => ?_
      rw [clock_place _ t hi, clock_place _ t hj, show 2 * (r / 2) = r by ring]
    rw [c l nd, c l.reverse (List.nodup_reverse.mpr nd), mean_flip] at v
    refine Eq.trans ?_ (v.trans ?_)
    · refine congrFun (mean_same l fun i _ j _ => ?_) B
      simp [times]
    · refine congrFun (mean_same l.reverse fun i hi j hj => ?_) B
      have h1 := place_reverse nd (List.mem_reverse.mp hi)
      have h2 := place_reverse nd (List.mem_reverse.mp hj)
      have h3 : (place l.reverse i : ℂ) - place l.reverse j = place l j - place l i := by
        have : (place l.reverse i : ℂ) + place l i = place l.reverse j + place l j := by exact_mod_cast (by omega : place l.reverse i + place l i = place l.reverse j + place l j)
        linear_combination this
      simp only [times]
      push_cast
      linear_combination (r : ℂ) * h3
  have eq : EqOn F G (bridge n T) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (sF.analyticOnNhd (bridge_open n T)) (sG.analyticOnNhd (bridge_open n T)) (bridge_whole n T) (z₀ := 2) (Or.inr (by show (1 : ℝ) < (2 : ℂ).re; norm_num)) ?_
    have lim : Tendsto (fun k : ℕ => ((2 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 2) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto (2 + 0)).comp ((tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0)).const_add 2)
        rw [add_zero] at this
        exact this
      · intro e
        have q : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have := congrArg Complex.re e
        rw [Complex.ofReal_re] at this
        norm_num at this
        linarith
    exact lim.frequently (Frequently.of_forall fun k => thick _ (by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                                                                    linarith))
  have z := eq (show (0 : ℂ) ∈ bridge n T from Or.inl (Or.inl (by show |(0 : ℝ)| < _; rw [abs_zero]; positivity)))
  rw [mean_flip]
  refine Eq.trans ?_ (z.trans ?_)
  · refine congrFun (mean_same l fun i _ j _ => ?_) B
    simp [times]
  · refine congrFun (mean_same l.reverse fun i _ j _ => ?_) B
    simp [times]

variable {p q : ℝ}

/-- **The adjoint of a recipe for the metric is a recipe for the metric.** -/
theorem true_adj {A : Plan p q} (h : True A) : True (adj A) := fun n t => by
  show flip (A.V n t) = mean (times t) (A.order n).reverse
  rw [h, mean_reversed t _ (A.nodup n)]

/-- **Half a unit is the exact limit.** Let `A` be a finite recipe for the metric that leaves out some stretch of time. It is moved in time as a whole and seen through a haze of width `ε`. Behind a haze wider than half a unit, both `A` and its adjoint give states. Behind a thinner one, or none, they can do so only if `A` gives empty space times a number. -/
theorem exact {ε : ℝ} (A : Plan p q) (true : True A) (N : ℕ) (few : ∀ n, N ≤ n → ∀ t, A.G n t = 0) (pq : p < q) :
    (1 / 2 < ε → ∃ Ψ Φ : Space, (∀ w : Word Place, ⟪Ψ, into (state (word w))⟫_ℂ = value A (shiftBy ε (Carry.plain w))) ∧ ∀ w : Word Place, ⟪Φ, into (state (word w))⟫_ℂ = value (adj A) (shiftBy ε (Carry.plain w))) ∧
    (0 ≤ ε → ε < 1 / 2 → ∀ Ψ Φ : Space, (∀ w : Word Place, ⟪Ψ, into (state (word w))⟫_ℂ = value A (shiftBy ε (Carry.plain w))) → (∀ w : Word Place, ⟪Φ, into (state (word w))⟫_ℂ = value (adj A) (shiftBy ε (Carry.plain w))) → Ψ = conj (value A []) • into empty) := by
  refine ⟨fun e => ?_, (half A true N few pq).2⟩
  obtain ⟨Ψ, h⟩ := behind_finite e A true N few
  obtain ⟨Φ, h'⟩ := behind_finite e (adj A) (true_adj true) N fun n hn t => funext fun B => by
    show conj (A.G n t B) = 0
    rw [few n hn]
    exact map_zero _
  exact ⟨Ψ, Φ, h, h'⟩

#print axioms damped
#print axioms between_inner
#print axioms between_symm
#print axioms rounds_last
#print axioms rounds_symm
#print axioms two
#print axioms press_between
#print axioms runs_rounds
#print axioms view_reversed
#print axioms place_le
#print axioms place_append
#print axioms place_after
#print axioms place_reverse
#print axioms clock_place
#print axioms mean_flip
#print axioms mean_smooth
#print axioms bridge_open
#print axioms bridge_whole
#print axioms bridge_free
#print axioms mean_reversed
#print axioms true_adj
#print axioms exact
end Reversed
