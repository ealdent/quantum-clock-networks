import Strip
import Trains

/- **Recipes for observables.** A plan averages products of the entries of the metric at any number of instants, with any weights, and adds up. There may be infinitely many terms. In some stretch of time there is no instant. What a plan sees of a wave is a smooth function of the point of the wave, except on two lines, and these have a gap where the stretch is. -/
namespace Plans
open Trains Strip
open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate

variable {n : ℕ}

/-- The point `s` stays away from both poles. -/
def Clear (r : ℝ) (s : ℂ) : Prop := r ≤ ‖s - 1‖ ∧ r ≤ ‖s + 1‖

variable {r : ℝ} {s : ℂ}

theorem Clear.ne (r0 : 0 < r) (h : Clear r s) : s ^ 2 - 1 ≠ 0 := by
  rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]
  exact mul_ne_zero (norm_pos_iff.mp (r0.trans_le h.1)) (norm_pos_iff.mp (r0.trans_le h.2))

theorem Clear.first (r0 : 0 < r) (h : Clear r s) : ‖s * (s - 1) / (s ^ 2 - 1)‖ ≤ 1 + r⁻¹ := by
  have n1 : s - 1 ≠ 0 := norm_pos_iff.mp (r0.trans_le h.1)
  have n2 : s + 1 ≠ 0 := norm_pos_iff.mp (r0.trans_le h.2)
  have e : s * (s - 1) / (s ^ 2 - 1) = 1 - (s + 1)⁻¹ := by
    rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]
    field_simp
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_inv]
  linarith [inv_anti₀ r0 h.2]

theorem Clear.second (r0 : 0 < r) (h : Clear r s) : ‖s / (s ^ 2 - 1)‖ ≤ r⁻¹ := by
  have n1 : s - 1 ≠ 0 := norm_pos_iff.mp (r0.trans_le h.1)
  have n2 : s + 1 ≠ 0 := norm_pos_iff.mp (r0.trans_le h.2)
  have e : s / (s ^ 2 - 1) = ((s - 1)⁻¹ + (s + 1)⁻¹) / 2 := by
    rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]
    field_simp
    ring
  rw [e, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_inv, norm_inv]
  linarith [inv_anti₀ r0 h.1, inv_anti₀ r0 h.2]

theorem swap_small (j : Fin n) (c d : Bool) {V : Sheet n} {M : ℝ} (h : ∀ B, ‖V B‖ ≤ M) (B : Row n) : ‖swap j c d V B‖ ≤ 2 * M := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (h B)
  rw [swap_apply, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · exact h _
    · rwa [norm_zero]
  · split_ifs
    · exact h _
    · rwa [norm_zero]

theorem site_small (r0 : 0 < r) (h : Clear r s) (j : Fin n) (c d : Bool) {V : Sheet n} {M : ℝ} (hV : ∀ B, ‖V B‖ ≤ M) (B : Row n) : ‖site s j c d V B‖ ≤ (1 + 3 * r⁻¹) * M := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hV B)
  have i0 : 0 < r⁻¹ := inv_pos.mpr r0
  have one : ‖(if c = d then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  rw [site_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  calc _ ≤ (1 + r⁻¹) * 1 * M + r⁻¹ * (2 * M) := add_le_add (mul_le_mul (mul_le_mul (h.first r0) one (norm_nonneg _) (by positivity)) (hV B) (norm_nonneg _) (by positivity))
        (mul_le_mul (h.second r0) (swap_small j c d hV B) (norm_nonneg _) i0.le)
    _ = _ := by ring

/-- The number by which one wave and one instant can make things larger. -/
noncomputable def swell (r : ℝ) : ℝ := 2 * (1 + 3 * r⁻¹)

theorem swell_one (r0 : 0 < r) : 1 ≤ swell r := by
  have : 0 < r⁻¹ := inv_pos.mpr r0
  rw [swell]
  linarith

theorem chain_small (r0 : 0 < r) {s : Fin n → ℂ} (h : ∀ j, Clear r (s j)) {V : Sheet n} {M : ℝ} (hV : ∀ B, ‖V B‖ ≤ M) (l : List (Fin n)) : ∀ c d B, ‖chain s l c d V B‖ ≤ swell r ^ l.length * M := by
  induction l with
  | nil =>
    intro c d B
    rw [chain, Matrix.one_apply, List.length_nil, pow_zero, one_mul]
    split_ifs
    · exact hV B
    · rw [LinearMap.zero_apply, Pi.zero_apply, norm_zero]
      exact (norm_nonneg _).trans (hV B)
  | cons j l ih =>
    intro c d B
    rw [chain_cons, Fintype.sum_bool, LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply, Module.End.mul_apply]
    refine (norm_add_le _ _).trans ?_
    have := site_small r0 (h j) j c true (ih true d) B
    have := site_small r0 (h j) j c false (ih false d) B
    rw [List.length_cons, pow_succ, swell]
    rw [swell] at *
    linarith

variable {l : List (Fin n)} {t : Fin n → ℝ}

theorem look_small (r0 : 0 < r) {V : Sheet n} {M : ℝ} (hV : ∀ B, ‖V B‖ ≤ M) (hl : l.length ≤ n) {w : Script} (h : ∀ p ∈ w, ∀ j, Clear r (p.1.1 + t j * Complex.I)) (B : Row n) : ‖look l (times t) V w B‖ ≤ (swell r ^ w.length) ^ n * M := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hV B)
  have big := swell_one r0
  induction w generalizing B with
  | nil => simpa [look] using hV B
  | cons p w ih =>
    obtain ⟨⟨z, c⟩, d⟩ := p
    refine (chain_small r0 (h _ List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)) l c d B).trans ?_
    rw [List.length_cons, pow_succ', mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ big hl) (by positivity)

section smooth
variable {y : ℂ}

theorem site_smooth {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f y) (ne : f y ^ 2 - 1 ≠ 0) {V : ℂ → Sheet n} (hV : ∀ B, DifferentiableAt ℂ (fun y => V y B) y) (j : Fin n) (c d : Bool) (B : Row n) :
    DifferentiableAt ℂ (fun y => site (f y) j c d (V y) B) y := by
  have s2 : DifferentiableAt ℂ (fun y => f y ^ 2 - 1) y := (hf.pow 2).sub_const 1
  have w : DifferentiableAt ℂ (fun y => swap j c d (V y) B) y := by
    simp only [swap_apply]
    refine DifferentiableAt.add ?_ ?_
    · split_ifs
      · exact hV _
      · exact differentiableAt_const _
    · split_ifs
      · exact hV _
      · exact differentiableAt_const _
  simp only [site_apply]
  exact ((((hf.mul (hf.sub_const 1)).div s2 ne).mul_const _).mul (hV B)).add ((hf.div s2 ne).mul w)

theorem chain_smooth {f : ℂ → Fin n → ℂ} (hf : ∀ j, DifferentiableAt ℂ (fun y => f y j) y) (ne : ∀ j, f y j ^ 2 - 1 ≠ 0) {V : ℂ → Sheet n} (hV : ∀ B, DifferentiableAt ℂ (fun y => V y B) y) (l : List (Fin n)) :
    ∀ c d B, DifferentiableAt ℂ (fun y => chain (f y) l c d (V y) B) y := by
  induction l with
  | nil =>
    intro c d B
    simp only [chain, Matrix.one_apply]
    split_ifs
    · exact hV B
    · exact differentiableAt_const _
  | cons j l ih =>
    intro c d B
    simp only [chain_cons, Fintype.sum_bool, LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply]
    exact (site_smooth (V := fun y => chain (f y) l true d (V y)) (hf j) (ne j) (ih true d) j c true B).add (site_smooth (V := fun y => chain (f y) l false d (V y)) (hf j) (ne j) (ih false d) j c false B)

/-- The script with all points moved by `y`. -/
def shiftBy (y : ℂ) (w : Script) : Script := w.map fun p => ((p.1.1 + y, p.1.2), p.2)

/-- Letters whose points move with a complex number. -/
abbrev Path := List (((ℂ → ℂ) × Bool) × Bool)

/-- The script at the number `u`. -/
def along (g : Path) (u : ℂ) : Script := g.map fun p => ((p.1.1 u, p.1.2), p.2)

theorem look_smooth {V : Sheet n} {g : Path} (hg : ∀ p ∈ g, DifferentiableAt ℂ p.1.1 y) (h : ∀ p ∈ g, ∀ j, (p.1.1 y + times t j) ^ 2 - 1 ≠ 0) (B : Row n) : DifferentiableAt ℂ (fun u => look l (times t) V (along g u) B) y := by
  induction g generalizing B with
  | nil => exact differentiableAt_const _
  | cons p g ih =>
    obtain ⟨⟨f, c⟩, d⟩ := p
    have ne : ∀ j, (f y + times t j) ^ 2 - 1 ≠ 0 := fun j => h ((f, c), d) List.mem_cons_self j
    have f0 : DifferentiableAt ℂ f y := hg ((f, c), d) List.mem_cons_self
    have rest : ∀ B, DifferentiableAt ℂ (fun u => look l (times t) V (along g u) B) y := ih (fun q hq => hg q (List.mem_cons_of_mem _ hq)) fun q hq => h q (List.mem_cons_of_mem _ hq)
    have := chain_smooth (f := fun u j => f u + times t j) (fun j => f0.add_const _) ne (V := fun u => look l (times t) V (along g u)) rest l c d B
    simpa only [along, List.map_cons, look] using this

end smooth

section measurable
variable {T : Type*} [MeasurableSpace T]

theorem site_measurable {f : T → ℂ} (hf : Measurable f) {V : T → Sheet n} (hV : ∀ B, Measurable fun t => V t B) (j : Fin n) (c d : Bool) (B : Row n) : Measurable fun t => site (f t) j c d (V t) B := by
  have s2 : Measurable fun t => f t ^ 2 - 1 := (hf.pow_const 2).sub_const 1
  have w : Measurable fun t => swap j c d (V t) B := by
    simp only [swap_apply]
    refine Measurable.add ?_ ?_
    · split_ifs
      · exact hV _
      · exact measurable_const
    · split_ifs
      · exact hV _
      · exact measurable_const
  simp only [site_apply]
  exact ((((hf.mul (hf.sub_const 1)).div s2).mul_const _).mul (hV B)).add ((hf.div s2).mul w)

theorem chain_measurable {f : T → Fin n → ℂ} (hf : ∀ j, Measurable fun t => f t j) {V : T → Sheet n} (hV : ∀ B, Measurable fun t => V t B) (l : List (Fin n)) : ∀ c d B, Measurable fun t => chain (f t) l c d (V t) B := by
  induction l with
  | nil =>
    intro c d B
    simp only [chain, Matrix.one_apply]
    split_ifs
    · exact hV B
    · exact measurable_const
  | cons j l ih =>
    intro c d B
    simp only [chain_cons, Fintype.sum_bool, LinearMap.add_apply, Pi.add_apply, Module.End.mul_apply]
    exact (site_measurable (V := fun t => chain (f t) l true d (V t)) (hf j) (ih true d) j c true B).add (site_measurable (V := fun t => chain (f t) l false d (V t)) (hf j) (ih false d) j c false B)

theorem look_measurable {V : (Fin n → ℝ) → Sheet n} (hV : ∀ B, Measurable fun t => V t B) (w : Script) (B : Row n) : Measurable fun t => look l (times t) (V t) w B := by
  induction w generalizing B with
  | nil => exact hV B
  | cons p w ih =>
    obtain ⟨⟨z, c⟩, d⟩ := p
    exact chain_measurable (f := fun (t : Fin n → ℝ) j => z + times t j) (fun j => ((Complex.measurable_ofReal.comp (measurable_pi_apply j)).mul_const _).const_add z) ih l c d B

end measurable

/-- **A plan**: for every number `n` of instants a measure for the instants and a weight `G` for every choice of the entries. `V` are the mean values of the products in empty space, and `order` is the order in which the instants meet a wave. No instant lies between `p` and `q`. The sum over `n` may be infinite if the weights get small fast enough, compared with the bounds `limit` for the mean values. -/
structure Plan (p q : ℝ) where
  μ : ∀ n, Measure (Fin n → ℝ)
  G : ∀ n, (Fin n → ℝ) → Row n → ℂ
  V : ∀ n, (Fin n → ℝ) → Row n → ℂ
  order : ∀ n, List (Fin n)
  nodup : ∀ n, (order n).Nodup
  int : ∀ n B, Integrable (fun t => G n t B) (μ n)
  seen : ∀ n B, Measurable fun t => V n t B
  limit : ℕ → ℝ
  under : ∀ n t B, ‖V n t B‖ ≤ limit n
  gap : ∀ n t, (∃ j, t j ∈ Ioo p q) → G n t = 0
  tame : ∀ k : ℝ, Summable fun n => (∑ B, ∫ t, ‖G n t B‖ ∂μ n) * (k ^ n * limit n)

variable {p q : ℝ} (A : Plan p q)

/-- The part of a plan with `n` instants, as seen by the waves of a script. -/
noncomputable def part (n : ℕ) (w : Script) : ℂ := ∫ t, ∑ B, A.G n t B * look (A.order n) (times t) (A.V n t) w B ∂A.μ n

/-- **What a plan gives between empty space and the waves of a script.** -/
noncomputable def value (w : Script) : ℂ := ∑' n, part A n w

/-- All points of the script stay away from the poles of all instants that are allowed. -/
def Safe (p q r : ℝ) (w : Script) : Prop := ∀ l ∈ w, ∀ t : ℝ, t ∉ Ioo p q → Clear r (l.1.1 + t * Complex.I)

variable {A} {w : Script}

theorem order_short (n : ℕ) : (A.order n).length ≤ n := by simpa using (A.nodup n).length_le_card

theorem inner_small (r0 : 0 < r) (h : Safe p q r w) (n : ℕ) (t : Fin n → ℝ) : ‖∑ B, A.G n t B * look (A.order n) (times t) (A.V n t) w B‖ ≤ ∑ B, ‖A.G n t B‖ * ((swell r ^ w.length) ^ n * A.limit n) := by
  by_cases g : ∃ j, t j ∈ Ioo p q
  · simp [A.gap n t g]
  · push_neg at g
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (look_small r0 (A.under n t) (order_short n) (fun p hp j => h p hp _ (g j)) B) (norm_nonneg _)

theorem small_integrable (n : ℕ) (k : ℝ) : Integrable (fun t => ∑ B, ‖A.G n t B‖ * k) (A.μ n) := integrable_finset_sum _ fun B _ => (A.int n B).norm.mul_const _

theorem inner_measurable (n : ℕ) (w : Script) : AEStronglyMeasurable (fun t => ∑ B, A.G n t B * look (A.order n) (times t) (A.V n t) w B) (A.μ n) :=
  Finset.aestronglyMeasurable_fun_sum _ fun B _ => (A.int n B).aestronglyMeasurable.mul (look_measurable (A.seen n) w B).aestronglyMeasurable

theorem part_small (r0 : 0 < r) (h : Safe p q r w) (n : ℕ) : ‖part A n w‖ ≤ (∑ B, ∫ t, ‖A.G n t B‖ ∂A.μ n) * ((swell r ^ w.length) ^ n * A.limit n) := by
  refine (norm_integral_le_of_norm_le (small_integrable n _) (Eventually.of_forall (inner_small r0 h n))).trans (le_of_eq ?_)
  rw [integral_finset_sum _ fun B _ => (A.int n B).norm.mul_const _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun B _ => integral_mul_const _ _

/-- What is seen is bounded, with a bound that depends on the distance from the poles and the number of waves only. -/
theorem value_small (r0 : 0 < r) (h : Safe p q r w) : ‖value A w‖ ≤ ∑' n, (∑ B, ∫ t, ‖A.G n t B‖ ∂A.μ n) * ((swell r ^ w.length) ^ n * A.limit n) :=
  tsum_of_norm_bounded (A.tame _).hasSum (part_small r0 h)

theorem value_count (r0 : 0 < r) (h : Safe p q r w) : value A w = ∫ n, part A n w ∂Measure.count := by
  have s : Summable fun n => ‖part A n w‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (part_small r0 h) (A.tame _)
  rw [integral_countable' (integrable_count_iff.mpr s), value]
  exact tsum_congr fun n => by simp

/-- **Around the poles there is room**, also for scripts whose points are moved by up to `δ`. -/
theorem room {η δ : ℝ} (d8 : δ ≤ η) {y : ℂ} (hy : y ∈ holes η (p + δ) (q - δ)) : ∃ r > 0, ∀ u ∈ ball y r, ∀ h : ℂ, ‖h‖ ≤ δ → ∀ t ∉ Ioo p q, Clear r (h + u + t * Complex.I) := by
  have parts : ∀ {r : ℝ} {u h : ℂ}, u ∈ ball y r → ‖h‖ ≤ δ → |u.re - y.re| < r ∧ |u.im - y.im| < r ∧ |h.re| ≤ δ ∧ |h.im| ≤ δ := fun {r u h} hu hh => by
    rw [mem_ball, dist_eq_norm] at hu
    exact ⟨by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans_lt hu, by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans_lt hu, (Complex.abs_re_le_norm _).trans hh, (Complex.abs_im_le_norm _).trans hh⟩
  have byre : ∀ {r : ℝ} {z : ℂ} {t : ℝ}, r ≤ |z.re - 1| → r ≤ |z.re + 1| → Clear r (z + t * Complex.I) := fun {r z t} h1 h2 =>
    ⟨h1.trans (by have := Complex.abs_re_le_norm (z + t * Complex.I - 1); simpa using this), h2.trans (by have := Complex.abs_re_le_norm (z + t * Complex.I + 1); simpa using this)⟩
  have byim : ∀ {r : ℝ} {z : ℂ} {t : ℝ}, r ≤ |z.im + t| → Clear r (z + t * Complex.I) := fun {r z t} h1 =>
    ⟨h1.trans (by have := Complex.abs_im_le_norm (z + t * Complex.I - 1); simpa using this), h1.trans (by have := Complex.abs_im_le_norm (z + t * Complex.I + 1); simpa using this)⟩
  rcases hy with h | h | h
  · refine ⟨(|y.re| - (1 + η)) / 2, by linarith, fun u hu h' hh t _ => ?_⟩
    obtain ⟨a, _, b, _⟩ := parts hu hh
    obtain ⟨a1, a2⟩ := abs_lt.mp a
    obtain ⟨b1, b2⟩ := abs_le.mp b
    refine byre ?_ ?_ <;> rw [Complex.add_re] <;> rcases abs_cases y.re with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at a1 a2 h ⊢
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_abs_le _ |> neg_le.mp)
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_abs_le _ |> neg_le.mp)
  · refine ⟨(1 - η - |y.re|) / 2, by linarith, fun u hu h' hh t _ => ?_⟩
    obtain ⟨a, _, b, _⟩ := parts hu hh
    obtain ⟨a1, a2⟩ := abs_lt.mp a
    obtain ⟨b1, b2⟩ := abs_le.mp b
    have c1 := le_abs_self y.re
    have c2 := neg_abs_le y.re
    refine byre ?_ ?_ <;> rw [Complex.add_re]
    · exact le_trans (by linarith) (neg_abs_le _ |> neg_le.mp)
    · exact le_trans (by linarith) (le_abs_self _)
  · obtain ⟨h1, h2⟩ := h
    refine ⟨min (-y.im - (p + δ)) (q - δ + y.im) / 2, half_pos (lt_min (by linarith) (by linarith)), fun u hu h' hh t ht => ?_⟩
    obtain ⟨_, a, _, b⟩ := parts hu hh
    obtain ⟨a1, a2⟩ := abs_lt.mp a
    obtain ⟨b1, b2⟩ := abs_le.mp b
    have m1 := min_le_left (-y.im - (p + δ)) (q - δ + y.im)
    have m2 := min_le_right (-y.im - (p + δ)) (q - δ + y.im)
    refine byim ?_
    rw [Complex.add_im]
    by_cases ta : t ≤ p
    · exact le_trans (by linarith) (neg_abs_le _ |> neg_le.mp)
    · have : q ≤ t := not_lt.mp fun tb => ht ⟨not_le.mp ta, tb⟩
      exact le_trans (by linarith) (le_abs_self _)

/-- **What a plan sees is smooth** as long as all points stay away from the poles. -/
theorem value_path {g : Path} {y : ℂ} {ρ r : ℝ} (ρ0 : 0 < ρ) (r0 : 0 < r) (hg : ∀ p ∈ g, DifferentiableOn ℂ p.1.1 (ball y ρ)) (safe : ∀ u ∈ ball y ρ, Safe p q r (along g u)) : DifferentiableAt ℂ (fun u => value A (along g u)) y := by
  have len : ∀ u, (along g u).length = g.length := fun u => List.length_map _
  have each : ∀ n, DifferentiableOn ℂ (fun u => part A n (along g u)) (ball y ρ) := fun n u hu => by
    obtain ⟨σ, σ0, hσ⟩ := Metric.isOpen_iff.mp isOpen_ball u hu
    refine (Ends.holo (F := fun u t => ∑ B, A.G n t B * look (A.order n) (times t) (A.V n t) (along g u) B) σ0 (small_integrable n (((swell r ^ g.length) ^ n * A.limit n))) (fun v _ => inner_measurable n _)
      (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t v hv => ?_)).differentiableWithinAt
    · by_cases gp : ∃ j, t j ∈ Ioo p q
      · simp only [A.gap n t gp, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
        exact differentiableOn_const _
      · push_neg at gp
        intro v hv
        have near : ball y ρ ∈ 𝓝 v := isOpen_ball.mem_nhds (hσ hv)
        exact (DifferentiableAt.fun_sum fun B _ => (look_smooth (fun l hl => (hg l hl v (hσ hv)).differentiableAt near) (fun l hl j =>
          (safe v (hσ hv) ((l.1.1 v, l.1.2), l.2) (List.mem_map.mpr ⟨l, hl, rfl⟩) (t j) (gp j)).ne r0) B).const_mul _).differentiableWithinAt
    · have := inner_small (A := A) r0 (safe v (hσ hv)) n t
      rwa [len] at this
  have e : (fun u => value A (along g u)) =ᶠ[𝓝 y] fun u => ∫ n, part A n (along g u) ∂Measure.count := by
    filter_upwards [ball_mem_nhds y ρ0] with u hu
    exact value_count r0 (safe u hu)
  refine DifferentiableAt.congr_of_eventuallyEq ?_ e
  refine Ends.holo (F := fun u n => part A n (along g u)) (bound := fun n => (∑ B, ∫ t, ‖A.G n t B‖ ∂A.μ n) * ((swell r ^ g.length) ^ n * A.limit n)) ρ0 ?_ (fun u _ => (measurable_of_countable _).aestronglyMeasurable) (Eventually.of_forall each) (Eventually.of_forall fun n u hu => ?_)
  · exact integrable_count_iff.mpr (A.tame _).norm
  · have := part_small (A := A) r0 (safe u hu) n
    rwa [len] at this

/-- The same when all points are moved together, away from the two lines and in the gap. -/
theorem value_smooth {η δ : ℝ} (d8 : δ ≤ η) (hw : ∀ l ∈ w, ‖l.1.1‖ ≤ δ) {y : ℂ} (hy : y ∈ holes η (p + δ) (q - δ)) : DifferentiableAt ℂ (fun y => value A (shiftBy y w)) y := by
  obtain ⟨r, r0, hr⟩ := room d8 hy
  let g : Path := w.map fun p => ((fun y => p.1.1 + y, p.1.2), p.2)
  have e : ∀ u, along g u = shiftBy u w := fun u => by rw [along, List.map_map]; rfl
  have := value_path (A := A) (g := g) (y := y) r0 r0 (fun l hl => ?_) fun u hu l hl t ht => ?_
  · simpa only [e] using this
  · obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
    exact (differentiableOn_id.const_add _)
  · rw [e] at hl
    obtain ⟨l', h', rfl⟩ := List.mem_map.mp hl
    exact hr u hu _ (hw _ h') t ht

variable (A)

/-- **The adjoint plan**: conjugate weights and the opposite order of the products. -/
noncomputable def adj : Plan p q where
  μ := A.μ
  G n t B := conj (A.G n t B)
  V n t := flip (A.V n t)
  order n := (A.order n).reverse
  nodup n := List.nodup_reverse.mpr (A.nodup n)
  int n B := Complex.conjCLE.toContinuousLinearMap.integrable_comp (A.int n B)
  seen n B := Complex.continuous_conj.measurable.comp (A.seen n B)
  limit := A.limit
  under n t B := by rw [Trains.flip, RCLike.norm_conj]; exact A.under n t B
  gap n t h := by funext B; rw [A.gap n t h, Pi.zero_apply, map_zero]
  tame k := by simpa only [RCLike.norm_conj] using A.tame k

/-- **The mirror for plans.** What a plan sees of a script is, up to a sign and conjugation, what the adjoint plan sees of the script on the other side of the plane. -/
theorem value_over (w : Script) : value A w = signs w * conj (value (adj A) (over w)) := by
  have each : ∀ n, part A n w = signs w * conj (part (adj A) n (over w)) := fun n => by
    rw [part, part, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [look_over (A.order n) (A.nodup n), Pi.smul_apply, smul_eq_mul, map_mul]
    show _ = signs w * (conj (conj (A.G n t B)) * _)
    rw [Complex.conj_conj]
    show A.G n t B * (signs w * conj (look (A.order n).reverse (times t) (flip (A.V n t)) (over w) B)) = signs w * (A.G n t B * conj (look (A.order n).reverse (times t) (flip (A.V n t)) (over w) B))
    ring
  rw [value, value, tsum_congr each, tsum_mul_left, Complex.conj_tsum]

theorem over_shift (y : ℂ) (w : Script) : over (shiftBy y w) = shiftBy (-conj y) (over w) := by
  rw [over, over, shiftBy, shiftBy, List.map_map, List.map_map]
  refine List.map_congr_left fun l _ => Prod.ext (Prod.ext ?_ rfl) rfl
  show -conj (l.1.1 + y) = -conj l.1.1 + -conj y
  rw [map_add]
  ring

theorem signs_shift (y : ℂ) (w : Script) : signs (shiftBy y w) = signs w := by
  rw [signs, signs, shiftBy, List.map_map]
  rfl

#print axioms Clear.ne
#print axioms Clear.first
#print axioms Clear.second
#print axioms swap_small
#print axioms site_small
#print axioms swell_one
#print axioms chain_small
#print axioms look_small
#print axioms site_smooth
#print axioms chain_smooth
#print axioms look_smooth
#print axioms site_measurable
#print axioms chain_measurable
#print axioms look_measurable
#print axioms order_short
#print axioms inner_small
#print axioms small_integrable
#print axioms inner_measurable
#print axioms part_small
#print axioms value_small
#print axioms value_count
#print axioms room
#print axioms value_path
#print axioms value_smooth
#print axioms value_over
#print axioms over_shift
#print axioms signs_shift
end Plans
