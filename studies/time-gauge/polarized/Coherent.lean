import Lowers

/- **Many waves act like a classical field.** In the state with many waves `T^{11}` every operator that takes a wave away is a number, up to a small rest. This holds for all four entries, and for products of any number of them. -/
namespace Coherent
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Meek Gathered Weber Crossed Lowers
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

theorem tied_comp {V U : Set ℂ} {f : ℂ → Acts} (h : Tied V f) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U) (m : ∀ ζ ∈ U, φ ζ ∈ V) : Tied U fun ζ => f (φ ζ) := by
  induction h with
  | const s => exact Tied.const s
  | add _ _ h1 h2 => exact h1.add h2
  | @smul k hk f _ ih => exact Tied.smul (m := fun ζ => k (φ ζ)) ⟨hk.1.comp hφ m, hk.2.imp fun C hC ζ h => hC _ (m ζ h)⟩ ih
  | same _ e ih => exact ih.same fun ζ h => e _ (m ζ h)

/-- **A bound on a line holds everywhere to the right of it**, for all states that depend on one point in this way. -/
theorem tied_line {f : ℂ → Acts} (h : Tied {y | 1 / 2 ≤ y.re} f) {b X : ℝ} (hb : 1 ≤ b) (line : ∀ y : ℂ, y.re = b → ‖into (state (f y))‖ ≤ X) (y : ℂ) (hy : b ≤ y.re) : ‖into (state (f y))‖ ≤ X := by
  rcases hy.eq_or_lt with e | lt
  · exact line y e.symm
  let v : Waves := state (f y)
  obtain ⟨s, hs⟩ := state_surjective (back v)
  let V : Set ℂ := {ζ | -(1 / 2) < ζ.im}
  let F : ℂ → ℂ := fun ζ => meet s (f (b - ζ * Complex.I))
  have re : ∀ ζ : ℂ, ((b : ℂ) - ζ * Complex.I).re = b + ζ.im := fun ζ => by simp
  have calm : Calm V F := (Tied.const (V := V) s).pair (tied_comp h (φ := fun ζ : ℂ => (b : ℂ) - ζ * Complex.I) (by fun_prop) fun ζ hζ => by
    have : -(1 / 2) < ζ.im := hζ
    show 1 / 2 ≤ ((b : ℂ) - ζ * Complex.I).re
    rw [re]
    linarith) meet
  have known : ∀ ζ : ℂ, F ζ = ⟪v, (state (f (b - ζ * Complex.I)) : Waves)⟫_ℂ := fun ζ => by
    rw [inner_eq, ← hs]
    rfl
  obtain ⟨C, hC⟩ := calm.2
  have e0 : 0 < y.re - b := by linarith
  have p := Haze.poisson (F := F) (δ := 1 / 2) (C := C) (by norm_num) (by simpa [V] using calm.1) (fun ζ hζ => hC ζ (show -(1 / 2) < ζ.im by linarith)) e0 (-y.im)
  have at_y : F (((-y.im : ℝ) : ℂ) + ((y.re - b : ℝ) : ℂ) * Complex.I) = ⟪v, v⟫_ℂ := by
    rw [known, show (b : ℂ) - (((-y.im : ℝ) : ℂ) + ((y.re - b : ℝ) : ℂ) * Complex.I) * Complex.I = y by refine Complex.ext ?_ ?_ <;> simp]
  rw [at_y] at p
  have low : ‖⟪v, v⟫_ℂ‖ ≤ ‖v‖ * X := by
    rw [← p]
    have : ‖v‖ * X = ∫ t : ℝ, Haze.haze (y.re - b) (-y.im) t * (‖v‖ * X) := by rw [integral_mul_const, Haze.haze_total e0, one_mul]
    rw [this]
    refine norm_integral_le_of_norm_le ((Haze.haze_integrable e0 _).mul_const _) (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Haze.haze_pos e0 _ _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Haze.haze_pos e0 _ _).le
    rw [known]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (into.norm_map _).symm.trans_le (line _ (by rw [re, Complex.ofReal_im, add_zero]))
  have sq : ‖⟪v, v⟫_ℂ‖ = ‖v‖ * ‖v‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow]
    simp [pow_two]
  rw [sq] at low
  refine (into.norm_map _).trans_le ?_
  rcases (norm_nonneg v).eq_or_lt with z | pos
  · refine (show ‖v‖ ≤ X from ?_)
    rw [← z]
    exact (norm_nonneg _).trans (line b (Complex.ofReal_re b))
  · exact le_of_mul_le_mul_left low pos

/-- The points stand to the right of the steps of a stair. -/
def Stairs : ℝ → List Right → Prop
  | _, [] => True
  | b, y :: V => b ≤ y.1.re ∧ Stairs (b + 2) V

/-- The points stand on the steps. -/
def Steps : ℝ → List Right → Prop
  | _, [] => True
  | b, y :: V => y.1.re = b ∧ Steps (b + 2) V

theorem Stairs.lower {V : List Right} : ∀ {b b' : ℝ}, b' ≤ b → Stairs b V → Stairs b' V := by
  induction V with
  | nil => exact fun _ _ => trivial
  | cons y V ih => exact fun h l => ⟨h.trans l.1, ih (by linarith) l.2⟩

theorem Stairs.part {V V' : List Right} (h : V'.Sublist V) : ∀ {b : ℝ}, Stairs b V → Stairs b V' := by
  induction h with
  | slnil => exact fun l => l
  | cons y _ ih => exact fun l => (ih l.2).lower (by linarith)
  | cons₂ y _ ih => exact fun l => ⟨l.1, ih l.2⟩

theorem Steps.stairs {V : List Right} : ∀ {b : ℝ}, Steps b V → Stairs b V := by
  induction V with
  | nil => exact fun _ => trivial
  | cons y V ih => exact fun l => ⟨l.1.ge, ih l.2⟩

theorem Steps.right {V : List Right} : ∀ {b : ℝ}, Steps b V → ∀ v ∈ V, b ≤ v.1.re ∧ v.1.re + 2 ≤ b + 2 * V.length := by
  induction V with
  | nil => exact fun _ v hv => absurd hv List.not_mem_nil
  | cons y V ih =>
    intro b l v hv
    rw [List.length_cons]
    push_cast
    have n : (0 : ℝ) ≤ V.length := by positivity
    rcases List.mem_cons.mp hv with rfl | h
    · constructor <;> linarith [l.1]
    · obtain ⟨h1, h2⟩ := ih l.2 v h
      constructor <;> linarith

/-- Points on different steps have a distance of at least two. -/
theorem Steps.apart {V : List Right} : ∀ {b : ℝ}, Steps b V → V.Nodup ∧ ∀ u ∈ V, ∀ v ∈ V, u ≠ v → 2 ≤ ‖u.1 - v.1‖ := by
  induction V with
  | nil => exact fun _ => ⟨List.nodup_nil, fun u hu => absurd hu List.not_mem_nil⟩
  | cons y V ih =>
    intro b l
    obtain ⟨i1, i2⟩ := ih l.2
    have far : ∀ v ∈ V, 2 ≤ ‖v.1 - y.1‖ := fun v hv => by
      refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [Complex.sub_re]
      linarith [(l.2.right v hv).1, l.1]
    refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, i1⟩, fun u hu v hv ne => ?_⟩
    · have := far y h
      rw [sub_self, norm_zero] at this
      linarith
    · rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
      · exact absurd rfl ne
      · rw [norm_sub_rev]; exact far v hv'
      · exact far u hu'
      · exact i2 u hu' v hv' ne

/-- Any choice from points on a stair can be put in the order of the stair. -/
theorem choose_word {P V : List Right} {b X : ℝ} {k : ℕ} {S : Waves} (hP : P.Nodup) (l : Stairs b P) (h : ∀ V : List Right, V.length = k → Stairs b V → ‖drops V S‖ ≤ X) (nd : V.Nodup) (sub : V ⊆ P) (len : V.length = k) : ‖drops V S‖ ≤ X := by
  classical
  have p : V.Perm (P.filter (· ∈ V)) := (List.perm_ext_iff_of_nodup nd (hP.filter _)).mpr fun a => by
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨sub h, h⟩, fun h => h.2⟩
  rw [drops_perm p]
  exact h _ (p.length_eq.symm.trans len) (l.part List.filter_sublist)

/-- **It is enough to look at points on the steps.** -/
theorem on_steps {r : List Right} {X : ℝ} (V : List Right) : ∀ (W : List Right) {b : ℝ}, 1 ≤ b → Stairs b V → (∀ U : List Right, U.length = V.length → Steps b U → ‖drops (W ++ U) (crest r)‖ ≤ X) → ‖drops (W ++ V) (crest r)‖ ≤ X := by
  induction V with
  | nil => exact fun W b _ _ h => h [] rfl trivial
  | cons v V ih =>
    intro W b hb l h
    have acts : ∀ (L : List Right) (f : ℂ → Acts), Tied {y | 1 / 2 ≤ y.re} f → Tied {y | 1 / 2 ≤ y.re} fun ζ => L.foldr (fun u x => Entries.wipe true false u.1 x) (f ζ) := fun L f hf => by
      induction L with
      | nil => exact hf
      | cons u L ih' => exact ih'.wipe (y := fun _ => u.1) (differentiableOn_const _) (fun _ _ => u.2.le) true false
    have drop : ∀ (L : List Right) (x : Acts), drops L (state x) = state (L.foldr (fun u x => Entries.wipe true false u.1 x) x) := fun L x => by
      induction L with
      | nil => rfl
      | cons u L ih' => rw [drops_cons, ih']; rfl
    let f : ℂ → Acts := fun ζ => W.foldr (fun u x => Entries.wipe true false u.1 x) (Entries.wipe true false ζ (V.foldr (fun u x => Entries.wipe true false u.1 x) (letters r)))
    have t : Tied {y | 1 / 2 ≤ y.re} f := acts W _ ((acts V _ (Tied.const (letters r))).wipe differentiableOn_id (fun ζ h => h) true false)
    have know : ∀ y : Right, drops (W ++ y :: V) (crest r) = state (f y.1) := fun y => by
      rw [show drops (W ++ y :: V) (crest r) = drops W (remove true false y (drops V (crest r))) from List.foldr_append .., ← letters_state, drop]
      exact drop W _
    rw [know, ← into.norm_map]
    refine tied_line t hb (fun y hy => ?_) v.1 l.1
    let Y : Right := ⟨y, by rw [hy]; linarith⟩
    have k := know Y
    rw [into.norm_map, show f y = f Y.1 from rfl, ← k, show W ++ Y :: V = (W ++ [Y]) ++ V by simp]
    refine ih (W ++ [Y]) (b := b + 2) (by linarith) l.2 fun U hU s => ?_
    rw [show (W ++ [Y]) ++ U = W ++ Y :: U by simp]
    exact h (Y :: U) (by rw [List.length_cons, List.length_cons, hU]) ⟨hy, s⟩

theorem Steps.append {V : List Right} {w : Right} : ∀ {b : ℝ}, Steps b V → b + 2 * V.length ≤ w.1.re → Stairs b (V ++ [w]) := by
  induction V with
  | nil => exact fun {b} _ h => ⟨by simpa using h, trivial⟩
  | cons y V ih =>
    intro b l h
    rw [List.length_cons] at h
    push_cast at h
    exact ⟨l.1.ge, ih l.2 (by linarith)⟩

/-- The length with one more wave of any kind. -/
theorem make_norm (a b : Bool) {z : Right} (h : 1 ≤ z.1.re) (q : Waves) : ‖create a b z q‖ ≤ 2 * (‖remove a b z.bar q‖ + ‖remove a (!b) z.bar q‖) := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [make_sq]
  have h1 : 2 * z.1.re / (2 * z.1.re - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 2 * z.1.re / ((2 * z.1.re) ^ 2 - 1) ≤ 2 := by rw [div_le_iff₀ (by nlinarith)]; nlinarith
  have x := norm_nonneg (remove a b z.bar q)
  have y := norm_nonneg (remove a (!b) z.bar q)
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖remove a b z.bar q‖), mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖remove a (!b) z.bar q‖), mul_nonneg x y]

/-- A power of a number a little above one. -/
theorem pow_near {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (k : ℕ) : (1 + x) ^ k ≤ 1 + 2 ^ k * x := by
  have h : (1 + x) ^ k ≤ 1 + (2 ^ k - 1) * x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      have t : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      have := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 ^ k - 1) (mul_nonneg x0 (by linarith : 0 ≤ 1 - x))]
  linarith

/-- The length of the state with one more wave of the first kind, compared with the waves themselves. -/
theorem first_kind {z : Right} (r : List Right) {E : ℝ} (E0 : 0 ≤ E) (h : 1 ≤ z.1.re) (q : Waves) (hq : ‖remove false false z.bar q‖ + ‖remove false true z.bar q‖ ≤ E * (‖gain r z.bar.1‖ * ‖crest r‖)) : ‖create false false z q‖ ≤ E * ‖crest (z :: r)‖ := by
  let σ := 2 * z.1.re
  have hσ : 2 ≤ σ := by simp only [σ]; linarith
  have t0 : 0 ≤ σ / (σ - 1) := div_nonneg (by linarith) (by linarith)
  have Rs : ‖crest (z :: r)‖ ^ 2 = σ / (σ - 1) * (‖gain r z.bar.1‖ * ‖crest r‖) ^ 2 := by
    show ‖create false false z (crest r)‖ ^ 2 = _
    rw [first_sq, mul_pow]
    rfl
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have t' : σ / (σ ^ 2 - 1) ≤ σ / (σ - 1) := div_le_div_of_nonneg_left (by linarith) (by linarith) (by nlinarith)
  rw [make_sq, mul_pow E, Rs]
  show σ / (σ - 1) * _ + σ / (σ ^ 2 - 1) * ‖remove false true z.bar q‖ ^ 2 ≤ _
  have x0 : 0 ≤ ‖remove false false z.bar q‖ := norm_nonneg _
  have y0 : 0 ≤ ‖remove false true z.bar q‖ := norm_nonneg _
  calc _ ≤ σ / (σ - 1) * ‖remove false false z.bar q‖ ^ 2 + σ / (σ - 1) * ‖remove false true z.bar q‖ ^ 2 := by gcongr
    _ ≤ σ / (σ - 1) * (‖remove false false z.bar q‖ + ‖remove false true z.bar q‖) ^ 2 := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg x0 y0]) t0
    _ ≤ σ / (σ - 1) * (E * (‖gain r z.bar.1‖ * ‖crest r‖)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) t0
    _ = _ := by ring

/-- All the small terms together. -/
theorem tally {c K G X Y Z : ℝ} (c0 : 0 ≤ c) (K0 : 0 ≤ K) (G0 : 0 ≤ G) (G1 : G ≤ 1) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (Z0 : 0 ≤ Z) (k : ℕ) :
    (1 + (2 ^ k + 4 ^ k * K ^ 2) * G) * X + 4 ^ k * K ^ 3 * G * Y + 2 * (c * G * X + c * G * (2 ^ k * K) * Y) * K + 2 * (c * G * (G * (4 ^ k * K ^ 2)) * Z + c * G * (2 ^ k * K) * Y) * K  + 2 * (c * (G * G) * (2 ^ k * K) * Z + c * (G * G) * Y) * K ≤ (1 + (2 ^ k + 4 ^ k * K ^ 2 + 4 ^ k * K ^ 3 + 4 * c * K + 6 * c * 2 ^ k * K ^ 2 + 2 * c * 4 ^ k * K ^ 3) * G) * X + (2 ^ k + 4 ^ k * K ^ 2 + 4 ^ k * K ^ 3 + 4 * c * K + 6 * c * 2 ^ k * K ^ 2 + 2 * c * 4 ^ k * K ^ 3) * G * (Y + G * Z) := by
  have x1 : 0 ≤ G * X * (4 ^ k * K ^ 3 + 2 * c * K + 6 * c * 2 ^ k * K ^ 2 + 2 * c * 4 ^ k * K ^ 3) := by positivity
  have y1 : 0 ≤ G * Y * (2 ^ k + 4 ^ k * K ^ 2 + 2 * c * K + 2 * c * 2 ^ k * K ^ 2 + 2 * c * 4 ^ k * K ^ 3 + 2 * c * K * (1 - G)) := by
    have : 0 ≤ 1 - G := by linarith
    positivity
  have z1 : 0 ≤ G * G * Z * (2 ^ k + 4 ^ k * K ^ 2 + 4 ^ k * K ^ 3 + 4 * c * K + 4 * c * 2 ^ k * K ^ 2) := by positivity
  linarith

/-- **One step.** `X`, `Y` and `Z` bound the products of `k`, `k - 1` and `k - 2` operators on the waves that are there. With one more wave the bound for `k` operators grows by a factor close to one and by something small. -/
theorem grow {K : ℝ} (K1 : 1 ≤ K) (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ {b g X Y Z : ℝ}, 1 ≤ b → 2 ≤ g → 0 ≤ X → 0 ≤ Y → 0 ≤ Z → ∀ (z : Right) (r : List Right), b + 2 * k + g ≤ z.1.re →
    (∀ y : Right, b ≤ y.1.re → ‖gain r y.1‖ ≤ K ∧ 1 ≤ K * ‖gain r y.1‖ ∧ ‖loss r y.1‖ ≤ K) →
    (∀ V : List Right, V.length = k → Stairs b V → ‖drops V (crest r)‖ ≤ X * ‖crest r‖) → (∀ V : List Right, V.length + 1 = k → Stairs b V → ‖drops V (crest r)‖ ≤ Y * ‖crest r‖) →
    (∀ V : List Right, V.length + 2 = k → Stairs b V → ‖drops V (crest r)‖ ≤ Z * ‖crest r‖) →
    ∀ U : List Right, U.length = k → Steps b U → ‖drops U (crest (z :: r))‖ ≤ ((1 + M * g⁻¹) * X + M * g⁻¹ * (Y + g⁻¹ * Z)) * ‖crest (z :: r)‖ := by
  have K0 : 0 ≤ K := by linarith
  obtain ⟨c, c0, hc⟩ := passes K0 k
  refine ⟨2 ^ k + 4 ^ k * K ^ 2 + 4 ^ k * K ^ 3 + 4 * c * K + 6 * c * 2 ^ k * K ^ 2 + 2 * c * 4 ^ k * K ^ 3, by positivity, fun {b g X Y Z} hb g2 X0 Y0 Z0 z r hz small hX hY hZ U hU sU => ?_⟩
  have g0 : 0 < g := by linarith
  have G0 : 0 < g⁻¹ := inv_pos.mpr g0
  have G1 : g⁻¹ ≤ 1 := (inv_anti₀ two_pos g2).trans (by norm_num)
  obtain ⟨nd, apU⟩ := sU.apart
  have rU := sU.right
  rw [hU] at rU
  have zb : z.bar.1.re = z.1.re := Complex.conj_re _
  have k0 : (0 : ℝ) ≤ k := by positivity
  have farz : ∀ v ∈ U, g ≤ ‖z.bar.1 - v.1‖ := fun v hv => by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    rw [Complex.sub_re, zb]
    linarith [(rU v hv).2]
  have zU : z.bar ∉ U := fun h => by
    have := farz _ h
    rw [sub_self, norm_zero] at this
    linarith
  let Q : Set Right := {u | u ∈ U ∨ u = z.bar}
  have UQ : ∀ u ∈ U, u ∈ Q := fun u h => Or.inl h
  have zQ : z.bar ∈ Q := Or.inr rfl
  have right : ∀ u ∈ Q, b ≤ u.1.re := fun u h => by
    rcases h with h | rfl
    · exact (rU u h).1
    · rw [zb]; linarith
  have apart : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → 2 ≤ ‖u.1 - v.1‖ := fun u hu v hv ne => by
    rcases hu with hu | rfl <;> rcases hv with hv | rfl
    · exact apU u hu v hv ne
    · rw [norm_sub_rev]; exact g2.trans (farz u hu)
    · exact g2.trans (farz v hv)
    · exact absurd rfl ne
  have small' : ∀ u ∈ Q, ‖gain r u.1‖ ≤ K ∧ ‖loss r u.1‖ ≤ K := fun u hu => ⟨(small u (right u hu)).1, (small u (right u hu)).2.2⟩
  have inv : ∀ w : ℂ, g ≤ w.re → ‖w⁻¹‖ ≤ g⁻¹ := fun w hw => by
    rw [norm_inv]
    exact inv_anti₀ g0 (hw.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  have near : ∀ u ∈ Q, ‖(u.1 + z.1 - 1)⁻¹‖ ≤ g⁻¹ ∧ ‖(u.1 + z.1 + 1)⁻¹‖ ≤ g⁻¹ := fun u hu => by
    have := right u hu
    constructor <;> refine inv _ ?_
    · rw [Complex.sub_re, Complex.add_re, Complex.one_re]; linarith
    · rw [Complex.add_re, Complex.add_re, Complex.one_re]; linarith
  obtain ⟨A, B, D, e, hA, hB, hD⟩ := hc apart small' g2 near U hU nd UQ
  let P := ‖crest r‖
  have P0 : 0 < P := crest_ne r
  let Λ := ‖gain r z.bar.1‖
  have Λ0 : 0 ≤ Λ := norm_nonneg _
  obtain ⟨u1, u2, u3⟩ := small z.bar (right _ zQ)
  let R := ‖crest (z :: r)‖
  have R0 : 0 ≤ R := norm_nonneg _
  have ΛR : Λ * P ≤ R := by
    refine (abs_le_of_sq_le_sq' ?_ R0).2
    show (Λ * P) ^ 2 ≤ ‖create false false z (crest r)‖ ^ 2
    rw [first_sq, ← mul_pow]
    exact le_mul_of_one_le_left (by positivity) (by rw [le_div_iff₀ (by linarith)]; linarith)
  have PΛ : P ≤ K * (Λ * P) := by
    have := mul_le_mul_of_nonneg_right u2 P0.le
    linarith
  have PR : P ≤ K * R := PΛ.trans (mul_le_mul_of_nonneg_left ΛR K0)
  -- all products that come out have their points on a stair
  have pool : (U ++ [z.bar]).Nodup ∧ Stairs b (U ++ [z.bar]) := by
    refine ⟨List.nodup_append.mpr ⟨nd, List.nodup_singleton _, fun a ha b hb => ?_⟩, sU.append (by rw [hU, zb]; linarith)⟩
    rw [List.mem_singleton] at hb
    exact fun e => zU (by rw [← hb, ← e]; exact ha)
  have into' : ∀ {V : List Right}, V ⊆ z.bar :: U → V ⊆ U ++ [z.bar] := fun h v hv => by
    rcases List.mem_cons.mp (h hv) with rfl | h'
    · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact List.mem_append_left _ h'
  have bX : ∀ {C : ℝ} {q : Waves}, Comb (crest r) (z.bar :: U) (· = k) C q → ‖q‖ ≤ C * (X * P) := fun h => h.norm (by positivity) fun V a b' c => choose_word pool.1 pool.2 hX a (into' b') c
  have bY : ∀ {C : ℝ} {q : Waves}, Comb (crest r) (z.bar :: U) (· + 1 = k) C q → ‖q‖ ≤ C * (Y * P) := fun {C q} h => h.norm (by positivity) fun V a b' c =>
    choose_word (k := k - 1) pool.1 pool.2 (fun V hV => hY V (by omega)) a (into' b') (by omega)
  have bZ : ∀ {C : ℝ} {q : Waves}, Comb (crest r) (z.bar :: U) (· + 2 = k) C q → ‖q‖ ≤ C * (Z * P) := fun {C q} h => h.norm (by positivity) fun V a b' c =>
    choose_word (k := k - 2) pool.1 pool.2 (fun V hV => hZ V (by omega)) a (into' b') (by omega)
  have z1 : 1 ≤ z.1.re := by linarith
  have T1 : ‖create false false z (drops U (crest r))‖ ≤ ((1 + (2 ^ k + 4 ^ k * K ^ 2) * g⁻¹) * X + 4 ^ k * K ^ 3 * g⁻¹ * Y) * R := by
    obtain ⟨m, q, e1, hm, hq⟩ := act_far apart small' K0 g2 U nd UQ z.bar zQ zU farz
    have hs := act_side apart small' K0 g0 U nd UQ z.bar zQ zU farz
    rw [hU] at hm hq hs
    have a : ‖remove false false z.bar (drops U (crest r))‖ ≤ (1 + (2 ^ k + 4 ^ k * K ^ 2) * g⁻¹) * X * (Λ * P) := by
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      calc _ ≤ Λ * (1 + 2 ^ k * g⁻¹) * (X * P) + g⁻¹ * (4 ^ k * K) * (X * P) := add_le_add (mul_le_mul (hm.trans (mul_le_mul_of_nonneg_left (pow_near G0.le G1 k) Λ0)) (hX U hU sU.stairs) (norm_nonneg _) (by positivity)) (bX hq)
        _ ≤ Λ * (1 + 2 ^ k * g⁻¹) * (X * P) + g⁻¹ * (4 ^ k * K) * (X * (K * (Λ * P))) := by gcongr
        _ = _ := by ring
    have b' : ‖remove false true z.bar (drops U (crest r))‖ ≤ 4 ^ k * K ^ 3 * g⁻¹ * Y * (Λ * P) := by
      calc _ ≤ g⁻¹ * (4 ^ k * K ^ 2) * (Y * P) := bY hs
        _ ≤ g⁻¹ * (4 ^ k * K ^ 2) * (Y * (K * (Λ * P))) := by gcongr
        _ = _ := by ring
    refine first_kind r (by positivity) z1 _ ((add_le_add a b').trans (le_of_eq (by ring)))
  have T2 : ‖create true false z A‖ ≤ 2 * (c * g⁻¹ * X + c * g⁻¹ * (2 ^ k * K) * Y) * (K * R) := by
    have x := bX (hA.more (I' := (· = k)) zU fun n h => h)
    have y := bY (push_last apart small' K0 (N := k) UQ (fun n h => by omega) zQ zU hA)
    calc _ ≤ 2 * (c * g⁻¹ * (X * P) + c * g⁻¹ * (2 ^ k * K) * (Y * P)) := (make_norm true false z1 A).trans (mul_le_mul_of_nonneg_left (add_le_add x y) zero_le_two)
      _ = 2 * (c * g⁻¹ * X + c * g⁻¹ * (2 ^ k * K) * Y) * P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left PR (by positivity)
  have T3 : ‖create false true z B‖ ≤ 2 * (c * g⁻¹ * (g⁻¹ * (4 ^ k * K ^ 2)) * Z + c * g⁻¹ * (2 ^ k * K) * Y) * (K * R) := by
    have x := bZ (push_side apart small' K0 (N := k) (I' := (· + 2 = k)) g0 UQ (fun n h => by omega) (fun n h => by omega) zQ zU farz hB)
    have y := bY (push_first apart small' K0 (N := k) UQ (fun n h => by omega) zQ zU hB)
    calc _ ≤ 2 * (c * g⁻¹ * (g⁻¹ * (4 ^ k * K ^ 2)) * (Z * P) + c * g⁻¹ * (2 ^ k * K) * (Y * P)) := (make_norm false true z1 B).trans (mul_le_mul_of_nonneg_left (add_le_add x y) zero_le_two)
      _ = 2 * (c * g⁻¹ * (g⁻¹ * (4 ^ k * K ^ 2)) * Z + c * g⁻¹ * (2 ^ k * K) * Y) * P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left PR (by positivity)
  have T4 : ‖create true true z D‖ ≤ 2 * (c * (g⁻¹ * g⁻¹) * (2 ^ k * K) * Z + c * (g⁻¹ * g⁻¹) * Y) * (K * R) := by
    have x := bZ (push_last apart small' K0 (N := k) UQ (fun n h => by omega) zQ zU hD)
    have y := bY (hD.more (I' := (· + 1 = k)) zU fun n h => by omega)
    calc _ ≤ 2 * (c * (g⁻¹ * g⁻¹) * (2 ^ k * K) * (Z * P) + c * (g⁻¹ * g⁻¹) * (Y * P)) := (make_norm true true z1 D).trans (mul_le_mul_of_nonneg_left (add_le_add x y) zero_le_two)
      _ = 2 * (c * (g⁻¹ * g⁻¹) * (2 ^ k * K) * Z + c * (g⁻¹ * g⁻¹) * Y) * P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left PR (by positivity)
  rw [show crest (z :: r) = create false false z (crest r) from rfl, e]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add T1 T2)) T3)) T4)).trans ?_
  show _ ≤ _ * R
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (tally c0 K0 G0.le G1 X0 Y0 Z0 k) R0)
  ring

/-- **All products of `k` operators are small** when there are many waves far away. The number of waves may be as large as `ν` times the distance `g`. -/
def Small (k : ℕ) : Prop := ∀ ν η : ℝ, 0 ≤ ν → 0 < η → ∃ G : ℝ, 2 ≤ G ∧ ∀ g : ℝ, G ≤ g → ∀ b : ℝ, 1 ≤ b → ∀ r : List Right, (r.length : ℝ) ≤ ν * g → (∀ z ∈ r, b + 2 * k + g ≤ z.1.re) →
  ∀ V : List Right, V.length = k → Stairs b V → ‖drops V (crest r)‖ ≤ η * ‖crest r‖

/-- A product of many factors close to one. -/
theorem many {ν g x : ℝ} (g0 : 0 < g) (x0 : 0 ≤ x) {n : ℕ} (h : (n : ℝ) ≤ ν * g) : (1 + x * g⁻¹) ^ n ≤ Real.exp (ν * x) := by
  calc (1 + x * g⁻¹) ^ n ≤ Real.exp (x * g⁻¹) ^ n := pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = Real.exp (n * (x * g⁻¹)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (ν * g * (x * g⁻¹)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))
    _ = _ := by congr 1; field_simp

theorem even_small {ν g b : ℝ} (hb : 1 ≤ b) (hg : 1 ≤ g) {r : List Right} (len : (r.length : ℝ) ≤ ν * g) (far : ∀ z ∈ r, b + g ≤ z.1.re) (y : Right) (hy : b ≤ y.1.re) :
    ‖gain r y.1‖ ≤ Real.exp ν ∧ 1 ≤ Real.exp ν * ‖gain r y.1‖ ∧ ‖loss r y.1‖ ≤ Real.exp ν := by
  obtain ⟨h1, h2, h3⟩ := factors_small hb hg r far y hy
  have m := many (x := 1) (by linarith) zero_le_one len
  rw [one_mul, mul_one] at m
  exact ⟨h1.trans m, h2.trans (mul_le_mul_of_nonneg_right m (norm_nonneg _)), h3.trans m⟩

theorem small_one : Small 1 := fun ν η ν0 η0 => by
  let K := Real.exp ν
  have K0 : 0 < K := Real.exp_pos _
  let C := ν * (4 * K ^ 3) * Real.exp (ν * (3 * K ^ 2))
  have C0 : 0 ≤ C := by positivity
  refine ⟨max 2 ((C / η) ^ 2), le_max_left _ _, fun g hg b hb r len far V hV st => ?_⟩
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hV
  have g2 : 2 ≤ g := (le_max_left _ _).trans hg
  have g0 : 0 < g := by linarith
  have s0 : 0 < √g := Real.sqrt_pos.mpr g0
  have hs : C / η ≤ √g := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hg)
  have m := many (x := 1) g0 zero_le_one len
  rw [one_mul, mul_one] at m
  refine (cross hb (by linarith) r.length m r le_rfl (fun z hz => by have := far z hz; push_cast at this; linarith) y st.1).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have m' := many (x := 3 * K ^ 2) g0 (by positivity) len
  rw [← div_eq_mul_inv] at m'
  calc _ ≤ ν * g * (4 * K ^ 3 / (g * √g)) * Real.exp (ν * (3 * K ^ 2)) := mul_le_mul (mul_le_mul_of_nonneg_right len (by positivity)) m' (by positivity) (by positivity)
    _ = C / √g := by simp only [C]; field_simp
    _ ≤ η := by rw [div_le_iff₀ s0]; rw [div_le_iff₀ η0] at hs; linarith

theorem drops_vac (V : List Right) (h : V ≠ []) : drops V (crest []) = 0 := by
  induction V with
  | nil => exact absurd rfl h
  | cons y V ih =>
    rw [drops_cons]
    by_cases e : V = []
    · rw [e]
      exact (lower_vac true false y).trans (if_neg (by decide))
    · rw [ih e, map_zero]

theorem small_step {k : ℕ} (h1 : Small (k + 1)) (h2 : k = 0 ∨ Small k) : Small (k + 2) := fun ν η ν0 η0 => by
  let K := Real.exp ν
  have K1 : 1 ≤ K := Real.one_le_exp ν0
  obtain ⟨M, M0, hM⟩ := grow K1 (k + 2)
  let E := Real.exp (ν * M)
  have E0 : 0 < E := Real.exp_pos _
  let κ := η / (2 * (ν * M + 1) * E)
  have d0 : 0 < 2 * (ν * M + 1) * E := by positivity
  have κ0 : 0 < κ := div_pos η0 d0
  obtain ⟨G1, a1, b1⟩ := h1 ν κ ν0 κ0
  obtain ⟨G2, a2, b2⟩ : ∃ G : ℝ, 2 ≤ G ∧ ∀ g : ℝ, G ≤ g → ∀ b : ℝ, 1 ≤ b → ∀ r : List Right, (r.length : ℝ) ≤ ν * g → (∀ z ∈ r, b + 2 * k + g ≤ z.1.re) → ∀ V : List Right, V.length = k → Stairs b V → ‖drops V (crest r)‖ ≤ 1 * ‖crest r‖ := by
    rcases h2 with rfl | h
    · refine ⟨2, le_rfl, fun g _ b _ r _ _ V hV _ => ?_⟩
      rw [List.length_eq_zero_iff.mp hV, one_mul]
      exact le_rfl
    · exact h ν 1 ν0 one_pos
  refine ⟨max (max G1 G2) κ⁻¹, a1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun g hg b hb r len far V hV st => ?_⟩
  have g1 : G1 ≤ g := ((le_max_left _ _).trans (le_max_left _ _)).trans hg
  have g2 : G2 ≤ g := ((le_max_right _ _).trans (le_max_left _ _)).trans hg
  have g3 : g⁻¹ ≤ κ := inv_le_of_inv_le₀ κ0 ((le_max_right _ _).trans hg)
  have gg : 2 ≤ g := a1.trans g1
  have g0 : 0 < g := by linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = M * g⁻¹ * (κ + g⁻¹ * 1) := ⟨_, rfl⟩
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  have α0 : 0 ≤ M * g⁻¹ := by positivity
  have k0 : (0 : ℝ) ≤ k := by positivity
  have main : ‖drops V (crest r)‖ ≤ r.length * β * (1 + M * g⁻¹) ^ r.length * ‖crest r‖ := by
    induction r generalizing V with
    | nil => rw [drops_vac V (fun h => by rw [h] at hV; exact absurd hV (by simp)), norm_zero]; simp
    | cons z r ih =>
      have len' : (r.length : ℝ) ≤ ν * g := by rw [List.length_cons] at len; push_cast at len; linarith
      have far' : ∀ w ∈ r, b + 2 * ((k + 2 : ℕ) : ℝ) + g ≤ w.1.re := fun w hw => far w (List.mem_cons_of_mem _ hw)
      refine on_steps V [] hb st fun U hU sU => ?_
      have s := hM (X := r.length * β * (1 + M * g⁻¹) ^ r.length) (Y := κ) (Z := 1) hb gg (by positivity) κ0.le zero_le_one z r (far z List.mem_cons_self)
        (even_small hb (by linarith) len' fun w hw => by have := far' w hw; push_cast at this; linarith)
        (fun V hV st => ih len' far' V hV st)
        (fun V hV st => b1 g g1 b hb r len' (fun w hw => by have := far' w hw; push_cast at this ⊢; linarith) V (by omega) st)
        (fun V hV st => b2 g g2 b hb r len' (fun w hw => by have := far' w hw; push_cast at this ⊢; linarith) V (by omega) st) U (hU.trans hV) sU
      refine s.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← hβ, List.length_cons, pow_succ (1 + M * g⁻¹)]
      push_cast
      have q : 1 ≤ (1 + M * g⁻¹) ^ r.length * (1 + M * g⁻¹) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left q β0]
  refine main.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have m := many (x := M) g0 M0 len
  calc _ ≤ ν * g * β * E := mul_le_mul (mul_le_mul_of_nonneg_right len β0) m (by positivity) (by positivity)
    _ = ν * M * (κ + g⁻¹) * E := by rw [hβ]; field_simp
    _ ≤ ν * M * (κ + κ) * E := by gcongr
    _ ≤ (ν * M + 1) * (κ + κ) * E := by gcongr; linarith
    _ = η := by simp only [κ]; field_simp; ring

/-- **All products of the unwanted operator are small.** -/
theorem small_all (k : ℕ) : Small (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact small_one
    | 1 => exact small_step (ih 0 (by omega)) (Or.inl rfl)
    | k + 2 => exact small_step (ih (k + 1) (by omega)) (Or.inr (ih k (by omega)))

#print axioms tied_comp
#print axioms tied_line
#print axioms Stairs.lower
#print axioms Stairs.part
#print axioms Steps.stairs
#print axioms Steps.right
#print axioms Steps.apart
#print axioms choose_word
#print axioms on_steps
#print axioms Steps.append
#print axioms make_norm
#print axioms pow_near
#print axioms first_kind
#print axioms tally
#print axioms grow
#print axioms many
#print axioms even_small
#print axioms small_one
#print axioms drops_vac
#print axioms small_step
#print axioms small_all
end Coherent
