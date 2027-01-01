import Pulled

/- **Words of operators on a row of turning waves.** Any number of operators that take waves away act on the row, at any points. The length of the result is at most a fixed multiple of the length of the row, however many waves the row has, if they stand far away. -/
namespace Held
open Swaps Mirror Weave Entries Reorder Relations Conjugate Circular Evenly Glide Words Symmetric Crossed Coherent Spin Pulled
open scoped ComplexConjugate InnerProductSpace

section adjoints
variable (z : Right) (q r : Waves)

theorem conj_half : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]

theorem conj_turn : conj (Complex.I / 2 : ℂ) = -(Complex.I / 2) := by rw [map_div₀, Complex.conj_I, map_ofNat, neg_div]

theorem adjoint_uu : ⟪uu (on (fun c d => create c d z) q), r⟫_ℂ = ⟪q, bb (on (fun c d => remove c d z.bar) r)⟫_ℂ := by
  simp only [uu, bb, on, inner_add_left, inner_sub_left, inner_smul_left, inner_sub_right, inner_smul_right, adjoint, conj_half, conj_turn]
  ring

theorem adjoint_ub : ⟪ub (on (fun c d => create c d z) q), r⟫_ℂ = ⟪q, bu (on (fun c d => remove c d z.bar) r)⟫_ℂ := by
  simp only [ub, bu, on, inner_add_left, inner_sub_left, inner_smul_left, inner_add_right, inner_sub_right, inner_smul_right, adjoint, conj_half, conj_turn]
  ring

theorem adjoint_bu : ⟪bu (on (fun c d => create c d z) q), r⟫_ℂ = ⟪q, ub (on (fun c d => remove c d z.bar) r)⟫_ℂ := by
  simp only [ub, bu, on, inner_add_left, inner_sub_left, inner_smul_left, inner_add_right, inner_sub_right, inner_smul_right, adjoint, conj_half, conj_turn]
  ring

theorem adjoint_bb : ⟪bb (on (fun c d => create c d z) q), r⟫_ℂ = ⟪q, uu (on (fun c d => remove c d z.bar) r)⟫_ℂ := by
  simp only [uu, bb, on, inner_sub_left, inner_smul_left, inner_add_right, inner_sub_right, inner_smul_right, adjoint, conj_half, conj_turn]
  ring

end adjoints

/-- A sum of four parts with halves in front is at most twice as long as the longest. -/
theorem parts_norm {F : Bool → Bool → Waves} {R : ℝ} (h : ∀ a b, ‖F a b‖ ≤ R) : ‖uu F‖ ≤ 2 * R ∧ ‖ub F‖ ≤ 2 * R ∧ ‖bu F‖ ≤ 2 * R ∧ ‖bb F‖ ≤ 2 * R := by
  have n1 : ∀ a b, ‖(1 / 2 : ℂ) • F a b‖ ≤ R / 2 := fun a b => by
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith [h a b]
  have n2 : ∀ a b, ‖(Complex.I / 2 : ℂ) • F a b‖ ≤ R / 2 := fun a b => by
    rw [norm_smul, show ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 by simp]; linarith [h a b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    refine (add_le_add_right (norm_add_le _ _) _).trans ?_
    linarith [norm_sub_le ((1 / 2 : ℂ) • F false false) ((1 / 2 : ℂ) • F true true), n1 false false, n1 true true, n2 false true, n2 true false]
  · refine (norm_add_le _ _).trans ?_
    refine (add_le_add_right (norm_sub_le _ _) _).trans ?_
    linarith [norm_add_le ((1 / 2 : ℂ) • F false false) ((1 / 2 : ℂ) • F true true), n1 false false, n1 true true, n2 false true, n2 true false]
  · refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_right (norm_add_le _ _) _).trans ?_
    linarith [norm_add_le ((1 / 2 : ℂ) • F false false) ((1 / 2 : ℂ) • F true true), n1 false false, n1 true true, n2 false true, n2 true false]
  · refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_right (norm_sub_le _ _) _).trans ?_
    linarith [norm_sub_le ((1 / 2 : ℂ) • F false false) ((1 / 2 : ℂ) • F true true), n1 false false, n1 true true, n2 false true, n2 true false]

/-- **The length with one more wave of the mixed kind.** -/
theorem mixed_sq (z : Right) (w : Waves) : ‖ub (on (fun c d => create c d z) w)‖ ^ 2 = ‖bu (on (fun c d => remove c d z.bar) w)‖ ^ 2 + (2 * z.1.re + 1) / ((2 * z.1.re) ^ 2 - 1) * ‖uu (on (fun c d => remove c d z.bar) w)‖ ^ 2
    + (2 * z.1.re - 1) / ((2 * z.1.re) ^ 2 - 1) * ‖bb (on (fun c d => remove c d z.bar) w)‖ ^ 2 + 1 / ((2 * z.1.re) ^ 2 - 1) * ‖ub (on (fun c d => remove c d z.bar) w)‖ ^ 2 := by
  have s : z.bar.1 + z.1 = ((2 * z.1.re : ℝ) : ℂ) := by
    show conj z.1 + z.1 = _
    rw [add_comm, Complex.add_conj]
  have rule : Rule (fun c d => remove c d z.bar) (fun c d => create c d z) (z.bar.1 + z.1) := fun a b c d q => exchange a b c d z.bar z q
  have h := rule_mixed rule (square_ne z.bar z) w
  have flip : ∀ u v : Waves, ⟪u, v⟫_ℂ = conj ⟪v, u⟫_ℂ := fun u v => (inner_conj_symm u v).symm
  have e : ((‖ub (on (fun c d => create c d z) w)‖ ^ 2 : ℝ) : ℂ) = ((‖bu (on (fun c d => remove c d z.bar) w)‖ ^ 2 + (2 * z.1.re + 1) / ((2 * z.1.re) ^ 2 - 1) * ‖uu (on (fun c d => remove c d z.bar) w)‖ ^ 2
      + (2 * z.1.re - 1) / ((2 * z.1.re) ^ 2 - 1) * ‖bb (on (fun c d => remove c d z.bar) w)‖ ^ 2 + 1 / ((2 * z.1.re) ^ 2 - 1) * ‖ub (on (fun c d => remove c d z.bar) w)‖ ^ 2 : ℝ) : ℂ) := by
    rw [sq_inner, adjoint_ub, h, inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      flip w (ub _), adjoint_ub, flip w (bb _), adjoint_bb, flip w (uu _), adjoint_uu, flip w (bu _), adjoint_bu, s]
    simp only [← sq_inner, Complex.conj_ofReal]
    push_cast
    ring
  exact_mod_cast e

/-- The same as an estimate. -/
theorem mixed_le {z : Right} (z4 : 4 ≤ z.1.re) (w : Waves) {R : ℝ} (hR : ∀ c d, ‖remove c d z.bar w‖ ≤ R) : ‖ub (on (fun c d => create c d z) w)‖ ≤ ‖bu (on (fun c d => remove c d z.bar) w)‖ + 4 * R / √z.1.re := by
  have R0 : 0 ≤ R := (norm_nonneg _).trans (hR true true)
  have z0 : 0 < z.1.re := by linarith
  obtain ⟨p1, p2, -, p4⟩ := parts_norm (F := on (fun c d => remove c d z.bar) w) hR
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mixed_sq]
  set x := z.1.re with hx
  have d0 : 0 < (2 * x) ^ 2 - 1 := by nlinarith
  have sq : ∀ {v : Waves}, ‖v‖ ≤ 2 * R → ‖v‖ ^ 2 ≤ 4 * R ^ 2 := fun {v} h => by nlinarith [norm_nonneg v]
  have c1 : (2 * x + 1) / ((2 * x) ^ 2 - 1) ≤ 1 / x := by rw [div_le_div_iff₀ d0 z0]; nlinarith
  have c2 : (2 * x - 1) / ((2 * x) ^ 2 - 1) ≤ 1 / x := by rw [div_le_div_iff₀ d0 z0]; nlinarith
  have c3 : 1 / ((2 * x) ^ 2 - 1) ≤ 1 / x := by rw [div_le_div_iff₀ d0 z0]; nlinarith
  have t1 := mul_le_mul c1 (sq p1) (sq_nonneg _) (by positivity)
  have t2 := mul_le_mul c2 (sq p4) (sq_nonneg _) (by positivity)
  have t3 := mul_le_mul c3 (sq p2) (sq_nonneg _) (by positivity)
  have e : (‖bu (on (fun c d => remove c d z.bar) w)‖ + 4 * R / √x) ^ 2 = ‖bu (on (fun c d => remove c d z.bar) w)‖ ^ 2 + 2 * ‖bu (on (fun c d => remove c d z.bar) w)‖ * (4 * R / √x) + 16 * R ^ 2 * (1 / x) := by
    have : √x ^ 2 = x := Real.sq_sqrt z0.le
    rw [add_sq, div_pow, mul_pow, this]
    ring
  rw [e]
  have : 0 ≤ 2 * ‖bu (on (fun c d => remove c d z.bar) w)‖ * (4 * R / √x) := by positivity
  have : 0 ≤ R ^ 2 * (1 / x) := by positivity
  nlinarith

/-- A word as a linear map. -/
noncomputable def taker (ℓ : List Letter) : Waves →ₗ[ℂ] Waves where
  toFun := takes ℓ
  map_add' := takes_add ℓ
  map_smul' := takes_smul ℓ

/-- **A mixed wave far away under a word of operators.** -/
theorem pull_mixed {z : Right} (hz : z.1.im = 0) (z4 : 4 ≤ z.1.re) (q : Waves) {B : ℝ} (ℓ : List Letter) (hℓ : ∀ x ∈ ℓ, x.2.1.re = 1) (hB : ∀ ℓ' : List Letter, ℓ'.length = ℓ.length + 1 → (∀ x ∈ ℓ', 1 ≤ x.2.1.re) → ‖takes ℓ' q‖ ≤ B) :
    ‖takes ℓ (ub (on (fun c d => create c d z) q))‖ ≤ ‖takes ℓ (bu (on (fun c d => remove c d z) q))‖ + 14 * 32 ^ ℓ.length / √z.1.re * B := by
  have bar : z.bar = z := Subtype.ext (Complex.conj_eq_iff_im.mpr hz)
  have z0 : 0 < z.1.re := by linarith
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB (((true, true), z) :: ℓ) rfl fun x hx => (List.mem_cons.mp hx).elim (fun e => by rw [e]; show 1 ≤ z.1.re; linarith) fun h => (hℓ x h).ge)
  have right : ∀ {ℓ' : List Letter}, points ℓ' = points ℓ → ℓ'.length = ℓ.length ∧ ∀ x ∈ ℓ', 1 ≤ x.2.1.re := fun {ℓ'} h => by
    refine ⟨by simpa [points] using congrArg List.length h, fun x hx => ?_⟩
    have : x.2 ∈ points ℓ := by rw [← h]; exact List.mem_map_of_mem hx
    obtain ⟨y, hy, e⟩ := List.mem_map.mp this
    rw [← e, hℓ y hy]
  have after : ∀ (c d : Bool) (ℓ' : List Letter), points ℓ' = points ℓ → ‖remove c d z (takes ℓ' q)‖ ≤ B := fun c d ℓ' h =>
    hB (((c, d), z) :: ℓ') (by rw [List.length_cons, (right h).1]) fun x hx => (List.mem_cons.mp hx).elim (fun e => by rw [e]; show 1 ≤ z.1.re; linarith) ((right h).2 x)
  have front : ∀ v, Front z (points ℓ) q v → ‖v‖ ≤ 4 * B := fun v ⟨c, d, ℓ', p, e⟩ => by
    rw [e]
    refine (make_norm c d (by linarith) _).trans ?_
    rw [bar]
    linarith [after c d ℓ' p, after c (!d) ℓ' p]
  have first : ∀ v, First z (points ℓ) q v → ‖v‖ ≤ B := fun v ⟨c, d, ℓ', p, e⟩ => by
    rw [e]
    have := hB (ℓ' ++ [((c, d), z)]) (by rw [List.length_append, (right p).1]; rfl) fun x hx => (List.mem_append.mp hx).elim ((right p).2 x) fun h => by rw [List.mem_singleton.mp h]; show 1 ≤ z.1.re; linarith
    rwa [takes_append] at this
  choose r hr er using fun c d => pull_make z4 c d q ℓ hℓ
  choose r' hr' er' using pull_take z4 q ℓ hℓ
  set E := (32 : ℝ) ^ ℓ.length / z.1.re with hE
  have E0 : 0 ≤ E := by positivity
  have R1 : ‖ub r‖ ≤ 2 * (E * (4 * B)) := (parts_norm fun c d => (hr c d).norm (by positivity) front).2.1
  have R2 : ‖bu r'‖ ≤ 2 * (E * B) := (parts_norm fun c d => (hr' c d).norm B0 first).2.2.1
  have e1 : takes ℓ (ub (on (fun c d => create c d z) q)) = ub (on (fun c d => create c d z) (takes ℓ q)) + ub r := by
    show taker ℓ _ = _
    simp only [ub, on, map_add, map_sub, map_smul]
    have er2 : ∀ c d, taker ℓ (create c d z q) = create c d z (takes ℓ q) + r c d := er
    rw [er2, er2, er2, er2]
    module
  have e2 : bu (on (fun c d => remove c d z) (takes ℓ q)) = takes ℓ (bu (on (fun c d => remove c d z) q)) + bu r' := by
    show _ = taker ℓ _ + _
    simp only [bu, on, map_add, map_sub, map_smul, er']
    show _ = (1 / 2 : ℂ) • takes ℓ _ + (1 / 2 : ℂ) • takes ℓ _ + (Complex.I / 2) • takes ℓ _ - (Complex.I / 2) • takes ℓ _ + _
    module
  have m := mixed_le z4 (takes ℓ q) (R := B) fun c d => by rw [bar]; exact after c d ℓ rfl
  rw [bar, e2] at m
  rw [e1]
  have small : E ≤ 32 ^ ℓ.length / √z.1.re := div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr z0) (by rw [Real.sqrt_le_left z0.le]; nlinarith)
  have small' : 1 / √z.1.re ≤ 32 ^ ℓ.length / √z.1.re := div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (Real.sqrt_nonneg _)
  have k1 := mul_le_mul_of_nonneg_right small B0
  have k2 := mul_le_mul_of_nonneg_right small' B0
  calc _ ≤ ‖ub (on (fun c d => create c d z) (takes ℓ q))‖ + ‖ub r‖ := norm_add_le _ _
    _ ≤ ‖takes ℓ (bu (on (fun c d => remove c d z) q))‖ + ‖bu r'‖ + 4 * B / √z.1.re + ‖ub r‖ := by linarith [norm_add_le (takes ℓ (bu (on (fun c d => remove c d z) q))) (bu r')]
    _ ≤ ‖takes ℓ (bu (on (fun c d => remove c d z) q))‖ + 14 * (32 ^ ℓ.length / √z.1.re * B) := by
      have : 4 * B / √z.1.re = 4 * (1 / √z.1.re * B) := by ring
      linarith
    _ = _ := by ring

/-- **It is enough to look at points on one line.** -/
theorem on_line (q : Acts) {X : ℝ} : ∀ (ℓ W : List Letter), (∀ x ∈ ℓ, 1 ≤ x.2.1.re) → (∀ ℓ' : List Letter, ℓ'.length = ℓ.length → (∀ x ∈ ℓ', x.2.1.re = 1) → ‖takes (W ++ ℓ') (state q)‖ ≤ X) → ‖takes (W ++ ℓ) (state q)‖ ≤ X
  | [], _, _, h => h [] rfl (by simp)
  | v :: ℓ, W, l, h => by
    let act : List Letter → Acts → Acts := fun L x => L.foldr (fun u x => Entries.wipe u.1.1 u.1.2 u.2.1 x) x
    have acts : ∀ (L : List Letter) (f : ℂ → Acts), Meek.Tied {y | 1 / 2 ≤ y.re} f → Meek.Tied {y | 1 / 2 ≤ y.re} fun ζ => act L (f ζ) := fun L f hf => by
      induction L with
      | nil => exact hf
      | cons u L ih' => exact ih'.wipe (y := fun _ => u.2.1) (differentiableOn_const _) (fun _ _ => u.2.2.le) u.1.1 u.1.2
    have drop : ∀ (L : List Letter) (x : Acts), takes L (state x) = state (act L x) := fun L x => by
      induction L with
      | nil => rfl
      | cons u L ih' => rw [takes_cons, ih']; rfl
    let f : ℂ → Acts := fun ζ => act W (Entries.wipe v.1.1 v.1.2 ζ (act ℓ q))
    have t : Meek.Tied {y | 1 / 2 ≤ y.re} f := acts W _ ((acts ℓ _ (Meek.Tied.const q)).wipe differentiableOn_id (fun ζ h => h) v.1.1 v.1.2)
    have know : ∀ y : Right, takes (W ++ (v.1, y) :: ℓ) (state q) = state (f y.1) := fun y => by
      rw [takes_append, takes_cons, drop]
      exact drop W _
    rw [show v = (v.1, v.2) from rfl, know, ← into.norm_map]
    refine tied_line t le_rfl (fun y hy => ?_) v.2.1 (l v List.mem_cons_self)
    let Y : Right := ⟨y, by rw [hy]; norm_num⟩
    have k := know Y
    rw [into.norm_map, show f y = f Y.1 from rfl, ← k, show W ++ (v.1, Y) :: ℓ = (W ++ [(v.1, Y)]) ++ ℓ by simp]
    refine on_line q ℓ (W ++ [(v.1, Y)]) (fun x hx => l x (List.mem_cons_of_mem _ hx)) fun U hU s => ?_
    rw [show (W ++ [(v.1, Y)]) ++ U = W ++ (v.1, Y) :: U by simp]
    exact h ((v.1, Y) :: U) (by rw [List.length_cons, List.length_cons, hU]) fun x hx => (List.mem_cons.mp hx).elim (fun e => by rw [e]; exact hy) (s x)

section numbers
variable {a : Right} {y : ℂ}

theorem spot_re (a : Right) (N : ℕ) : (spot a N).1.re = a.1.re + 2 * N := by simp [spot]

theorem spot_im (a : Right) (N : ℕ) : (spot a N).1.im = a.1.im := by simp [spot]

/-- The first number stays bounded, if the number of waves is at most a multiple of their distance. -/
theorem gain_le (ha : 0 < a.1.re) (hy : 1 ≤ y.re) (N : ℕ) : ‖gain a y N‖ ≤ (1 + 1 / a.1.re) ^ N := by
  induction N with
  | zero => simp [gain]
  | succ N ih =>
    rw [gain, norm_mul, pow_succ, mul_comm]
    refine mul_le_mul ih ?_ (norm_nonneg _) (by positivity)
    have far : a.1.re ≤ ‖y + (spot a N).1 - 1‖ := le_trans (by rw [Complex.sub_re, Complex.add_re, Complex.one_re, spot_re]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (Complex.re_le_norm _)
    have n : y + (spot a N).1 - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [show (y + (spot a N).1) / (y + (spot a N).1 - 1) = 1 + 1 / (y + (spot a N).1 - 1) by field_simp; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, norm_one]
    linarith [one_div_le_one_div_of_le ha far]

theorem gain_bound {ν : ℝ} (ha : 0 < a.1.re) (hy : 1 ≤ y.re) {N : ℕ} (hN : (N : ℝ) ≤ ν * a.1.re) : ‖gain a y N‖ ≤ Real.exp ν := by
  refine (gain_le ha hy N).trans ?_
  calc (1 + 1 / a.1.re) ^ N ≤ Real.exp (1 / a.1.re) ^ N := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / a.1.re)]) N
    _ = Real.exp (N * (1 / a.1.re)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [mul_one_div, div_le_iff₀ ha]; exact hN)

/-- The second number is at most one. -/
theorem loss_le (ha : 0 < a.1.re) (hy : 1 ≤ y.re) (N : ℕ) : ‖loss a y N‖ ≤ 1 := by
  induction N with
  | zero => simp [loss]
  | succ N ih =>
    rw [loss, norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) ih
    have s0 : 0 < (y + (spot a N).1).re := by rw [Complex.add_re, spot_re]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    set s := y + (spot a N).1
    have p : 0 < ‖s + 1‖ := lt_of_lt_of_le (by rw [Complex.add_re, Complex.one_re]; linarith) (Complex.re_le_norm (s + 1))
    rw [norm_div, div_le_one p, Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    nlinarith

/-- For real points the numbers are real. -/
theorem gain_real (ha : a.1.im = 0) {x : ℝ} (hx : 1 ≤ x) (N : ℕ) : ∃ g : ℝ, 1 ≤ g ∧ gain a (x : ℂ) N = g := by
  induction N with
  | zero => exact ⟨1, le_rfl, by simp [gain]⟩
  | succ N ih =>
    obtain ⟨g, h1, h2⟩ := ih
    have a0 := a.2
    have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e : (spot a N).1 = ((a.1.re + 2 * N : ℝ) : ℂ) := Complex.ext (by rw [spot_re, Complex.ofReal_re]) (by rw [spot_im, ha, Complex.ofReal_im])
    refine ⟨(x + (a.1.re + 2 * N)) / (x + (a.1.re + 2 * N) - 1) * g, ?_, by rw [gain, h2, e]; push_cast; ring⟩
    have : 1 ≤ (x + (a.1.re + 2 * N)) / (x + (a.1.re + 2 * N) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith

theorem loss_real (ha : a.1.im = 0) {x ν : ℝ} (hx : 1 ≤ x) {N : ℕ} (hN : (N : ℝ) ≤ ν * a.1.re) (ν0 : 0 ≤ ν) : ∃ l : ℝ, 1 / (1 + 2 * ν) ≤ l ∧ l ≤ 1 ∧ loss a (x : ℂ) N = l := by
  have a0 := a.2
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e : (spot a N).1 = ((a.1.re + 2 * N : ℝ) : ℂ) := Complex.ext (by rw [spot_re, Complex.ofReal_re]) (by rw [spot_im, ha, Complex.ofReal_im])
  obtain ⟨g, g1, hg⟩ := gain_real ha hx N
  have h := loss_gain a (x : ℂ) N (right_away a ⟨(x : ℂ), by rw [Complex.ofReal_re]; linarith⟩ N)
  have d : 0 < x + (a.1.re + 2 * N) - 1 := by linarith
  have d' : (((x + (a.1.re + 2 * N) - 1 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d.ne'
  have v : loss a (x : ℂ) N = ((g * (x + a.1.re - 1) / (x + (a.1.re + 2 * N) - 1) : ℝ) : ℂ) := by
    rw [hg, e] at h
    push_cast at h d' ⊢
    rw [eq_div_iff d']
    linear_combination h
  refine ⟨_, ?_, ?_, v⟩
  · rw [div_le_div_iff₀ (by linarith) d]
    have : (a.1.re + 2 * N) ≤ (1 + 2 * ν) * a.1.re := by linarith
    have : 0 ≤ ν * (x - 1) := mul_nonneg ν0 (by linarith)
    have : 0 ≤ (g - 1) * ((x + a.1.re - 1) * (1 + 2 * ν)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    nlinarith
  · have := loss_le (a := a) (y := (x : ℂ)) (by linarith) (by rw [Complex.ofReal_re]; exact hx) N
    rw [v, Complex.norm_real] at this
    exact (le_abs_self _).trans this

end numbers

/-- **The length of the row with one more wave.** -/
theorem row_sq (a : Right) (N : ℕ) : ((‖turning a (N + 1)‖ ^ 2 : ℝ) : ℂ) = turn a (spot a N).bar.1 (N + 1) * conj (loss a (spot a N).bar.1 N) * ((‖turning a N‖ ^ 2 : ℝ) : ℂ) := by
  have K := turning_known a (spot a N).bar
  rw [sq_inner, show turning a (N + 1) = uu (on (fun c d => create c d (spot a N)) (turning a N)) from rfl, adjoint_uu, ← show turning a (N + 1) = uu (on (fun c d => create c d (spot a N)) (turning a N)) from rfl,
    (K (N + 1)).turn, inner_smul_right, show mixed a (N + 1) = ub (on (fun c d => create c d (spot a N)) (turning a N)) from rfl, ← inner_conj_symm, adjoint_ub, (K N).less, inner_smul_right, map_mul, ← sq_inner, Complex.conj_ofReal]
  ring

/-- One operator on the row, in the old directions. -/
theorem one_on (a y : Right) (N : ℕ) (c d : Bool) : ∃ m k : ℂ, ‖m‖ ≤ ‖gain a y.1 N‖ + ‖loss a y.1 N‖ ∧ ‖k‖ ≤ ‖turn a y.1 N‖ ∧ remove c d y (turning a N) = m • turning a N + k • mixed a N := by
  have K := turning_known a y N
  have h := back_parts (on (fun c d => remove c d y) (turning a N)) c d
  rw [K.none, K.more, K.less, K.turn] at h
  have hI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have g0 := norm_nonneg (gain a y.1 N)
  have l0 := norm_nonneg (loss a y.1 N)
  have t0 := norm_nonneg (turn a y.1 N)
  have half : ∀ {k u : ℂ}, ‖k‖ = 1 / 2 → ‖k * u‖ = ‖u‖ / 2 := fun {k u} hk => by rw [norm_mul, hk]; ring
  have p := norm_add_le (gain a y.1 N) (loss a y.1 N)
  have q := norm_sub_le (gain a y.1 N) (loss a y.1 N)
  have q' := norm_sub_le (loss a y.1 N) (gain a y.1 N)
  cases c <;> cases d
  · exact ⟨1 / 2 * (gain a y.1 N + loss a y.1 N), 1 / 2 * turn a y.1 N, by rw [half h2]; linarith, by rw [half h2]; linarith, h.trans (by module)⟩
  · exact ⟨Complex.I / 2 * (gain a y.1 N - loss a y.1 N), Complex.I / 2 * turn a y.1 N, by rw [half hI]; linarith, by rw [half hI]; linarith, h.trans (by module)⟩
  · exact ⟨Complex.I / 2 * (loss a y.1 N - gain a y.1 N), Complex.I / 2 * turn a y.1 N, by rw [half hI]; linarith, by rw [half hI]; linarith, h.trans (by module)⟩
  · exact ⟨1 / 2 * (gain a y.1 N + loss a y.1 N), 1 / 2 * -turn a y.1 N, by rw [half h2]; linarith, by rw [half h2, norm_neg]; linarith, h.trans (by module)⟩

/-- The row with one wave less, compared with the row. -/
theorem turn_short {a : Right} (ha : a.1.im = 0) (a4 : 4 ≤ a.1.re) {ν : ℝ} (ν0 : 0 ≤ ν) {y : ℂ} (hy : 1 ≤ y.re) {N : ℕ} (hN : ((N + 1 : ℕ) : ℝ) ≤ ν * a.1.re) :
    ‖turn a y (N + 1)‖ * ‖turning a N‖ ≤ 3 * (1 + 2 * ν) * Real.exp ν * ‖turning a (N + 1)‖ := by
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN' : (N : ℝ) + 1 ≤ ν * a.1.re := by exact_mod_cast hN
  set x := (spot a N).1.re with hx
  have x1 : x = a.1.re + 2 * N := spot_re a N
  have ex : (spot a N).1 = (x : ℂ) := Complex.ext (by rw [Complex.ofReal_re]) (by rw [spot_im, ha, Complex.ofReal_im])
  have ex' : (spot a N).bar.1 = (x : ℂ) := by rw [show (spot a N).bar.1 = conj (spot a N).1 from rfl, ex, Complex.conj_ofReal]
  have x4 : 4 ≤ x := by linarith
  obtain ⟨g, g1, hg⟩ := gain_real ha (x := x) (by linarith) (N + 1)
  obtain ⟨l, l1, l2, hl⟩ := loss_real ha (x := x) (by linarith) (N := N) (ν := ν) (by linarith) ν0
  have sq := row_sq a N
  rw [ex', hl, Evenly.turn, hg, Complex.conj_ofReal, spot_next, ex] at sq
  have sq' : ‖turning a (N + 1)‖ ^ 2 = 2 * (N + 1) * g / (2 * x + 1) * l * ‖turning a N‖ ^ 2 := by
    have : ((‖turning a (N + 1)‖ ^ 2 : ℝ) : ℂ) = ((2 * (N + 1) * g / (2 * x + 1) * l * ‖turning a N‖ ^ 2 : ℝ) : ℂ) := by
      rw [sq]
      push_cast
      ring
    exact_mod_cast this
  have w0 : 0 < 1 + 2 * ν := by linarith
  have low : 2 * (N + 1) / ((2 * x + 1) * (1 + 2 * ν)) * ‖turning a N‖ ^ 2 ≤ ‖turning a (N + 1)‖ ^ 2 := by
    rw [sq']
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc 2 * ((N : ℝ) + 1) / ((2 * x + 1) * (1 + 2 * ν)) = 2 * (N + 1) * 1 / (2 * x + 1) * (1 / (1 + 2 * ν)) := by field_simp
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g1 (by positivity)) (by linarith)) l1 (by positivity) (by positivity)
  have top : ‖turn a y (N + 1)‖ ≤ 2 * (N + 1) * Real.exp ν / x := by
    rw [Evenly.turn, norm_div, norm_mul]
    have c : ‖(2 * ((N + 1 : ℕ) : ℂ))‖ = 2 * (N + 1) := by rw [norm_mul, Complex.norm_natCast]; push_cast; simp
    rw [c]
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (gain_bound (by linarith) hy hN) (by positivity)) (by linarith) ?_
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.sub_re, Complex.add_re, Complex.one_re, spot_next, Complex.add_re, ← hx, Complex.re_ofNat]
    linarith
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have e1 : (‖turn a y (N + 1)‖ * ‖turning a N‖) ^ 2 ≤ (2 * (N + 1) * Real.exp ν / x) ^ 2 * ‖turning a N‖ ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) top 2) (sq_nonneg _)
  have e2 : (2 * ((N : ℝ) + 1) * Real.exp ν / x) ^ 2 * ‖turning a N‖ ^ 2 = (2 * (N + 1) * Real.exp ν ^ 2 * (2 * x + 1) * (1 + 2 * ν) / x ^ 2) * (2 * (N + 1) / ((2 * x + 1) * (1 + 2 * ν)) * ‖turning a N‖ ^ 2) := by
    field_simp
  rw [mul_pow (3 * (1 + 2 * ν) * Real.exp ν)]
  refine e1.trans (e2.le.trans (mul_le_mul ?_ low (by positivity) (sq_nonneg _)))
  rw [div_le_iff₀ (by positivity)]
  have νx : (N : ℝ) + 1 ≤ ν * x := by rw [x1]; nlinarith
  have k1 : ((N : ℝ) + 1) * (2 * x + 1) ≤ ν * x * (3 * x) := mul_le_mul νx (by linarith) (by linarith) (by positivity)
  have p : 0 ≤ 2 * Real.exp ν ^ 2 * (1 + 2 * ν) := by positivity
  have k2 := mul_le_mul_of_nonneg_left k1 p
  have k3 : 0 ≤ Real.exp ν ^ 2 * (1 + 2 * ν) * x ^ 2 * (9 + 12 * ν) := by positivity
  nlinarith

/-- **Every word of operators is bounded on the row**, with one constant for all rows whose number of waves is at most `ν` times their distance. -/
theorem held {ν : ℝ} (ν0 : 0 ≤ ν) (n : ℕ) : ∃ K G : ℝ, 1 ≤ K ∧ 4 ≤ G ∧ ∀ a : Right, a.1.im = 0 → G ≤ a.1.re → ∀ N : ℕ, (N : ℝ) ≤ ν * a.1.re → ∀ ℓ : List Letter, ℓ.length = n → (∀ x ∈ ℓ, 1 ≤ x.2.1.re) →
    ‖takes ℓ (turning a N)‖ ≤ K * ‖turning a N‖ := by
  induction n with
  | zero =>
    refine ⟨1, 4, le_rfl, le_rfl, fun a _ _ N _ ℓ h _ => ?_⟩
    rw [List.length_eq_zero_iff.mp h, one_mul]
    exact le_rfl
  | succ n ih =>
    obtain ⟨K, G, K1, G4, h⟩ := ih
    set M := Real.exp ν + 1 with hM
    set K' := 3 * (1 + 2 * ν) * Real.exp ν with hK'
    have M1 : 1 ≤ M := by have := Real.exp_pos ν; linarith
    have K'0 : 0 ≤ K' := by positivity
    set P : ℝ := 14 * 32 ^ n with hP
    have P0 : 0 ≤ P := by positivity
    set X := 2 * (M * K + K' * K) with hX
    have MK : 1 ≤ M * K := by nlinarith
    have K'K : 0 ≤ K' * K := by positivity
    have X1 : 1 ≤ X := by linarith
    refine ⟨X, max G ((2 * K' * P) ^ 2), X1, le_max_of_le_left G4, fun a ha hG N => ?_⟩
    have aG : G ≤ a.1.re := (le_max_left _ _).trans hG
    have a4 : 4 ≤ a.1.re := G4.trans aG
    have a0 : 0 < a.1.re := by linarith
    induction N with
    | zero =>
      intro hN ℓ hℓ right
      obtain ⟨ℓ', x, rfl⟩ : ∃ ℓ' x, ℓ = ℓ' ++ [x] := ⟨ℓ.dropLast, ℓ.getLast (by rintro rfl; simp at hℓ), (List.dropLast_append_getLast _).symm⟩
      obtain ⟨m, k, hm, -, e⟩ := one_on a x.2 0 x.1.1 x.1.2
      have m' : ‖m‖ ≤ M := by
        refine hm.trans ?_
        have := Real.add_one_le_exp ν
        simp only [gain, loss, norm_one]
        linarith
      rw [takes_append, show takes [x] (turning a 0) = remove x.1.1 x.1.2 x.2 (turning a 0) from rfl, e, show mixed a 0 = 0 from rfl, smul_zero, add_zero, takes_smul, norm_smul]
      have b := h a ha aG 0 hN ℓ' (by simpa using hℓ) fun x hx => right x (by simp [hx])
      calc _ ≤ M * (K * ‖turning a 0‖) := mul_le_mul m' b (norm_nonneg _) (by linarith)
        _ ≤ X * ‖turning a 0‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    | succ N iN =>
      intro hN ℓ hℓ right
      have hN' : (N : ℝ) ≤ ν * a.1.re := le_trans (by push_cast; linarith) hN
      have B := iN hN'
      obtain ⟨x, v, -, -, hs, -⟩ := known_on a (N + 1)
      rw [hs]
      refine on_line x ℓ [] right fun ℓ' len line => ?_
      rw [← hs, List.nil_append]
      obtain ⟨ℓ₀, x, rfl⟩ : ∃ ℓ₀ x, ℓ' = ℓ₀ ++ [x] := ⟨ℓ'.dropLast, ℓ'.getLast (by rintro rfl; rw [hℓ] at len; simp at len), (List.dropLast_append_getLast _).symm⟩
      have len₀ : ℓ₀.length = n := by simpa [hℓ] using len
      have line₀ : ∀ x ∈ ℓ₀, x.2.1.re = 1 := fun x hx => line x (by simp [hx])
      have hx : x.2.1.re = 1 := line x (by simp)
      obtain ⟨m, k, hm, hk, e⟩ := one_on a x.2 (N + 1) x.1.1 x.1.2
      have m' : ‖m‖ ≤ M := hm.trans (add_le_add (gain_bound a0 hx.ge hN) (loss_le a0 hx.ge _))
      have z4 : 4 ≤ (spot a N).1.re := by rw [spot_re]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have zi : (spot a N).1.im = 0 := by rw [spot_im, ha]
      have pull := pull_mixed zi z4 (turning a N) (B := X * ‖turning a N‖) ℓ₀ line₀ fun ℓ'' l'' r'' => B ℓ'' (by rw [l'', len₀]) r''
      rw [(turning_known a (spot a N) N).less, takes_smul, norm_smul, len₀, ← hP] at pull
      have b := h a ha aG N hN' ℓ₀ len₀ fun x hx => (line₀ x hx).ge
      have l1 := loss_le (a := a) (y := (spot a N).1) a0 (by linarith) N
      have s0 : 0 < √(spot a N).1.re := Real.sqrt_pos.mpr (by linarith)
      have root : 2 * K' * P ≤ √(spot a N).1.re := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [spot_re]
        linarith [(le_max_right G ((2 * K' * P) ^ 2)).trans hG, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have small : K' * (P / √(spot a N).1.re) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ s0]
        linarith
      have short := turn_short ha a4 ν0 hx.ge hN
      have b' : ‖takes ℓ₀ (mixed a (N + 1))‖ ≤ (K + P / √(spot a N).1.re * X) * ‖turning a N‖ := by
        refine pull.trans ?_
        have : ‖loss a (spot a N).1 N‖ * ‖takes ℓ₀ (turning a N)‖ ≤ 1 * (K * ‖turning a N‖) := mul_le_mul l1 b (norm_nonneg _) zero_le_one
        linarith
      have b'' := h a ha aG (N + 1) hN ℓ₀ len₀ fun x hx => (line₀ x hx).ge
      rw [takes_append, show takes [x] (turning a (N + 1)) = remove x.1.1 x.1.2 x.2 (turning a (N + 1)) from rfl, e, takes_add, takes_smul, takes_smul]
      have q0 : 0 ≤ K + P / √(spot a N).1.re * X := by positivity
      calc _ ≤ ‖m‖ * ‖takes ℓ₀ (turning a (N + 1))‖ + ‖k‖ * ‖takes ℓ₀ (mixed a (N + 1))‖ := (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
        _ ≤ M * (K * ‖turning a (N + 1)‖) + ‖turn a x.2.1 (N + 1)‖ * ((K + P / √(spot a N).1.re * X) * ‖turning a N‖) := add_le_add (mul_le_mul m' b'' (norm_nonneg _) (by linarith)) (mul_le_mul hk b' (norm_nonneg _) (norm_nonneg _))
        _ = M * (K * ‖turning a (N + 1)‖) + (K + P / √(spot a N).1.re * X) * (‖turn a x.2.1 (N + 1)‖ * ‖turning a N‖) := by ring
        _ ≤ M * (K * ‖turning a (N + 1)‖) + (K + P / √(spot a N).1.re * X) * (K' * ‖turning a (N + 1)‖) := by gcongr
        _ = (M * K + K' * K + K' * (P / √(spot a N).1.re) * X) * ‖turning a (N + 1)‖ := by ring
        _ ≤ X * ‖turning a (N + 1)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have := mul_le_mul_of_nonneg_right small (by linarith : 0 ≤ X)
          linarith

#print axioms conj_half
#print axioms conj_turn
#print axioms adjoint_uu
#print axioms adjoint_ub
#print axioms adjoint_bu
#print axioms adjoint_bb
#print axioms parts_norm
#print axioms mixed_sq
#print axioms mixed_le
#print axioms pull_mixed
#print axioms on_line
#print axioms spot_re
#print axioms spot_im
#print axioms gain_le
#print axioms gain_bound
#print axioms loss_le
#print axioms gain_real
#print axioms loss_real
#print axioms row_sq
#print axioms one_on
#print axioms turn_short
#print axioms held
end Held
