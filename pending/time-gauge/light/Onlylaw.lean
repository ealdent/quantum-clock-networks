import Lawsteps

/- **Only one law fits a state without time**, up to a common unit. `Lawsteps` gave an inequality for each test. The state itself and the states with one quantum less or more in a wave have different energies of the light, so they are nearly independent (`overlap`), and every number in the inequality must be small by itself (`numbers`). If all of them are zero, the other law is a multiple of the true one (`only`). The laws with numbers of the size one form a closed and bounded set, which turns this into one bound for all of them (`far`). The result is `one_law`. -/
namespace Onlylaw
open Filter Topology ContinuousLinearMap Fieldrules Threeways Lawsteps
open scoped InnerProductSpace ComplexConjugate

section algebra
variable {κ : Type*}

/-- What is not across something is a multiple of it. -/
theorem along {u w : Fin 3 → ℝ} (u0 : u ≠ 0) (h : cross u w = 0) : ∃ t : ℝ, w = fun i => t * u i := by
  have n0 : 0 < dot u u := by
    by_contra no
    rw [dot] at no
    refine u0 (three ?_ ?_ ?_) <;> · show _ = (0 : ℝ); nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]
  have a : u 1 * w 2 - u 2 * w 1 = 0 := congrFun h 0
  have b : u 2 * w 0 - u 0 * w 2 = 0 := congrFun h 1
  have c : u 0 * w 1 - u 1 * w 0 = 0 := congrFun h 2
  refine ⟨dot u w / dot u u, three ?_ ?_ ?_⟩ <;> · rw [div_mul_eq_mul_div, eq_div_iff n0.ne', dot, dot]; first | linear_combination u 2 * b - u 1 * c | linear_combination u 0 * c - u 2 * a | linear_combination u 1 * a - u 0 * b

/-- **The numbers leave only one law.** `η` is the energy of the atom and `δ` the quantity that acts on the light. If the numbers `γ`, `μ` and `D` of another law pass all tests, they are `t` times those of the true one. -/
theorem only {f ρ γ : κ → ℝ} {η δ μ : Fin 3 → ℝ} {D : κ → Fin 3 → ℝ} (f0 : ∀ k, f k ≠ 0) (apart : cross η δ ≠ 0)
    (h : ∀ u, (∀ k, dot u (cross δ (D k)) = 0) → dot u (cross η μ) = 0 ∧ ∀ k, dot u δ * γ k = f k * dot u (D k) ∧ ρ k * dot u (cross δ μ) + dot u (cross η (D k)) = 0) :
    ∃ t : ℝ, μ = (fun i => t * η i) ∧ ∀ k, γ k = t * (f k * ρ k) ∧ D k = fun i => t * (ρ k * δ i) := by
  have η0 : η ≠ 0 := fun e => apart (by rw [e]; exact three (by simp [cross_0]) (by simp [cross_1]) (by simp [cross_2]))
  have h1 := h δ fun k => by simp only [dot, cross_0, cross_1, cross_2]; ring
  have plane : ∀ k, dot δ (cross η (D k)) = 0 := fun k => by
    have a := (h1.2 k).2
    have b : dot δ (cross δ μ) = 0 := by simp only [dot, cross_0, cross_1, cross_2]; ring
    rwa [b, mul_zero, zero_add] at a
  have h2 := h η fun k => by
    have := plane k
    simp only [dot, cross_0, cross_1, cross_2] at this ⊢
    linarith
  have same : ∀ k, (fun i => γ k * δ i - f k * D k i) = 0 := fun k => by
    refine none_left apart ?_ ?_ ?_
    · have := (h2.2 k).1
      simp only [dot] at this ⊢
      linarith
    · have := (h1.2 k).1
      simp only [dot] at this ⊢
      linarith
    · have := plane k
      simp only [dot, cross_0, cross_1, cross_2] at this ⊢
      linear_combination f k * this
  have D_ : ∀ k i, D k i = γ k / f k * δ i := fun k i => by
    have := congrFun (same k) i
    have e : γ k * δ i - f k * D k i = 0 := this
    have := f0 k
    field_simp
    linarith
  have all : ∀ u, _ := fun u => h u fun k => by
    simp only [dot, cross_0, cross_1, cross_2, D_]
    ring
  obtain ⟨t, ht⟩ := along η0 (none_any fun u => (all u).1)
  have γ_ : ∀ k, γ k / f k = t * ρ k := fun k => by
    have z : (fun i => (γ k / f k - t * ρ k) * cross η δ i) = 0 := none_any fun u => by
      have := ((all u).2 k).2
      rw [ht] at this
      simp only [dot, cross_0, cross_1, cross_2, D_] at this ⊢
      linear_combination this
    by_contra no
    exact apart (funext fun i => (mul_eq_zero.mp (congrFun z i)).resolve_left (sub_ne_zero.mpr no))
  refine ⟨t, ht, fun k => ⟨?_, funext fun i => by rw [D_, γ_]; ring⟩⟩
  have := γ_ k
  rw [div_eq_iff (f0 k)] at this
  linarith

end algebra

variable {κ W V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {G : Rules κ W V} {S : Ways W} {f ρ : κ → ℝ} {η δ : Fin 3 → ℝ} {K m : ℝ}

/-- The three kinds of tests: the state itself, and the state with one quantum less or more in a wave. -/
def less (l : ℝ) : Option (κ × Bool) → κ → ℝ
  | none => 0
  | some (k, false) => lone k l
  | some (_, true) => 0

def more (l : ℝ) : Option (κ × Bool) → κ → ℝ
  | none => 0
  | some (_, false) => 0
  | some (k, true) => lone k l

def bare : Option (κ × Bool) → ℝ
  | none => 1
  | some _ => 0

omit [Fintype κ] in
theorem less_le {l : ℝ} (l0 : 0 ≤ l) : ∀ (x : Option (κ × Bool)) k, |less l x k| ≤ l
  | none, _ => by simpa [less] using l0
  | some (k, false), i => lone_le k l0 i
  | some (_, true), _ => by simpa [less] using l0

omit [Fintype κ] in
theorem more_le {l : ℝ} (l0 : 0 ≤ l) : ∀ (x : Option (κ × Bool)) k, |more l x k| ≤ l
  | none, _ => by simpa [more] using l0
  | some (_, false), _ => by simpa [more] using l0
  | some (k, true), i => lone_le k l0 i

omit [Fintype κ] [DecidableEq κ] in
theorem bare_le : ∀ x : Option (κ × Bool), |bare x| ≤ 1
  | none => by simp [bare]
  | some _ => by simp [bare]

/-- The tested states. -/
noncomputable def vec (s : Lit G S f ρ η δ K m) (x : Option (κ × Bool)) : V := lin G (less s.l x) (more s.l x) (bare x) s.Φ

theorem vec_none (s : Lit G S f ρ η δ K m) : vec s none = s.Φ := by
  rw [vec, lin_at]
  show wave G 0 0 s.Φ + ((1 : ℝ) : ℂ) • s.Φ = s.Φ
  rw [wave_at]
  simp

theorem vec_less (s : Lit G S f ρ η δ K m) (k : κ) : vec s (some (k, false)) = (s.l : ℂ) • G.out k s.Φ := by
  have := wave_lone (G := G) k 1 0 s.l s.Φ
  rw [vec, lin_at]
  show wave G (lone k s.l) 0 s.Φ + ((0 : ℝ) : ℂ) • s.Φ = _
  rw [show (fun i => 1 * lone k s.l i) = lone k s.l from funext fun i => one_mul _, show (fun i => 0 * lone k s.l i) = 0 from funext fun i => zero_mul _] at this
  rw [this]
  simp

theorem vec_more (s : Lit G S f ρ η δ K m) (k : κ) : vec s (some (k, true)) = (s.l : ℂ) • G.into k s.Φ := by
  have := wave_lone (G := G) k 0 1 s.l s.Φ
  rw [vec, lin_at]
  show wave G 0 (lone k s.l) s.Φ + ((0 : ℝ) : ℂ) • s.Φ = _
  rw [show (fun i => 1 * lone k s.l i) = lone k s.l from funext fun i => one_mul _, show (fun i => 0 * lone k s.l i) = 0 from funext fun i => zero_mul _] at this
  rw [this]
  simp

/-- The energy that the light has more in a tested state. -/
def val (f : κ → ℝ) : Option (κ × Bool) → ℝ
  | none => 0
  | some (k, false) => -f k
  | some (k, true) => f k

omit [Fintype κ] [DecidableEq κ] in
theorem val_apart (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) : ∀ {x y : Option (κ × Bool)}, x ≠ y → val f x ≠ val f y
  | none, none, h => absurd rfl h
  | none, some (k, false), _ => by have := pos k; simp only [val]; intro e; linarith
  | none, some (k, true), _ => by have := pos k; simp only [val]; intro e; linarith
  | some (k, false), none, _ => by have := pos k; simp only [val]; intro e; linarith
  | some (k, true), none, _ => by have := pos k; simp only [val]; intro e; linarith
  | some (k, false), some (i, true), _ => by have := pos k; have := pos i; simp only [val]; intro e; linarith
  | some (k, true), some (i, false), _ => by have := pos k; have := pos i; simp only [val]; intro e; linarith
  | some (k, false), some (i, false), h => by
    simp only [val]
    exact fun e => diff k i (fun e' => h (by rw [e'])) (by linarith)
  | some (k, true), some (i, true), h => by
    simp only [val]
    exact fun e => diff k i (fun e' => h (by rw [e'])) e

/-- The energy acts on a tested state nearly as on a state of its own. -/
theorem whole_vec (M : More G) : ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (s : Lit G S f ρ η δ K m) (x : Option (κ × Bool)), ‖whole G f (S.mix η) (S.mix δ) (fun k => s.l * ρ k) s.E (vec s x) - (val f x : ℂ) • vec s x‖ ≤ Z * s.l := by
  set R := ∑ k, |ρ k|
  have R0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR : ∀ k, |ρ k| ≤ R := fun k => Finset.single_le_sum (f := fun k => |ρ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  refine ⟨R * ‖S.mix δ‖, by positivity, fun s x => ?_⟩
  have l0 := s.l0.le
  have zero := s.solves
  have out_ : ∀ k, whole G f (S.mix η) (S.mix δ) (fun k => s.l * ρ k) s.E (G.out k s.Φ) = -(f k : ℂ) • G.out k s.Φ - ((s.l * ρ k : ℝ) : ℂ) • G.on (S.mix δ) s.Φ := fun k => by
    rw [whole_out, zero, map_zero, zero_sub, neg_smul]
  have on0 : ∀ (B : W →L[ℂ] W) v, G.on (B * 1 - 1 * B) v = 0 := fun B v => by rw [mul_one, one_mul, G.on_sub, sub_self]
  have into_ : ∀ k, whole G f (S.mix η) (S.mix δ) (fun k => s.l * ρ k) s.E (G.into k s.Φ) = (f k : ℂ) • G.into k s.Φ + ((s.l * ρ k : ℝ) : ℂ) • G.on (S.mix δ) s.Φ := fun k => by
    have w := whole_on_wave (G := G) (f := f) (h := S.mix η) (d := S.mix δ) (r := fun k => s.l * ρ k) (E := s.E) 1 0 (lone k 1) s.Φ
    have e1 := wave_lone (G := G) k 0 1 1 s.Φ
    have e2 := wave_lone (G := G) k 0 (f k) 1 s.Φ
    have f2 : (fun i => f i * lone k 1 i) = fun i => f k * lone k 1 i := funext fun i => by
      unfold lone
      split
      · rename_i h; rw [h]
      · simp
    have s1 : ∑ i, (s.l * ρ i * lone k 1 i - s.l * ρ i * (0 : κ → ℝ) i) = s.l * ρ k := by simp [lone]
    simp only [zero_mul, one_mul, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one, one_smul] at e1 e2
    have e1' : wave G 0 (lone k 1) s.Φ = G.into k s.Φ := e1
    have e2' : wave G (fun i => -f i * (0 : κ → ℝ) i) (fun i => f i * lone k 1 i) s.Φ = (f k : ℂ) • G.into k s.Φ := by
      rw [f2, ← e2]
      congr 2
      funext i
      simp
    rw [zero, map_zero, map_zero, zero_add, on0, on0, zero_add, add_zero, s1, e1', M.unit, M.unit, e2', one_mul] at w
    exact w
  have size : ∀ k, ‖(s.l : ℂ) • ((s.l * ρ k : ℝ) : ℂ) • G.on (S.mix δ) s.Φ‖ ≤ R * ‖S.mix δ‖ * s.l := fun k => by
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg l0, Real.norm_eq_abs, abs_mul, abs_of_nonneg l0]
    have a := (G.on_le (S.mix δ) s.Φ).trans (by rw [s.one, mul_one])
    have b : s.l * |ρ k| ≤ 1 * R := mul_le_mul s.l1 (hR k) (abs_nonneg _) zero_le_one
    have c := mul_le_mul b a (norm_nonneg _) (by positivity)
    have d := mul_le_mul_of_nonneg_left c l0
    linarith
  exact match x with
  | none => by
    rw [vec_none, zero]
    simp only [val, Complex.ofReal_zero, zero_smul, sub_zero, norm_zero]
    positivity
  | some (k, false) => by
    rw [vec_less, map_smul, out_]
    simp only [val]
    rw [show (s.l : ℂ) • (-(f k : ℂ) • G.out k s.Φ - ((s.l * ρ k : ℝ) : ℂ) • G.on (S.mix δ) s.Φ) - ((-f k : ℝ) : ℂ) • (s.l : ℂ) • G.out k s.Φ = -((s.l : ℂ) • ((s.l * ρ k : ℝ) : ℂ) • G.on (S.mix δ) s.Φ) by push_cast; module, norm_neg]
    exact size k
  | some (k, true) => by
    rw [vec_more, map_smul, into_]
    simp only [val]
    rw [show (s.l : ℂ) • ((f k : ℂ) • G.into k s.Φ + ((s.l * ρ k : ℝ) : ℂ) • G.on (S.mix δ) s.Φ) - (f k : ℂ) • (s.l : ℂ) • G.into k s.Φ = (s.l : ℂ) • ((s.l * ρ k : ℝ) : ℂ) • G.on (S.mix δ) s.Φ by module]
    exact size k

theorem vec_le (K0 : 0 ≤ K) (s : Lit G S f ρ η δ K m) : ∀ x, ‖vec s x‖ ≤ 1 + K
  | none => by rw [vec_none, s.one]; linarith
  | some (k, false) => by
    rw [vec_less, norm_smul, Complex.norm_real, Real.norm_of_nonneg s.l0.le]
    linarith [s.few k]
  | some (k, true) => by
    rw [vec_more, norm_smul, Complex.norm_real, Real.norm_of_nonneg s.l0.le]
    linarith [s.few' k]

theorem vec_low (s : Lit G S f ρ η δ K m) : ∀ x, min 1 m ≤ ‖vec s x‖
  | none => by rw [vec_none, s.one]; exact min_le_left _ _
  | some (k, false) => by
    rw [vec_less, norm_smul, Complex.norm_real, Real.norm_of_nonneg s.l0.le]
    exact (min_le_right _ _).trans (s.low k)
  | some (k, true) => by
    rw [vec_more, norm_smul, Complex.norm_real, Real.norm_of_nonneg s.l0.le]
    exact (min_le_right _ _).trans (s.low' k)

/-- **The tested states are nearly independent**, since the light has different energies in them. -/
theorem overlap (M : More G) (K0 : 0 ≤ K) (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Lit G S f ρ η δ K m) (x y : Option (κ × Bool)), x ≠ y → ‖⟪vec s x, vec s y⟫_ℂ‖ ≤ C * s.l := by
  obtain ⟨Z, Z0, hZ⟩ := whole_vec (S := S) (f := f) (ρ := ρ) (η := η) (δ := δ) (K := K) (m := m) M
  have t0 : ∀ x y : Option (κ × Bool), 0 ≤ 2 * (Z * (1 + K)) / |val f x - val f y| := fun x y => by positivity
  refine ⟨∑ x, ∑ y, 2 * (Z * (1 + K)) / |val f x - val f y|, Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y, fun s x y ne => ?_⟩
  have l0 := s.l0.le
  have le : 2 * (Z * (1 + K)) / |val f x - val f y| ≤ ∑ x, ∑ y, 2 * (Z * (1 + K)) / |val f x - val f y| :=
    (Finset.single_le_sum (f := fun y => 2 * (Z * (1 + K)) / |val f x - val f y|) (fun y _ => t0 x y) (Finset.mem_univ y)).trans (Finset.single_le_sum (f := fun x => ∑ y, 2 * (Z * (1 + K)) / |val f x - val f y|) (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ x))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right le l0)
  have gap : 0 < |val f x - val f y| := abs_pos.mpr (sub_ne_zero.mpr (val_apart pos diff ne))
  rw [div_mul_eq_mul_div, le_div_iff₀ gap]
  have sym := whole_sym (G := G) (f := f) (h := S.mix η) (d := S.mix δ) (r := fun k => s.l * ρ k) (E := s.E) (mix_star S η) (mix_star S δ) (vec s x) (vec s y)
  set X := whole G f (S.mix η) (S.mix δ) (fun k => s.l * ρ k) s.E (vec s x)
  set Y := whole G f (S.mix η) (S.mix δ) (fun k => s.l * ρ k) s.E (vec s y)
  have e : ((val f x - val f y : ℝ) : ℂ) * ⟪vec s x, vec s y⟫_ℂ = ⟪vec s x, Y - (val f y : ℂ) • vec s y⟫_ℂ - ⟪X - (val f x : ℂ) • vec s x, vec s y⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, sym]
    push_cast
    ring
  have a : ‖⟪vec s x, Y - (val f y : ℂ) • vec s y⟫_ℂ‖ ≤ (1 + K) * (Z * s.l) := (norm_inner_le_norm _ _).trans (mul_le_mul (vec_le K0 s x) (hZ s y) (norm_nonneg _) (by positivity))
  have b : ‖⟪X - (val f x : ℂ) • vec s x, vec s y⟫_ℂ‖ ≤ (Z * s.l) * (1 + K) := (norm_inner_le_norm _ _).trans (mul_le_mul (hZ s x) (vec_le K0 s y) (norm_nonneg _) (by positivity))
  have n := congrArg norm e
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at n
  have := norm_sub_le ⟪vec s x, Y - (val f y : ℂ) • vec s y⟫_ℂ ⟪X - (val f x : ℂ) • vec s x, vec s y⟫_ℂ
  rw [← n] at this
  linarith

/-- The number that belongs to each of the tested states. -/
noncomputable def coef (f ρ : κ → ℝ) (u η δ : Fin 3 → ℝ) (A : Law κ) : Option (κ × Bool) → ℂ
  | none => num u η δ A (.inl 1)
  | some (k, false) => num u η δ A (.inl 0) * (A.g k * ρ k : ℝ) + num u η δ A (.inl 2) * ρ k + num u η δ A (.inr (k, 0)) - f k * num u η δ A (.inr (k, 1))
  | some (k, true) => -(num u η δ A (.inl 0) * (A.g k * ρ k : ℝ)) + num u η δ A (.inl 2) * ρ k + num u η δ A (.inr (k, 0)) + f k * num u η δ A (.inr (k, 1))

/-- What the energy makes of another law, sorted by the tested states. -/
theorem sorted (u : Fin 3 → ℝ) (A : Law κ) (s : Lit G S f ρ η δ K m) :
    ∑ j, num u η δ A j • side G f ρ A s.l j s.Φ = ∑ x, coef f ρ u η δ A x • vec s x + ∑ k, num u η δ A (.inr (k, 2)) • side G f ρ A s.l (.inr (k, 2)) s.Φ := by
  have a0 : side G f ρ A s.l (.inl 0) s.Φ = ∑ k, (((A.g k * ρ k : ℝ) : ℂ) • vec s (some (k, false)) - ((A.g k * ρ k : ℝ) : ℂ) • vec s (some (k, true))) := by
    show wave G _ _ s.Φ = _
    rw [wave_at]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [vec_less, vec_more]
    push_cast
    module
  have a2 : side G f ρ A s.l (.inl 2) s.Φ = ∑ k, ((ρ k : ℂ) • vec s (some (k, false)) + (ρ k : ℂ) • vec s (some (k, true))) := by
    show wave G _ _ s.Φ = _
    rw [wave_at]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [vec_less, vec_more]
    push_cast
    module
  have b0 : ∀ k, side G f ρ A s.l (.inr (k, 0)) s.Φ = vec s (some (k, false)) + vec s (some (k, true)) := fun k => by
    have := wave_lone (G := G) k 1 1 s.l s.Φ
    rw [show (fun i => 1 * lone k s.l i) = lone k s.l from funext fun i => one_mul _, Complex.ofReal_one, one_smul, one_smul] at this
    show wave G (lone k s.l) (lone k s.l) s.Φ = _
    rw [this, vec_less, vec_more]
  have b1 : ∀ k, side G f ρ A s.l (.inr (k, 1)) s.Φ = -(f k : ℂ) • vec s (some (k, false)) + (f k : ℂ) • vec s (some (k, true)) := fun k => by
    have := wave_lone (G := G) k (-f k) (f k) s.l s.Φ
    have g : ∀ i, f i * lone k s.l i = f k * lone k s.l i := fun i => by
      unfold lone
      split
      · rename_i h; rw [h]
      · simp
    show wave G (fun i => -f i * lone k s.l i) (fun i => f i * lone k s.l i) s.Φ = _
    rw [show (fun i => -f i * lone k s.l i) = fun i => -f k * lone k s.l i from funext fun i => by rw [neg_mul, neg_mul, g], show (fun i => f i * lone k s.l i) = fun i => f k * lone k s.l i from funext g, this, vec_less, vec_more]
    push_cast
    rfl
  rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_prod_type, a0, a2, vec_none, Finset.smul_sum, Finset.smul_sum]
  simp only [Fin.sum_univ_three, Fintype.sum_bool, b0, b1]
  have a1 : side G f ρ A s.l (.inl 1) s.Φ = s.Φ := rfl
  rw [a1]
  have z : ∀ (p : V) (a b c d : κ → V), (∀ k, a k + b k + c k = d k) → ∀ q : κ → V, ∑ k, a k + p + ∑ k, b k + ∑ k, (c k + q k) = p + ∑ k, d k + ∑ k, q k := fun p a b c d h q => by
    rw [← Finset.sum_congr rfl fun k _ => h k]
    simp only [Finset.sum_add_distrib]
    abel
  refine z _ _ _ _ _ (fun k => ?_) _
  simp only [coef]
  module

omit [Fintype κ] [DecidableEq κ] in
theorem dot_le {B : ℝ} {v : Fin 3 → ℝ} (u : Fin 3 → ℝ) (h : ∀ i, |v i| ≤ B) : |dot u v| ≤ (|u 0| + |u 1| + |u 2|) * B := by
  have a : ∀ i, |u i * v i| ≤ |u i| * B := fun i => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  rw [dot]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (a 0) (a 1))) (a 2)).trans (le_of_eq (by ring)))

omit [DecidableEq κ] in
/-- These numbers are bounded, for all laws with numbers up to one. -/
theorem coef_le (f ρ : κ → ℝ) (u η δ : Fin 3 → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Law κ, Small ρ A → ∀ x, ‖coef f ρ u η δ A x‖ ≤ C := by
  set N := |η 0| + |η 1| + |η 2| + (|δ 0| + |δ 1| + |δ 2|) + 1 with hN
  set U := |u 0| + |u 1| + |u 2|
  set F := ∑ k, |f k|
  set R := ∑ k, |ρ k|
  have F0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have R0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf : ∀ k, |f k| ≤ F := fun k => Finset.single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have hR : ∀ k, |ρ k| ≤ R := fun k => Finset.single_le_sum (f := fun k => |ρ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have U0 : 0 ≤ U := by positivity
  have a0 := abs_nonneg (η 0); have a1 := abs_nonneg (η 1); have a2 := abs_nonneg (η 2)
  have b0 := abs_nonneg (δ 0); have b1 := abs_nonneg (δ 1); have b2 := abs_nonneg (δ 2)
  have N1 : 1 ≤ N := by linarith
  have hη : ∀ i, |η i| ≤ N := fun i => match i with
    | 0 => by linarith
    | 1 => by linarith
    | 2 => by linarith
  have hδ : ∀ i, |δ i| ≤ N := fun i => match i with
    | 0 => by linarith
    | 1 => by linarith
    | 2 => by linarith
  have UN : 0 ≤ U * N := by positivity
  have t : ∀ {v w : Fin 3 → ℝ}, (∀ i, |v i| ≤ N) → (∀ i, |w i| ≤ 1) → ‖(2 * Complex.I * (2 * dot u (cross v w)) : ℂ)‖ ≤ 8 * (U * N) := fun hv hw => by
    have := dot_le u (cross_le hv hw)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have o : ∀ {v : Fin 3 → ℝ}, (∀ i, |v i| ≤ N) → ‖(2 * dot u v : ℂ)‖ ≤ 8 * (U * N) := fun hv => by
    have := dot_le u hv
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have four : ∀ {a b c d : ℂ} {g r q : ℝ}, ‖a‖ ≤ 8 * (U * N) → ‖b‖ ≤ 8 * (U * N) → ‖c‖ ≤ 8 * (U * N) → ‖d‖ ≤ 8 * (U * N) → |g| ≤ 1 → |r| ≤ R → |q| ≤ F → ‖a * (g : ℝ)‖ + ‖b * (r : ℝ)‖ + ‖c‖ + ‖(q : ℂ) * d‖ ≤ 8 * (U * N) * (2 + R + F) := fun ha hb hc hd hg hr hq => by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have x := mul_le_mul ha hg (abs_nonneg _) (by positivity)
    have y := mul_le_mul hb hr (abs_nonneg _) (by positivity)
    have z := mul_le_mul hq hd (norm_nonneg _) F0
    linarith
  refine ⟨8 * (U * N) * (2 + R + F), by positivity, fun A h x => ?_⟩
  have n0 : ‖num u η δ A (.inl 0)‖ ≤ 8 * (U * N) := o hδ
  have n2 : ‖num u η δ A (.inl 2)‖ ≤ 8 * (U * N) := t hδ h.own
  have n3 : ∀ k, ‖num u η δ A (.inr (k, 0))‖ ≤ 8 * (U * N) := fun k => t hη (h.acts k)
  have n4 : ∀ k, ‖num u η δ A (.inr (k, 1))‖ ≤ 8 * (U * N) := fun k => o fun i => (h.acts k i).trans N1
  exact match x with
  | none => by
    have n1 : ‖num u η δ A (.inl 1)‖ ≤ 8 * (U * N) := t hη h.own
    have : 0 ≤ 8 * (U * N) * (1 + R + F) := by positivity
    simp only [coef]
    linarith
  | some (k, false) => by
    have := four n0 n2 (n3 k) (n4 k) (h.rate k) (hR k) (hf k)
    simp only [coef]
    exact (norm_sub_le _ _).trans ((add_le_add_right ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _).trans this)
  | some (k, true) => by
    have := four n0 n2 (n3 k) (n4 k) (h.rate k) (hR k) (hf k)
    simp only [coef]
    refine (norm_add_le _ _).trans ((add_le_add_right ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _).trans ?_)
    rwa [norm_neg]

/-- **Each of these numbers is small** if the other law fits the state, up to what the second quanta give. -/
theorem numbers (M : More G) (K0 : 0 ≤ K) (m0 : 0 < m) (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (u : Fin 3 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Lit G S f ρ η δ K m) (A : Law κ), Small ρ A → ∀ (c : ℝ) x, ‖coef f ρ u η δ A x‖ ≤ C * (‖does G S A s.l c s.Φ‖ + s.l + ∑ k, |dot u (cross δ (A.D k))|) := by
  obtain ⟨C₁, C₁0, h₁⟩ := near (S := S) (f := f) (ρ := ρ) (η := η) (δ := δ) (K := K) (m := m) M K0 u
  obtain ⟨C₂, C₂0, h₂⟩ := overlap (S := S) (ρ := ρ) (η := η) (δ := δ) (K := K) (m := m) M K0 pos diff
  obtain ⟨C₃, C₃0, h₃⟩ := coef_le f ρ u η δ
  set R := ∑ k, |ρ k|
  have R0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR : ∀ k, |ρ k| ≤ R := fun k => Finset.single_le_sum (f := fun k => |ρ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  set a := min 1 m
  have a0 : 0 < a := lt_min one_pos m0
  set n : ℝ := (Fintype.card (Option (κ × Bool)) : ℝ)
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨C₄, C₄0, h₄⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Lit G S f ρ η δ K m) (A : Law κ) k, ‖side G f ρ A s.l (.inr (k, 2)) s.Φ‖ ≤ C := by
    refine ⟨Fintype.card κ * (Fintype.card κ * (4 * (R * 1 * K))), by positivity, fun s A k => ?_⟩
    have l0 := s.l0.le
    have r : ∀ i, |s.l * ρ i| ≤ s.l * R := fun i => by
      rw [abs_mul, abs_of_nonneg l0]
      exact mul_le_mul_of_nonneg_left (hR i) l0
    have o : ∀ i, |lone k s.l i| ≤ s.l * 1 := fun i => by rw [mul_one]; exact lone_le k l0 i
    exact small_two s o o r r zero_le_one R0
  set T := C₁ + n * (C₃ * C₂) + 4 * ((1 + K) * C₄)
  refine ⟨T / (a * a), by positivity, fun s A h c x => ?_⟩
  have l0 := s.l0.le
  have t := h₁ s A h c (less s.l x) (more s.l x) (bare x) (less_le l0 x) (more_le l0 x) (bare_le x)
  rw [sorted] at t
  have n_ : ∀ k, ‖num u η δ A (.inr (k, 2))‖ = 4 * |dot u (cross δ (A.D k))| := fun k => by
    show ‖(2 * Complex.I * (2 * dot u (cross δ (A.D k))) : ℂ)‖ = _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    ring
  set Q := ∑ k, num u η δ A (.inr (k, 2)) • side G f ρ A s.l (.inr (k, 2)) s.Φ
  have q : ‖Q‖ ≤ 4 * C₄ * ∑ k, |dot u (cross δ (A.D k))| := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, n_]
    have := mul_le_mul_of_nonneg_left (h₄ s A k) (abs_nonneg (dot u (cross δ (A.D k))))
    linarith
  have split : ⟪vec s x, ∑ y, coef f ρ u η δ A y • vec s y + Q⟫_ℂ = coef f ρ u η δ A x * ((‖vec s x‖ * ‖vec s x‖ : ℝ) : ℂ) + (∑ y ∈ Finset.univ.erase x, coef f ρ u η δ A y * ⟪vec s x, vec s y⟫_ℂ + ⟪vec s x, Q⟫_ℂ) := by
    rw [inner_add_right, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), inner_smul_right, inner_self_eq_norm_sq_to_K, add_assoc]
    congr 2
    · rw [pow_two]; push_cast; rfl
    · exact Finset.sum_congr rfl fun y _ => inner_smul_right (vec s x) (vec s y) _
  have rest : ‖∑ y ∈ Finset.univ.erase x, coef f ρ u η δ A y * ⟪vec s x, vec s y⟫_ℂ‖ ≤ n * (C₃ * (C₂ * s.l)) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∑ y ∈ Finset.univ.erase x, ‖coef f ρ u η δ A y * ⟪vec s x, vec s y⟫_ℂ‖ ≤ ∑ _y ∈ Finset.univ.erase x, C₃ * (C₂ * s.l) := Finset.sum_le_sum fun y hy => by
      rw [norm_mul]
      exact mul_le_mul (h₃ A h y) (h₂ s x y (Finset.ne_of_mem_erase hy).symm) (norm_nonneg _) C₃0
    refine this.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have qq : ‖⟪vec s x, Q⟫_ℂ‖ ≤ (1 + K) * (4 * C₄ * ∑ k, |dot u (cross δ (A.D k))|) := (norm_inner_le_norm _ _).trans (mul_le_mul (vec_le K0 s x) q (norm_nonneg _) (by positivity))
  have main : ‖coef f ρ u η δ A x‖ * (a * a) ≤ C₁ * (‖does G S A s.l c s.Φ‖ + s.l) + n * (C₃ * (C₂ * s.l)) + (1 + K) * (4 * C₄ * ∑ k, |dot u (cross δ (A.D k))|) := by
    have e : coef f ρ u η δ A x * ((‖vec s x‖ * ‖vec s x‖ : ℝ) : ℂ) = ⟪vec s x, ∑ y, coef f ρ u η δ A y • vec s y + Q⟫_ℂ - (∑ y ∈ Finset.univ.erase x, coef f ρ u η δ A y * ⟪vec s x, vec s y⟫_ℂ + ⟪vec s x, Q⟫_ℂ) := by rw [split]; ring
    have b := vec_low s x
    have w : ‖coef f ρ u η δ A x‖ * (a * a) ≤ ‖coef f ρ u η δ A x * ((‖vec s x‖ * ‖vec s x‖ : ℝ) : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul b b a0.le (norm_nonneg _)) (norm_nonneg _)
    refine w.trans ?_
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (∑ y ∈ Finset.univ.erase x, coef f ρ u η δ A y * ⟪vec s x, vec s y⟫_ℂ) ⟪vec s x, Q⟫_ℂ
    have t' : ‖⟪vec s x, ∑ y, coef f ρ u η δ A y • vec s y + Q⟫_ℂ‖ ≤ C₁ * (‖does G S A s.l c s.Φ‖ + s.l) := t
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine main.trans ?_
  set X := ‖does G S A s.l c s.Φ‖
  set D := ∑ k, |dot u (cross δ (A.D k))|
  have X0 : 0 ≤ X := norm_nonneg _
  have D0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have r1 : 0 ≤ C₁ * D := by positivity
  have r2 : 0 ≤ n * (C₃ * C₂) * (X + D) := by positivity
  have r3 : 0 ≤ 4 * ((1 + K) * C₄) * (X + s.l) := by positivity
  show _ ≤ (C₁ + n * (C₃ * C₂) + 4 * ((1 + K) * C₄)) * (X + s.l + D)
  linarith

/-- The numbers of a law in one list: the rates, each times the strength of its wave, the energy of the atom and what acts on each wave. -/
def list (ρ : κ → ℝ) (A : Law κ) : (κ → ℝ) × (Fin 3 → ℝ) × (κ → Fin 3 → ℝ) := (fun k => A.g k * ρ k, A.m, A.D)

/-- The numbers of `coef` from such a list. -/
noncomputable def read (f ρ : κ → ℝ) (u η δ : Fin 3 → ℝ) (a : (κ → ℝ) × (Fin 3 → ℝ) × (κ → Fin 3 → ℝ)) : Option (κ × Bool) → ℂ
  | none => 2 * Complex.I * (2 * dot u (cross η a.2.1))
  | some (k, false) => 2 * dot u δ * (a.1 k : ℝ) + 2 * Complex.I * (2 * dot u (cross δ a.2.1)) * ρ k + 2 * Complex.I * (2 * dot u (cross η (a.2.2 k))) - f k * (2 * dot u (a.2.2 k))
  | some (k, true) => -(2 * dot u δ * (a.1 k : ℝ)) + 2 * Complex.I * (2 * dot u (cross δ a.2.1)) * ρ k + 2 * Complex.I * (2 * dot u (cross η (a.2.2 k))) + f k * (2 * dot u (a.2.2 k))

omit [Fintype κ] [DecidableEq κ] in
theorem read_list (f ρ : κ → ℝ) (u η δ : Fin 3 → ℝ) (A : Law κ) : ∀ x, coef f ρ u η δ A x = read f ρ u η δ (list ρ A) x
  | none => rfl
  | some (_, false) => rfl
  | some (_, true) => rfl

omit [Fintype κ] [DecidableEq κ] in
theorem read_cont (f ρ : κ → ℝ) (u η δ : Fin 3 → ℝ) : ∀ x, Continuous fun a => read f ρ u η δ a x
  | none => by
    simp only [read, dot, cross_0, cross_1, cross_2]
    fun_prop
  | some (_, false) => by
    simp only [read, dot, cross_0, cross_1, cross_2]
    fun_prop
  | some (_, true) => by
    simp only [read, dot, cross_0, cross_1, cross_2]
    fun_prop

omit [Fintype κ] [DecidableEq κ] in
/-- A law that passes all tests is the true one, up to a common factor. -/
theorem passes {a : (κ → ℝ) × (Fin 3 → ℝ) × (κ → Fin 3 → ℝ)} (f0 : ∀ k, f k ≠ 0) (apart : cross η δ ≠ 0)
    (h : ∀ u, (∀ k, dot u (cross δ (a.2.2 k)) = 0) → ∀ x, read f ρ u η δ a x = 0) :
    ∃ t : ℝ, a.2.1 = (fun i => t * η i) ∧ ∀ k, a.1 k = t * (f k * ρ k) ∧ a.2.2 k = fun i => t * (ρ k * δ i) := by
  refine only f0 apart fun u hu => ⟨?_, fun k => ?_⟩
  · have := h u hu none
    simp only [read] at this
    have e : (dot u (cross η a.2.1) : ℂ) = 0 := by
      have i0 := Complex.I_ne_zero
      simpa [i0] using this
    exact_mod_cast e
  · have p := h u hu (some (k, false))
    have q := h u hu (some (k, true))
    simp only [read] at p q
    have i0 := Complex.I_ne_zero
    constructor
    · have e : (dot u δ * a.1 k : ℂ) = f k * dot u (a.2.2 k) := by linear_combination (p - q) / 4
      exact_mod_cast e
    · have e : Complex.I * (ρ k * dot u (cross δ a.2.1) + dot u (cross η (a.2.2 k)) : ℂ) = 0 := by linear_combination (p + q) / 8
      have e' := (mul_eq_zero.mp e).resolve_left i0
      exact_mod_cast e'

/-- Another law whose numbers have the size one, and whose energy of the atom lacks a component that the true one has, misses by a fixed amount, as long as single quanta are weak. -/
theorem far (M : More G) (K0 : 0 ≤ K) (m0 : 0 < m) (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (apart : cross η δ ≠ 0) {i : Fin 3} (hi : η i ≠ 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ (s : Lit G S f ρ η δ K m) (A : Law κ) (c : ℝ), ‖list ρ A‖ = 1 → A.m i = 0 → e ≤ ‖does G S A s.l c s.Φ‖ + s.l := by
  set X : Set ((κ → ℝ) × (Fin 3 → ℝ) × (κ → Fin 3 → ℝ)) := Metric.sphere 0 1 ∩ {a | a.2.1 i = 0}
  have comp : IsCompact X := (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have all : ∃ e : ℝ, 0 < e ∧ ∀ a ∈ X, ∀ (s : Lit G S f ρ η δ K m) (A : Law κ) (c : ℝ), list ρ A = a → e ≤ ‖does G S A s.l c s.Φ‖ + s.l := by
    refine comp.induction_on (p := fun Y => ∃ e : ℝ, 0 < e ∧ ∀ a ∈ Y, ∀ (s : Lit G S f ρ η δ K m) (A : Law κ) (c : ℝ), list ρ A = a → e ≤ ‖does G S A s.l c s.Φ‖ + s.l) ⟨1, one_pos, fun _ h => h.elim⟩ (fun Y Z YZ ⟨e, e0, h⟩ => ⟨e, e0, fun a ha => h a (YZ ha)⟩) (fun Y Z ⟨e, e0, h⟩ ⟨e', e0', h'⟩ => ⟨min e e', lt_min e0 e0', fun a ha s A c eq => ha.elim (fun ha => (min_le_left _ _).trans (h a ha s A c eq)) fun ha => (min_le_right _ _).trans (h' a ha s A c eq)⟩) fun a ha => ?_
    obtain ⟨u, hu, x, hx⟩ : ∃ u, (∀ k, dot u (cross δ (a.2.2 k)) = 0) ∧ ∃ x, read f ρ u η δ a x ≠ 0 := by
      by_contra no
      push_neg at no
      obtain ⟨t, e1, e2⟩ := passes (fun k => (pos k).ne') apart no
      have t0 : t = 0 := by
        have : a.2.1 i = 0 := ha.2
        rw [e1] at this
        exact (mul_eq_zero.mp this).resolve_right hi
      have z : a = 0 := by
        refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ (funext fun k => ?_))
        · rw [(e2 k).1, t0, zero_mul]; rfl
        · rw [e1, t0]; funext j; rw [zero_mul]; rfl
        · rw [(e2 k).2, t0]; funext j; rw [zero_mul]; rfl
      have : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha.1
      rw [z, norm_zero] at this
      exact zero_ne_one this
    obtain ⟨C, C0, hC⟩ := numbers (S := S) (ρ := ρ) (η := η) (δ := δ) (K := K) (m := m) M K0 m0 pos diff u
    set h : (κ → ℝ) × (Fin 3 → ℝ) × (κ → Fin 3 → ℝ) → ℝ := fun b => ‖read f ρ u η δ b x‖ - C * ∑ k, |dot u (cross δ (b.2.2 k))| with hh
    have hc : Continuous h := by
      refine (read_cont f ρ u η δ x).norm.sub (continuous_const.mul (continuous_finset_sum _ fun k _ => ?_))
      simp only [dot, cross_0, cross_1, cross_2]
      fun_prop
    have ha0 : 0 < h a := by
      simp only [hh, hu, abs_zero, Finset.sum_const_zero, mul_zero, sub_zero]
      exact norm_pos_iff.mpr hx
    refine ⟨{b | h a / 2 < h b} ∩ X, Filter.inter_mem (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hc).mem_nhds (by show h a / 2 < h a; linarith))) self_mem_nhdsWithin, h a / 2 / (C + 1), by positivity, fun b hb s A c eq => ?_⟩
    have b1 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb.2.1
    have small : Small ρ A := by
      subst eq
      have n1 : ‖(list ρ A).1‖ ≤ 1 := b1 ▸ norm_fst_le _
      have n2 : ‖(list ρ A).2.1‖ ≤ 1 := b1 ▸ (norm_fst_le _).trans (norm_snd_le _)
      have n3 : ‖(list ρ A).2.2‖ ≤ 1 := b1 ▸ (norm_snd_le _).trans (norm_snd_le _)
      exact ⟨fun k => (norm_le_pi_norm (list ρ A).1 k).trans n1, fun j => (norm_le_pi_norm (list ρ A).2.1 j).trans n2, fun k j => ((norm_le_pi_norm ((list ρ A).2.2 k) j).trans (norm_le_pi_norm (list ρ A).2.2 k)).trans n3⟩
    have t := hC s A small c x
    rw [read_list, eq] at t
    have q : h a / 2 < ‖read f ρ u η δ b x‖ - C * ∑ k, |dot u (cross δ (b.2.2 k))| := hb.1
    have d : A.D = b.2.2 := by rw [← eq]; rfl
    rw [d] at t
    rw [div_le_iff₀ (by positivity)]
    have y0 : 0 ≤ ‖does G S A s.l c s.Φ‖ + s.l := add_nonneg (norm_nonneg _) s.l0.le
    nlinarith
  obtain ⟨e, e0, h⟩ := all
  exact ⟨e, e0, fun s A c n z => h _ ⟨mem_sphere_zero_iff_norm.mpr n, z⟩ s A c rfl⟩

/-- The sum of two laws with the weights `a` and `b`. -/
def both_laws (a b : ℝ) (A B : Law κ) : Law κ := ⟨fun k => a * A.g k + b * B.g k, fun i => a * A.m i + b * B.m i, fun k i => a * A.D k i + b * B.D k i⟩

theorem does_lin (M : More G) (a b : ℝ) (A B : Law κ) (l c d : ℝ) (v : V) : does G S (both_laws a b A B) l (a * c + b * d) v = (a : ℂ) • does G S A l c v + (b : ℂ) • does G S B l d v := by
  simp only [does, both_laws, M.mixed, mix_lin, G.on_add, M.scale, Finset.sum_add_distrib, ← Finset.smul_sum]
  push_cast
  module

/-- The true law takes the state to zero. -/
theorem does_true (M : More G) (l E : ℝ) (v : V) : does G S ⟨f, η, fun k i => ρ k * δ i⟩ l E v = whole G f (S.mix η) (S.mix δ) (fun k => l * ρ k) E v := by
  have e : ∀ k, S.mix (fun i => ρ k * δ i) = (ρ k : ℂ) • S.mix δ := fun k => by
    have := mix_lin S (ρ k) 0 δ δ
    simpa using this
  have w : wave G (fun k => l * ρ k) (fun k => l * ρ k) v = ∑ k, (ρ k : ℂ) • wave G (lone k l) (lone k l) v := by
    rw [wave_at]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := wave_lone (G := G) k 1 1 l v
    rw [show (fun i => 1 * lone k l i) = lone k l from funext fun i => one_mul _, Complex.ofReal_one, one_smul, one_smul] at this
    rw [this]
    push_cast
    module
  rw [whole_at, does, w, map_sum]
  simp only [e, M.scale, map_smul]

/-- **One state without time fixes its own law.** An atom has two levels, and there are finitely many waves with different positive rates `f k`. The atom has the energy `mix η` and acts by `mix δ` on the light, and these two are not parallel. Then there are a number `C` and a strength `l₀` of single quanta such that for every state without time with strong light in every wave and weaker single quanta than `l₀` the following holds. Take any other law: any rates `A.g`, any energy `A.m` of the atom and for each wave any quantity `A.D k` of the atom. If this law takes the state to zero up to an error, then its numbers are `t` times those of the true law, up to `C` times the error. -/
theorem one_law (M : More G) (K0 : 0 ≤ K) (m0 : 0 < m) (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (apart : cross η δ ≠ 0) :
    ∃ C l₀ : ℝ, 0 ≤ C ∧ 0 < l₀ ∧ ∀ s : Lit G S f ρ η δ K m, s.l ≤ l₀ → ∀ (A : Law κ) (c : ℝ), ∃ t : ℝ,
      (∀ k, |A.g k * ρ k - t * (f k * ρ k)| ≤ C * ‖does G S A s.l c s.Φ‖) ∧ (∀ i, |A.m i - t * η i| ≤ C * ‖does G S A s.l c s.Φ‖) ∧ ∀ k i, |A.D k i - t * (ρ k * δ i)| ≤ C * ‖does G S A s.l c s.Φ‖ := by
  obtain ⟨i, hi⟩ : ∃ i, η i ≠ 0 := by
    by_contra no
    push_neg at no
    exact apart (three (by simp [cross_0, no]) (by simp [cross_1, no]) (by simp [cross_2, no]))
  obtain ⟨e, e0, far⟩ := far (S := S) (ρ := ρ) (η := η) (δ := δ) (K := K) (m := m) M K0 m0 pos diff apart hi
  refine ⟨2 / e, e / 2, by positivity, by positivity, fun s small A c => ?_⟩
  set t := A.m i / η i with ht
  set B := both_laws 1 (-t) A ⟨f, η, fun k i => ρ k * δ i⟩ with hB
  have same : does G S B s.l (1 * c + -t * s.E) s.Φ = does G S A s.l c s.Φ := by
    rw [hB, does_lin M, does_true M, s.solves]
    simp
  set N := ‖list ρ B‖ with hN
  have key : N ≤ 2 / e * ‖does G S A s.l c s.Φ‖ := by
    by_cases N0 : N = 0
    · rw [N0]; positivity
    have Np : 0 < N := lt_of_le_of_ne (norm_nonneg _) (Ne.symm N0)
    have l1 : list ρ (both_laws N⁻¹ 0 B B) = N⁻¹ • list ρ B := by
      refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun j => ?_) (funext fun k => funext fun j => ?_))
      · show (N⁻¹ * B.g k + 0 * B.g k) * ρ k = N⁻¹ * (B.g k * ρ k); ring
      · show N⁻¹ * B.m j + 0 * B.m j = N⁻¹ * B.m j; ring
      · show N⁻¹ * B.D k j + 0 * B.D k j = N⁻¹ * B.D k j; ring
    have n1 : ‖list ρ (both_laws N⁻¹ 0 B B)‖ = 1 := by
      rw [l1, norm_smul, Real.norm_of_nonneg (by positivity), ← hN, inv_mul_cancel₀ N0]
    have z : (both_laws N⁻¹ 0 B B).m i = 0 := by
      show N⁻¹ * (1 * A.m i + -t * η i) + 0 * (1 * A.m i + -t * η i) = 0
      rw [ht]
      field_simp
      ring
    have := far s (both_laws N⁻¹ 0 B B) (N⁻¹ * (1 * c + -t * s.E) + 0 * (1 * c + -t * s.E)) n1 z
    rw [does_lin M, same, Complex.ofReal_zero, zero_smul, add_zero, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    have h : e / 2 ≤ N⁻¹ * ‖does G S A s.l c s.Φ‖ := by linarith
    rw [inv_mul_eq_div, le_div_iff₀ Np] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ e0]
    linarith
  have a1 := fun k => ((norm_le_pi_norm (list ρ B).1 k).trans (norm_fst_le _)).trans key
  have a2 := fun j => ((norm_le_pi_norm (list ρ B).2.1 j).trans ((norm_fst_le _).trans (norm_snd_le _))).trans key
  have a3 := fun k j => ((norm_le_pi_norm ((list ρ B).2.2 k) j).trans ((norm_le_pi_norm (list ρ B).2.2 k).trans ((norm_snd_le _).trans (norm_snd_le _)))).trans key
  refine ⟨t, fun k => ?_, fun j => ?_, fun k j => ?_⟩
  · refine le_trans (le_of_eq ?_) (a1 k)
    show _ = |(1 * A.g k + -t * f k) * ρ k|
    congr 1; ring
  · refine le_trans (le_of_eq ?_) (a2 j)
    show _ = |1 * A.m j + -t * η j|
    congr 1; ring
  · refine le_trans (le_of_eq ?_) (a3 k j)
    show _ = |1 * A.D k j + -t * (ρ k * δ j)|
    congr 1; ring

#print axioms along
#print axioms only
#print axioms less_le
#print axioms more_le
#print axioms bare_le
#print axioms vec_none
#print axioms vec_less
#print axioms vec_more
#print axioms val_apart
#print axioms whole_vec
#print axioms vec_le
#print axioms vec_low
#print axioms overlap
#print axioms sorted
#print axioms dot_le
#print axioms coef_le
#print axioms numbers
#print axioms read_list
#print axioms read_cont
#print axioms passes
#print axioms far
#print axioms does_lin
#print axioms does_true
#print axioms one_law
end Onlylaw
