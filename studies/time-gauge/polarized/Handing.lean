import Pulse

/- **How the metric passes a wave.** Let the metric at an instant act on a state to which a wave has been added. The wave can be moved to the front. On the way it exchanges its first direction with those of the metric, by one simple rule with two poles. -/
namespace Handing
open Swaps Mirror Weave Entries Relations Conjugate Shift Symmetric Glide Evolve Faithful Metric Pulse
open scoped ComplexConjugate InnerProductSpace

/-- The metric between two states, linear in both. -/
noncomputable def pairs (K : Ahead) (X Y : Right) (a b : Bool) (p r : State) : ℂ := ∑ e, product (lower a e X p) (move K (lower b e Y r))

theorem pairs_symm {K : Ahead} {X Y : Right} (e : X.1 + Y.1 = K.1) (a b : Bool) (p r : State) : pairs K X Y a b p r = pairs K X Y b a p r := by
  have z := skew_zero e p r
  have off : pairs K X Y false true p r = pairs K X Y true false p r := by
    rw [← sub_eq_zero, pairs, pairs, ← Finset.sum_sub_distrib]
    exact z
  cases a <;> cases b
  · rfl
  · exact off
  · exact off.symm
  · rfl

/-- **The rule**, for the pairs. -/
theorem pairs_entry {K : Ahead} {X Y : Right} (e : X.1 + Y.1 = K.1) (a b c d : Bool) (z : Right) (p r : State) {s : ℂ} (hs : s = Y.1 + z.1) :
    pairs K X Y a b p (entry c d z r) = s / (s ^ 2 - 1) * ((s - 1) * pairs K X Y a b (lower c d (shifted K z) p) r + pairs K X Y c b (lower a d (shifted K z) p) r + pairs K X Y a c (lower b d (shifted K z) p) r) := by
  have diff : (shifted K z).1 - X.1 = s := by
    show z.1 + K.1 - X.1 = s
    rw [hs, ← e]
    ring
  let Q : Bool → Bool → Bool → Bool → Bool → Bool → ℂ := fun c' d' a' e' b' f' => product (lower c' d' (shifted K z) (lower a' e' X p)) (move K (lower b' f' Y r))
  let Q' : Bool → Bool → Bool → Bool → Bool → Bool → ℂ := fun a' e' c' d' b' f' => product (lower a' e' X (lower c' d' (shifted K z) p)) (move K (lower b' f' Y r))
  have swap : ∀ c' d' a' e' b' f', s * Q c' d' a' e' b' f' + Q c' e' a' d' b' f' = s * Q' a' e' c' d' b' f' + Q' c' e' a' d' b' f' := fun c' d' a' e' b' f' => by
    have := congrArg (fun x => product x (move K (lower b' f' Y r))) (lower_order (shifted K z) X c' d' a' e' p)
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, diff] using this
  have sym := pairs_symm e b c (lower a d (shifted K z) p) r
  have front : ∀ (x : State) (c' d' : Bool) (q : State), product x (entry c' d' (shifted K z) q) = product (lower c' d' (shifted K z) x) q := fun x c' d' q => by
    rw [product_comm, product_entry, product_comm]
  have left : pairs K X Y a b p (entry c d z r) = (s ^ 2 - 1)⁻¹ * (s * (s - 1) * ∑ e, Q c d a e b e + s * ∑ e, Q b d a e c e + ∑ m, ((s - 1) * Q c m a d b m + Q b m a d c m)) := by
    simp only [pairs, exchange, ← hs]
    cases d <;> simp only [Fintype.sum_bool, map_add, map_smul, smul_eq_mul, move_entry, front, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, map_zero, Q] <;> ring
  rw [left]
  simp only [pairs, Fintype.sum_bool] at sym ⊢
  have s1 := swap c d a true b true
  have s2 := swap c d a false b false
  have s3 := swap b d a true c true
  have s4 := swap b d a false c false
  simp only [Q, Q'] at s1 s2 s3 s4 ⊢
  linear_combination ((s ^ 2 - 1)⁻¹ * (s - 1)) * (s1 + s2) + (s ^ 2 - 1)⁻¹ * (s3 + s4) + (s ^ 2 - 1)⁻¹ * sym

/-- The metric in terms of the pairs. -/
theorem metric_pairs (w : ℝ) (a b : Bool) (v u : Deep (1 / 2)) {k : Ahead} (hk : 1 / 2 < k.1.re) {q r : Waves} (hq : slide k q = v.1) (hr : slide k r = u.1) :
    metric w a b v u = pairs ⟨k.1 + k.bar.1, by rw [Complex.add_re]; linarith [k.2, k.bar.2]⟩ (spot w k hk).bar (spot w k hk) a b (back q) r := by
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [feel_eq a c w v hk hq, feel_eq b c w u hk hr]
  have h : ∀ q r : State, product (back (move k (lower a c (spot w k hk) q))) (move k (lower b c (spot w k hk) r)) = product (lower a c (spot w k hk).bar (back q)) (move ⟨k.1 + k.bar.1, by rw [Complex.add_re]; linarith [k.2, k.bar.2]⟩ (lower b c (spot w k hk) r)) := fun q r => by
    rw [back_move, back_lower, product_move, move_add]
  exact h q r

/-- To take a wave away does not lead out of the damped states. -/
theorem remove_deep {R : ℝ} (a b : Bool) (y : Right) {v : Waves} (h : v ∈ Deep R) : remove a b y v ∈ Deep R := by
  obtain ⟨k, hk, q, rfl⟩ := h
  exact ⟨k, hk, remove a b (shifted k y) q, (lower_move k a b y q).symm⟩

/-- Two damped states come from one move that is as small as one likes. -/
theorem common_small (u v : Deep (1 / 2)) {R : ℝ} (hR : 1 / 2 < R) : ∃ k : Ahead, 1 / 2 < k.1.re ∧ k.1.re < R ∧ ∃ q r, slide k q = u.1 ∧ slide k r = v.1 := by
  obtain ⟨m, hm, q, r, hq, hr⟩ := common u v
  let κ := (1 / 2 + min R m.1.re) / 2
  have k1 : 1 / 2 < κ := by simp only [κ]; linarith [lt_min hR hm]
  have k2 : κ < min R m.1.re := by simp only [κ]; linarith [lt_min hR hm]
  have k3 : κ < m.1.re := k2.trans_le (min_le_right _ _)
  have split : ∀ p : Waves, slide (ahead κ (by linarith)) (slide ⟨m.1 - κ, by rw [Complex.sub_re, Complex.ofReal_re]; linarith⟩ p) = slide m p := fun p => by
    rw [slide_add]
    congr 2
    exact Subtype.ext (sub_add_cancel _ _)
  refine ⟨ahead κ (by linarith), ?_, ?_, slide _ q, slide _ r, (split q).trans hq, (split r).trans hr⟩
  · show 1 / 2 < (κ : ℂ).re
    rwa [Complex.ofReal_re]
  · show (κ : ℂ).re < R
    rw [Complex.ofReal_re]
    exact k2.trans_le (min_le_left _ _)

/-- **How the metric passes a wave.** With `s = y + i w` for the point `y` of the wave as seen from the instant `w`, the rule is
`M^{ab} T^{cd} = s / (s² - 1) [(s - 1) T^{cd} M^{ab} + T^{ad} M^{cb} + T^{bd} M^{ac}]`.
On the right side the waves are written as taken away from the other state. -/
theorem law (w : ℝ) (a b c d : Bool) {y : Right} (hy : 1 < y.1.re) (v u : Deep (1 / 2)) (m : create c d y u.1 ∈ Deep (1 / 2)) {s : ℂ} (hs : s = y.1 + w * Complex.I) :
    metric w a b v ⟨create c d y u.1, m⟩ = s / (s ^ 2 - 1) * ((s - 1) * metric w a b ⟨remove c d y.bar v.1, remove_deep c d _ v.2⟩ u + metric w c b ⟨remove a d y.bar v.1, remove_deep a d _ v.2⟩ u + metric w a c ⟨remove b d y.bar v.1, remove_deep b d _ v.2⟩ u) := by
  obtain ⟨k, hk, ky, q, r, hq, hr⟩ := common_small v u (R := y.1.re - 1 / 2) (by linarith)
  let z : Right := ⟨y.1 - k.1, by rw [Complex.sub_re]; linarith⟩
  have zy : shifted k z = y := Subtype.ext (sub_add_cancel _ _)
  have made : slide k (create c d z r) = create c d y u.1 := by
    rw [← hr]
    refine (move_entry k c d z r).trans ?_
    rw [zy]
    rfl
  have gone : ∀ a' d', slide k (remove a' d' (shifted k y.bar) q) = remove a' d' y.bar v.1 := fun a' d' => by
    rw [← hq]
    exact (lower_move k a' d' y.bar q).symm
  have far : ∀ a' d', back (remove a' d' (shifted k y.bar) q) = lower a' d' (shifted ⟨k.1 + k.bar.1, by rw [Complex.add_re]; linarith [k.2, k.bar.2]⟩ z) (back q) := fun a' d' => by
    refine (back_lower a' d' (shifted k y.bar) q).trans ?_
    congr 2
    refine Subtype.ext ?_
    show conj (conj y.1 + k.1) = y.1 - k.1 + (k.1 + conj k.1)
    rw [map_add, Complex.conj_conj]
    ring
  have total : (spot w k hk).bar.1 + (spot w k hk).1 = k.1 + k.bar.1 := by
    show conj ((w : ℂ) * Complex.I + k.1) + (w * Complex.I + k.1) = k.1 + conj k.1
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [metric_pairs w a b v _ hk hq made, metric_pairs w a b _ u hk (gone c d) hr, metric_pairs w c b _ u hk (gone a d) hr, metric_pairs w a c _ u hk (gone b d) hr, far, far, far]
  refine pairs_entry total a b c d z (back q) r ?_
  show s = w * Complex.I + k.1 + (y.1 - k.1)
  rw [hs]
  ring

/-- To add a wave does not lead out of the damped states, if its point is far enough to the right. -/
theorem create_deep (c d : Bool) {y : Right} (hy : 1 < y.1.re) (u : Deep (1 / 2)) : create c d y u.1 ∈ Deep (1 / 2) := by
  obtain ⟨k, hk, ky, q, _, hq, _⟩ := common_small u u (R := y.1.re - 1 / 2) (by linarith)
  refine ⟨k, hk, create c d ⟨y.1 - k.1, by rw [Complex.sub_re]; linarith⟩ q, ?_⟩
  refine (move_entry k c d _ q).trans ?_
  rw [show shifted k ⟨y.1 - k.1, _⟩ = y from Subtype.ext (sub_add_cancel _ _)]
  exact congrArg (entry c d y) hq

/-- A word whose points are far enough to the right gives a damped state. -/
theorem word_deep (w : Word Place) (h : ∀ l ∈ w, 1 < l.1.1.1.re) : (state (word w) : Waves) ∈ Deep (1 / 2) := by
  induction w with
  | nil => exact empty_deep _
  | cons p w ih =>
    obtain ⟨⟨z, a⟩, b⟩ := p
    have := create_deep a b (h _ List.mem_cons_self) ⟨_, ih fun l hl => h l (List.mem_cons_of_mem _ hl)⟩
    simpa only [← put_word] using this

#print axioms pairs_symm
#print axioms pairs_entry
#print axioms metric_pairs
#print axioms remove_deep
#print axioms common_small
#print axioms law
#print axioms create_deep
#print axioms word_deep
end Handing
