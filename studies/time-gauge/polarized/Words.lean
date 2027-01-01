import Coherent
import Cluster

/- **Words of operators on many waves.** All four operators that take waves away are applied, in any number and order and at any points, to the state with many waves `T^{11}`. The length of the result is at most a fixed multiple of the length of the state, however many waves there are, if they are far enough away. -/
namespace Words
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Meek Gathered Weber Crossed Lowers Coherent
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

/-- An operator that takes waves away: its two indices and its point. -/
abbrev Letter := (Bool × Bool) × Right

/-- Several such operators, one after the other. The last in the list acts first. -/
noncomputable def takes (ℓ : List Letter) (q : Waves) : Waves := ℓ.foldr (fun x p => remove x.1.1 x.1.2 x.2 p) q

theorem takes_cons (x : Letter) (ℓ : List Letter) (q : Waves) : takes (x :: ℓ) q = remove x.1.1 x.1.2 x.2 (takes ℓ q) := rfl

theorem takes_append (ℓ ℓ' : List Letter) (q : Waves) : takes (ℓ ++ ℓ') q = takes ℓ (takes ℓ' q) := List.foldr_append ..

theorem takes_add (ℓ : List Letter) (p q : Waves) : takes ℓ (p + q) = takes ℓ p + takes ℓ q := by
  induction ℓ with
  | nil => rfl
  | cons x ℓ ih => rw [takes_cons, ih, map_add]; rfl

theorem takes_smul (ℓ : List Letter) (m : ℂ) (q : Waves) : takes ℓ (m • q) = m • takes ℓ q := by
  induction ℓ with
  | nil => rfl
  | cons x ℓ ih => rw [takes_cons, ih, map_smul]; rfl

theorem takes_slide (k : Ahead) (ℓ : List Letter) (q : Waves) : takes ℓ (slide k q) = slide k (takes (ℓ.map fun x => (x.1, shifted k x.2)) q) := by
  induction ℓ with
  | nil => rfl
  | cons x ℓ ih =>
    rw [takes_cons, ih]
    exact lower_move k _ _ _ _

theorem drops_takes (V : List Right) (q : Waves) : drops V q = takes (V.map fun y => ((true, false), y)) q := by
  induction V with
  | nil => rfl
  | cons y V ih => rw [drops_cons, ih]; rfl

/-- Every word is a combination of products of the one operator `T^{21}`, if its points keep a distance of two. -/
theorem word_comb {r : List Right} {K : ℝ} (K0 : 0 ≤ K) (ℓ : List Letter) (nd : (ℓ.map Prod.snd).Nodup) (apart : ∀ u ∈ ℓ.map Prod.snd, ∀ v ∈ ℓ.map Prod.snd, u ≠ v → 2 ≤ ‖u.1 - v.1‖) (small : ∀ u ∈ ℓ.map Prod.snd, ‖gain r u.1‖ ≤ K ∧ ‖loss r u.1‖ ≤ K) :
    Comb (crest r) (ℓ.map Prod.snd) (· ≤ ℓ.length) ((1 + 4 ^ ℓ.length * (1 + K) ^ 2) ^ ℓ.length) (takes ℓ (crest r)) := by
  have key : ∀ ℓ' : List Letter, ℓ' <:+ ℓ → Comb (crest r) (ℓ'.map Prod.snd) (· ≤ ℓ'.length) ((1 + 4 ^ ℓ.length * (1 + K) ^ 2) ^ ℓ'.length) (takes ℓ' (crest r)) := fun ℓ' h' => by
    induction ℓ' with
    | nil => simpa using Comb.word (S := crest r) (P := []) (I := (· ≤ 0)) List.nodup_nil (List.nil_subset _) le_rfl
    | cons x ℓ' ih =>
      have ih := ih ((List.suffix_cons x ℓ').trans h')
      have sub : ((x :: ℓ').map Prod.snd).Sublist (ℓ.map Prod.snd) := h'.sublist.map _
      have nd' := nd.sublist sub
      rw [List.map_cons, List.nodup_cons] at nd'
      have inQ : ∀ v ∈ ℓ'.map Prod.snd, v ∈ {v | v ∈ ℓ.map Prod.snd} := fun v hv => sub.subset (List.mem_cons_of_mem _ hv)
      have hx : x.2 ∈ {v | v ∈ ℓ.map Prod.snd} := sub.subset List.mem_cons_self
      have le : ℓ'.length ≤ ℓ.length := (Nat.le_succ _).trans h'.sublist.length_le
      have B0 : 0 ≤ (1 + 4 ^ ℓ.length * (1 + K) ^ 2) ^ ℓ'.length := by positivity
      have p2 : (2 : ℝ) ^ ℓ'.length ≤ 4 ^ ℓ.length := (pow_le_pow_left₀ zero_le_two (by norm_num : (2 : ℝ) ≤ 4) _).trans (pow_le_pow_right₀ (by norm_num) le)
      have p4 : (4 : ℝ) ^ ℓ'.length ≤ 4 ^ ℓ.length := pow_le_pow_right₀ (by norm_num) le
      have q4 : (0 : ℝ) < 4 ^ ℓ.length := by positivity
      have up : ∀ n, n ≤ ℓ'.length → n ≤ (x :: ℓ').length := fun n h => h.trans (by simp)
      have b1 : 2 ^ ℓ'.length * K ≤ 1 + 4 ^ ℓ.length * (1 + K) ^ 2 := by
        have := mul_le_mul_of_nonneg_right p2 K0
        nlinarith [mul_nonneg q4.le K0, mul_nonneg q4.le (sq_nonneg K)]
      have b2 : (2 : ℝ)⁻¹ * (4 ^ ℓ'.length * K ^ 2) ≤ 1 + 4 ^ ℓ.length * (1 + K) ^ 2 := by
        have := mul_le_mul_of_nonneg_right p4 (sq_nonneg K)
        nlinarith [mul_nonneg q4.le K0, mul_nonneg q4.le (sq_nonneg K)]
      obtain ⟨⟨a, b⟩, w⟩ := x
      rw [takes_cons, List.length_cons, pow_succ]
      rcases a with _ | _ <;> rcases b with _ | _
      · exact ((push_first apart small K0 inQ (fun _ h => h) hx nd'.1 ih).mono (fun _ h => h) up).le (mul_le_mul_of_nonneg_left b1 B0)
      · exact ((push_side apart small K0 two_pos inQ (fun _ h => h) (I' := (· ≤ ℓ'.length)) (fun n h => (Nat.le_succ n).trans h) hx nd'.1 (fun v hv => apart _ hx _ (inQ v hv) fun e => nd'.1 (by show w ∈ _; rw [show w = v from e]; exact hv)) ih).mono (fun _ h => h) up).le (mul_le_mul_of_nonneg_left b2 B0)
      · exact (ih.more (I' := (· ≤ (((true, false), w) :: ℓ').length)) nd'.1 (fun n h => by rw [List.length_cons]; omega)).le (le_mul_of_one_le_right B0 (by nlinarith [mul_nonneg q4.le (sq_nonneg (1 + K))]))
      · exact ((push_last apart small K0 inQ (fun _ h => h) hx nd'.1 ih).mono (fun _ h => h) up).le (mul_le_mul_of_nonneg_left b1 B0)
  exact key ℓ List.suffix_rfl

/-- **It is enough to look at points on the steps of a stair**, for all four operators. -/
theorem to_steps (q : Waves) {X : ℝ} (ℓ : List Letter) : ∀ (W : List Letter) {b : ℝ}, 1 ≤ b → Stairs b (ℓ.map Prod.snd) → (∀ ℓ' : List Letter, ℓ'.length = ℓ.length → Steps b (ℓ'.map Prod.snd) → ‖takes (W ++ ℓ') q‖ ≤ X) → ‖takes (W ++ ℓ) q‖ ≤ X := by
  obtain ⟨s, hs⟩ := state_surjective q
  induction ℓ with
  | nil => exact fun W b _ _ h => h [] rfl trivial
  | cons v V ih =>
    intro W b hb l h
    have acts : ∀ (L : List Letter) (f : ℂ → Acts), Tied {y | 1 / 2 ≤ y.re} f → Tied {y | 1 / 2 ≤ y.re} fun ζ => L.foldr (fun u x => Entries.wipe u.1.1 u.1.2 u.2.1 x) (f ζ) := fun L f hf => by
      induction L with
      | nil => exact hf
      | cons u L ih' => exact ih'.wipe (y := fun _ => u.2.1) (differentiableOn_const _) (fun _ _ => u.2.2.le) _ _
    have take : ∀ (L : List Letter) (x : Acts), takes L (state x) = state (L.foldr (fun u x => Entries.wipe u.1.1 u.1.2 u.2.1 x) x) := fun L x => by
      induction L with
      | nil => rfl
      | cons u L ih' => rw [takes_cons, ih']; rfl
    let f : ℂ → Acts := fun ζ => W.foldr (fun u x => Entries.wipe u.1.1 u.1.2 u.2.1 x) (Entries.wipe v.1.1 v.1.2 ζ (V.foldr (fun u x => Entries.wipe u.1.1 u.1.2 u.2.1 x) s))
    have t : Tied {y | 1 / 2 ≤ y.re} f := acts W _ ((acts V _ (Tied.const s)).wipe differentiableOn_id (fun ζ h => h) _ _)
    have know : ∀ y : Right, takes (W ++ (v.1, y) :: V) q = state (f y.1) := fun y => by
      rw [takes_append, takes_cons, ← hs]
      exact (congrArg (fun x : Waves => takes W (remove v.1.1 v.1.2 y x)) (take V s)).trans (take W _)
    rw [show v = (v.1, v.2) from rfl, know, ← into.norm_map]
    refine tied_line t hb (fun y hy => ?_) v.2.1 l.1
    let Y : Right := ⟨y, by rw [hy]; linarith⟩
    have k := know Y
    rw [into.norm_map, show f y = f Y.1 from rfl, ← k, show W ++ (v.1, Y) :: V = (W ++ [(v.1, Y)]) ++ V by simp]
    refine ih (W ++ [(v.1, Y)]) (b := b + 2) (by linarith) l.2 fun U hU s => ?_
    rw [show (W ++ [(v.1, Y)]) ++ U = W ++ (v.1, Y) :: U by simp]
    exact h ((v.1, Y) :: U) (by rw [List.length_cons, List.length_cons, hU]) ⟨hy, s⟩

theorem stairs_far (V : List Right) : ∀ {b : ℝ}, (∀ v ∈ V, b + 2 * V.length ≤ v.1.re) → Stairs b V := by
  induction V with
  | nil => exact fun _ => trivial
  | cons v V ih =>
    intro b h
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have n : (0 : ℝ) ≤ V.length := by positivity
    exact ⟨by linarith [h v List.mem_cons_self], ih fun w hw => by linarith [h w (List.mem_cons_of_mem _ hw)]⟩

/-- **The bound for words with points far to the right.** -/
theorem words_far (m : ℕ) {ν : ℝ} (ν0 : 0 ≤ ν) : ∃ C G : ℝ, 0 ≤ C ∧ 1 ≤ G ∧ ∀ g : ℝ, G ≤ g → ∀ r : List Right, (r.length : ℝ) ≤ ν * g → (∀ z ∈ r, 1 + 2 * m + g ≤ z.1.re) →
    ∀ ℓ : List Letter, ℓ.length = m → (∀ x ∈ ℓ, 1 + 2 * (m : ℝ) ≤ x.2.1.re) → ‖takes ℓ (crest r)‖ ≤ C * ‖crest r‖ := by
  choose G a h using fun k => small_all k ν 1 ν0 one_pos
  let K := Real.exp ν
  have K0 : 0 ≤ K := (Real.exp_pos _).le
  let T := ∑ k ∈ Finset.range m, |G k|
  have T0 : ∀ k ∈ Finset.range m, |G k| ≤ T := fun k hk => Finset.single_le_sum (f := fun k => |G k|) (fun _ _ => abs_nonneg _) hk
  have Tn : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(1 + 4 ^ m * (1 + K) ^ 2) ^ m, 1 + T, by positivity, by linarith, fun g hg r len far ℓ hℓ right => ?_⟩
  have m0 : (0 : ℝ) ≤ m := by positivity
  have words : ∀ V : List Right, V.length ≤ m → Stairs 1 V → ‖drops V (crest r)‖ ≤ ‖crest r‖ := fun V hV st => by
    match e : V.length with
    | 0 => rw [List.length_eq_zero_iff.mp e]; exact le_rfl
    | k + 1 =>
      have hk : k < m := by omega
      have := h k g ((le_abs_self _).trans ((T0 k (Finset.mem_range.mpr hk)).trans (by linarith))) 1 le_rfl r len (fun z hz => by
        have : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
        linarith [far z hz]) V e st
      rwa [one_mul] at this
  refine to_steps (crest r) ℓ [] le_rfl (stairs_far _ fun v hv => ?_) fun ℓ' hℓ' st => ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    rw [List.length_map, hℓ]
    exact right x hx
  · rw [List.nil_append]
    obtain ⟨nd, ap⟩ := st.apart
    have c := word_comb K0 ℓ' nd ap fun u hu => by
      obtain ⟨h1, _, h3⟩ := even_small le_rfl (by linarith) len (fun z hz => by linarith [far z hz]) u (st.right u hu).1
      exact ⟨h1, h3⟩
    rw [hℓ', hℓ] at c
    exact c.norm (norm_nonneg _) fun V a b c => choose_word nd st.stairs (k := V.length) (fun U hU s => words U (hU.trans_le c) s) a b rfl

/-- One factor of the length changes little under a fixed damping. -/
theorem factor_ratio {g : ℝ} (hg : 1 ≤ g) {κ : ℝ} (κ0 : 0 ≤ κ) {s : ℂ} (hs : g + 1 ≤ s.re) : ‖s / (s - 1)‖ ≤ (1 + 2 * κ / g ^ 2) * ‖(s + 2 * κ) / (s + 2 * κ - 1)‖ := by
  have low : ∀ (u : ℂ) (x : ℝ), x ≤ u.re → x ≤ ‖u‖ := fun u x h => h.trans ((le_abs_self _).trans (Complex.abs_re_le_norm u))
  have re1 : g ≤ (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have re2 : g ≤ (s + 2 * κ).re := by simp; linarith
  have re3 : g ≤ (s + 2 * κ - 1).re := by simp; linarith
  have n1 : 0 < ‖s - 1‖ := by linarith [low _ _ re1]
  have n2 : 0 < ‖s + 2 * κ‖ := by linarith [low _ _ re2]
  have n3 : 0 < ‖s + 2 * κ - 1‖ := by linarith [low _ _ re3]
  have z1 := norm_pos_iff.mp n1
  have z2 := norm_pos_iff.mp n2
  have z3 := norm_pos_iff.mp n3
  have e : s / (s - 1) = (1 + 2 * κ / ((s - 1) * (s + 2 * κ))) * ((s + 2 * κ) / (s + 2 * κ - 1)) := by
    field_simp
    ring
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_one, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg κ0]
  refine add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) _
  rw [pow_two]
  exact mul_le_mul (low _ _ re1) (low _ _ re2) (by linarith) n1.le

theorem gain_ratio {g : ℝ} (hg : 1 ≤ g) {κ : ℝ} (κ0 : 0 ≤ κ) (r : List Right) (far : ∀ z ∈ r, g + 1 ≤ z.1.re) {y : ℂ} (hy : 0 ≤ y.re) : ‖gain r y‖ ≤ (1 + 2 * κ / g ^ 2) ^ r.length * ‖gain (r.map (shifted (ahead κ κ0))) (y + κ)‖ := by
  have x0 : 0 ≤ 1 + 2 * κ / g ^ 2 := by positivity
  induction r with
  | nil => simp [gain]
  | cons z r ih =>
    rw [List.map_cons, gain_cons, gain_cons, norm_mul, norm_mul, List.length_cons, pow_succ]
    have f := factor_ratio hg κ0 (s := y + z.1) (by rw [Complex.add_re]; linarith [far z List.mem_cons_self])
    have e : y + κ + (shifted (ahead κ κ0) z).1 = y + z.1 + 2 * κ := by
      show y + κ + (z.1 + (κ : ℂ)) = _
      ring
    rw [e]
    calc _ ≤ _ := mul_le_mul f (ih fun w hw => far w (List.mem_cons_of_mem _ hw)) (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- **A fixed damping costs a fixed factor only.** -/
theorem ratio {g : ℝ} (hg : 1 ≤ g) {κ : ℝ} (κ0 : 0 ≤ κ) (r : List Right) (far : ∀ z ∈ r, g + 1 ≤ z.1.re) : ‖crest r‖ ≤ (1 + 2 * κ / g ^ 2) ^ (r.length * (r.length + 1)) * ‖crest (r.map (shifted (ahead κ κ0)))‖ := by
  have x1 : 1 ≤ 1 + 2 * κ / g ^ 2 := by linarith [show 0 ≤ 2 * κ / g ^ 2 by positivity]
  induction r with
  | nil => simp
  | cons z r ih =>
    have far' : ∀ w ∈ r, g + 1 ≤ w.1.re := fun w hw => far w (List.mem_cons_of_mem _ hw)
    have hz := far z List.mem_cons_self
    have i := ih far'
    have G := gain_ratio hg κ0 r far' (y := conj z.1) (by rw [Complex.conj_re]; linarith)
    have F := factor_ratio hg κ0 (s := ((2 * z.1.re : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)
    generalize 1 + 2 * κ / g ^ 2 = x at *
    let z' := shifted (ahead κ κ0) z
    let r' := r.map (shifted (ahead κ κ0))
    have hz' : z'.1.re = z.1.re + κ := by
      show (z.1 + (κ : ℂ)).re = _
      simp
    have cz' : conj z'.1 = conj z.1 + κ := by
      show conj (z.1 + (κ : ℂ)) = _
      rw [map_add, Complex.conj_ofReal]
    have σ1 : 0 < 2 * z.1.re - 1 := by linarith
    have σ2 : 0 < 2 * z'.1.re - 1 := by rw [hz']; linarith
    have F' : 2 * z.1.re / (2 * z.1.re - 1) ≤ x * (2 * z'.1.re / (2 * z'.1.re - 1)) := by
      have e1 : ((2 * z.1.re : ℝ) : ℂ) / (((2 * z.1.re : ℝ) : ℂ) - 1) = ((2 * z.1.re / (2 * z.1.re - 1) : ℝ) : ℂ) := by push_cast; ring
      have e2 : (((2 * z.1.re : ℝ) : ℂ) + 2 * κ) / (((2 * z.1.re : ℝ) : ℂ) + 2 * κ - 1) = ((2 * z'.1.re / (2 * z'.1.re - 1) : ℝ) : ℂ) := by rw [hz']; push_cast; ring
      rw [e1, e2, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) σ1.le), Real.norm_of_nonneg (div_nonneg (by linarith) σ2.le)] at F
      exact F
    have sq : ‖crest (z :: r)‖ ^ 2 = 2 * z.1.re / (2 * z.1.re - 1) * (‖gain r (conj z.1)‖ ^ 2 * ‖crest r‖ ^ 2) := first_sq r z
    have sq' : ‖crest (z' :: r')‖ ^ 2 = 2 * z'.1.re / (2 * z'.1.re - 1) * (‖gain r' (conj z.1 + κ)‖ ^ 2 * ‖crest r'‖ ^ 2) := by rw [← cz']; exact first_sq r' z'
    show ‖crest (z :: r)‖ ≤ x ^ _ * ‖crest (z' :: r')‖
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, sq, sq', List.length_cons]
    have t0 : 0 ≤ 2 * z'.1.re / (2 * z'.1.re - 1) := div_nonneg (by linarith) σ2.le
    calc _ ≤ x * (2 * z'.1.re / (2 * z'.1.re - 1)) * ((x ^ r.length * ‖gain r' (conj z.1 + κ)‖) ^ 2 * (x ^ (r.length * (r.length + 1)) * ‖crest r'‖) ^ 2) := by
          refine mul_le_mul F' ?_ (by positivity) (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) G 2) (pow_le_pow_left₀ (norm_nonneg _) i 2) (by positivity) (by positivity)
      _ = x ^ (1 + 2 * r.length + 2 * (r.length * (r.length + 1))) * (2 * z'.1.re / (2 * z'.1.re - 1) * (‖gain r' (conj z.1 + κ)‖ ^ 2 * ‖crest r'‖ ^ 2)) := by ring
      _ ≤ (x ^ ((r.length + 1) * (r.length + 1 + 1))) ^ 2 * _ := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ x1 (by nlinarith)) (by positivity)

theorem ratio_even {ν κ : ℝ} (ν0 : 0 ≤ ν) (κ0 : 0 ≤ κ) {g : ℝ} (hg : 1 ≤ g) (r : List Right) (len : (r.length : ℝ) ≤ ν * g) (far : ∀ z ∈ r, g + 1 ≤ z.1.re) : ‖crest r‖ ≤ Real.exp (2 * κ * (ν * (ν + 1))) * ‖crest (r.map (shifted (ahead κ κ0)))‖ := by
  refine (ratio hg κ0 r far).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have g0 : 0 < g := by linarith
  calc (1 + 2 * κ / g ^ 2) ^ (r.length * (r.length + 1)) ≤ Real.exp (2 * κ / g ^ 2) ^ (r.length * (r.length + 1)) := pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = Real.exp (r.length * (r.length + 1) * (2 * κ / g ^ 2)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
    _ ≤ Real.exp (ν * g * ((ν + 1) * g) * (2 * κ / g ^ 2)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul len (by linarith) (by positivity) (by positivity)) (by positivity))
    _ = _ := by congr 1; field_simp

/-- **Every word is bounded on many waves**, at all points, with a number that does not depend on how many waves there are. -/
theorem words_bounded (m : ℕ) {ν : ℝ} (ν0 : 0 ≤ ν) : ∃ C G : ℝ, 0 ≤ C ∧ 1 ≤ G ∧ ∀ g : ℝ, G ≤ g → ∀ r : List Right, (r.length : ℝ) ≤ ν * g → (∀ z ∈ r, 2 + 4 * m + g ≤ z.1.re) → ∀ ℓ : List Letter, ℓ.length = m → ‖takes ℓ (crest r)‖ ≤ C * ‖crest r‖ := by
  obtain ⟨C, G, C0, G1, h⟩ := words_far m ν0
  let κ : ℝ := 1 + 2 * m
  have κ0 : 0 ≤ κ := by positivity
  refine ⟨C * Real.exp (2 * κ * (ν * (ν + 1))), G, by positivity, G1, fun g hg r len far ℓ hℓ => ?_⟩
  let back : Right → Right := fun z => if h : 1 / 2 < (z.1 - κ).re then ⟨z.1 - κ, h⟩ else z
  let r₀ := r.map back
  have hb : ∀ z ∈ r, 1 / 2 < (z.1 - κ).re := fun z hz => by
    have := far z hz
    simp only [κ, Complex.sub_re, Complex.ofReal_re]
    linarith
  have bz : ∀ z ∈ r, (back z).1 = z.1 - κ := fun z hz => by simp only [back]; rw [dif_pos (hb z hz)]
  have e : r₀.map (shifted (ahead κ κ0)) = r := by
    rw [List.map_map]
    refine (List.map_congr_left fun z hz => ?_).trans (List.map_id r)
    refine Subtype.ext ?_
    show (back z).1 + (κ : ℂ) = z.1
    rw [bz z hz, sub_add_cancel]
  have len₀ : (r₀.length : ℝ) ≤ ν * g := by rw [List.length_map]; exact len
  have far₀ : ∀ w ∈ r₀, 1 + 2 * m + g ≤ w.1.re := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    rw [bz z hz, Complex.sub_re, Complex.ofReal_re]
    linarith [far z hz]
  have m0 : (0 : ℝ) ≤ m := by positivity
  have s : crest r = slide (ahead κ κ0) (crest r₀) := by rw [crest_slide, e]
  have q := ratio_even ν0 κ0 (by linarith : 1 ≤ g) r₀ len₀ fun w hw => by linarith [far₀ w hw]
  rw [e] at q
  rw [s, takes_slide, ← s]
  refine (Cluster.slide_short _ _).trans ((h g hg r₀ len₀ far₀ _ (by rw [List.length_map, hℓ]) fun x hx => ?_).trans ?_)
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    show 1 + 2 * (m : ℝ) ≤ (y.2.1 + (κ : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [y.2.2]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left q C0

#print axioms takes_cons
#print axioms takes_append
#print axioms takes_add
#print axioms takes_smul
#print axioms takes_slide
#print axioms drops_takes
#print axioms word_comb
#print axioms to_steps
#print axioms stairs_far
#print axioms words_far
#print axioms factor_ratio
#print axioms gain_ratio
#print axioms ratio
#print axioms ratio_even
#print axioms words_bounded
end Words
