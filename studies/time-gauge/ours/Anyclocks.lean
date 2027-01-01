import Allwaves

/- **Any clocks with any rates.** `Matched` and `Allwaves` compare clocks whose rates have a common measure. This page asks every clock for its own position. Then the rates can be anything, and it does little harm if the clocks gain and lose. The result: every state that hardly changes is a mixture of histories that follow the law, and in each of them every clock has a position at every time and moves on at its own rate. -/
namespace Anyclocks
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Allwaves ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*}

/-- **Clocks that run by one law, each at its own rate.** The law `U` turns the hand `b i` at the rate `ω i`, up to `γ`, at all times in `S`. The error is one bound for all these times. The clocks do not disturb each other. Nothing is said about a state. -/
structure Runs (U : ℝ → V ≃ₗᵢ[ℂ] V) (S : Set ℝ) (b : ι → V →L[ℂ] V) (ω : ι → ℝ) (γ : ℝ) : Prop where
  small : ∀ i, ‖b i‖ ≤ 1
  others : ∀ i j, b i * b j = b j * b i
  ticks : ∀ i, ∀ t ∈ S, ∀ v, ‖b i (U t v) - turn (ω i * t) • U t (b i v)‖ ≤ γ * ‖v‖

/-- **A history in which every clock goes on.** The state `ψ` is moved by the law. At every time `t` in `S` the clock `i` shows the position `w i`, moved on by its own rate, up to `y`. -/
def Goes (U : ℝ → V ≃ₗᵢ[ℂ] V) (S : Set ℝ) (b : ι → V →L[ℂ] V) (ω : ι → ℝ) (s : Finset ι) (y : ℝ) (ψ : V) (w : ι → ℂ) : Prop :=
  ∀ i ∈ s, ∀ t ∈ S, ‖b i (U t ψ) - (w i * turn (ω i * t)) • U t ψ‖ ≤ y

/-- **A mixture of such histories.** There are finitely many histories `ψ j` with the weights `c j`. The weights add up to one, up to `z`. In each history every clock goes on, up to `y`. At every time in `S`, the mixture shows what `Φ` shows, up to `z`, for everything that does not disturb the clocks.

The last point says the same for products `X† X'` of two such things. This covers what counters show, because a counter takes something out of the state with an operator `X`, and its chance is `⟪X Φ, X Φ⟫`. Here `η` says how much is missing in the state after `X`: steps of the hands, each made fewer than `L` times, find something in it except with a chance of at most `η ^ 2`. -/
def Mixture [DecidableEq ι] (U : ℝ → V ≃ₗᵢ[ℂ] V) (S : Set ℝ) (b : ι → V →L[ℂ] V) (ω : ι → ℝ) (s : Finset ι) (L : ℕ) (Φ : V) (y z : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (ψ : J → V) (w : J → ι → ℂ), (∀ j, 0 ≤ c j) ∧ (∀ j, ‖ψ j‖ = 1) ∧ (∀ j i, ‖w j i‖ = 1) ∧ ∑ j, c j ≤ 1 ∧ 1 - z ≤ ∑ j, c j ∧
    (∀ j, Goes U S b ω s y (ψ j) (w j)) ∧
    (∀ t ∈ S, ∀ B : V →L[ℂ] V, (∀ i ∈ s, B * b i = b i * B) → ‖∑ j, (c j : ℂ) * ⟪U t (ψ j), B (U t (ψ j))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ z * ‖B‖) ∧
    ∀ t ∈ S, ∀ X X' : V →L[ℂ] V, (∀ i ∈ s, X * b i = b i * X) → (∀ i ∈ s, X' * b i = b i * X') → ∀ η, 0 ≤ η → (∀ Y, Word b L s Y → ‖X Φ‖ ^ 2 - η ^ 2 ≤ ‖Y (X Φ)‖ ^ 2) →
      ‖∑ j, (c j : ℂ) * ⟪X (U t (ψ j)), X' (U t (ψ j))⟫_ℂ - ⟪X Φ, X' Φ⟫_ℂ‖ ≤ (z * ‖X‖ + η) * ‖X'‖

variable {U : ℝ → V ≃ₗᵢ[ℂ] V} {S : Set ℝ} {b : ι → V →L[ℂ] V} {ω : ι → ℝ} {γ : ℝ} {L : ℕ} {s : Finset ι} {Y : V →L[ℂ] V}

theorem alone (a : V →L[ℂ] V) : ahead 1 a = a := by
  have : adjoint (1 : V →L[ℂ] V) = 1 := star_one _
  rw [ahead, this, one_mul]

theorem single {a : V →L[ℂ] V} (small : ‖a‖ ≤ 1) : Pair 1 a where
  short := ContinuousLinearMap.norm_id_le
  small := small
  apart := by rw [one_mul, mul_one]
  free := by
    have : adjoint (1 : V →L[ℂ] V) = 1 := star_one _
    rw [this, one_mul, mul_one]

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem below [NormedSpace ℂ V] {a : V →L[ℂ] V} (small : ‖a‖ ≤ 1) (v : V) : ‖a v‖ ≤ ‖v‖ := (a.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) small)

omit [CompleteSpace V] in
/-- Steps of the hands make nothing longer. -/
theorem word_small [DecidableEq ι] (small : ∀ i, ‖b i‖ ≤ 1) (hY : Word b L s Y) (v : V) : ‖Y v‖ ≤ ‖v‖ := by
  induction hY with
  | none => simp
  | @more s i l Y _ _ _ ih => exact (Foretold.pow_small (below (small i)) l _).trans ih

omit [CompleteSpace V] in
/-- What leaves the hands alone leaves their steps alone. -/
theorem word_com [DecidableEq ι] {B : V →L[ℂ] V} (com : ∀ i ∈ s, B * b i = b i * B) (hY : Word b L s Y) : Commute B Y := by
  induction hY with
  | none => exact Commute.one_right B
  | @more s i l Y _ _ _ ih => exact (Commute.pow_right (show Commute B (b i) from com i (Finset.mem_insert_self i s)) l).mul_right (ih fun k hk => com k (Finset.mem_insert_of_mem hk))

omit [CompleteSpace V] in
/-- The law turns `l` steps of one hand up to `l γ`. -/
theorem Runs.pow (h : Runs U S b ω γ) (i : ι) {t : ℝ} (ht : t ∈ S) (l : ℕ) (v : V) : ‖(b i ^ l) (U t v) - turn (ω i * t) ^ l • U t ((b i ^ l) v)‖ ≤ l * γ * ‖v‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e : (b i ^ (l + 1)) (U t v) - turn (ω i * t) ^ (l + 1) • U t ((b i ^ (l + 1)) v) = b i ((b i ^ l) (U t v) - turn (ω i * t) ^ l • U t ((b i ^ l) v)) + turn (ω i * t) ^ l • (b i (U t ((b i ^ l) v)) - turn (ω i * t) • U t (b i ((b i ^ l) v))) := by
      rw [pow_succ' (b i), ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, map_sub, map_smul, smul_sub, smul_smul, ← pow_succ]
      abel
    have g0 : 0 ≤ γ * ‖v‖ := (norm_nonneg _).trans (h.ticks i t ht v)
    have small := below (h.small i)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a := (small ((b i ^ l) (U t v) - turn (ω i * t) ^ l • U t ((b i ^ l) v))).trans ih
    have c : ‖turn (ω i * t) ^ l • (b i (U t ((b i ^ l) v)) - turn (ω i * t) • U t (b i ((b i ^ l) v)))‖ ≤ γ * ‖v‖ := by
      rw [norm_smul, norm_pow, turn_norm, one_pow, one_mul]
      refine (h.ticks i t ht _).trans ?_
      by_cases v0 : ‖v‖ = 0
      · have z : ‖(b i ^ l) v‖ = 0 := le_antisymm ((Foretold.pow_small small l v).trans v0.le) (norm_nonneg _)
        rw [z, v0]
      · exact mul_le_mul_of_nonneg_left (Foretold.pow_small small l v) (nonneg_of_mul_nonneg_left g0 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm v0)))
    push_cast
    linarith

omit [CompleteSpace V] in
/-- The law turns any steps of the hands by one number of size one, up to `γ` for every step. -/
theorem Runs.word [DecidableEq ι] (h : Runs U S b ω γ) (g0 : 0 ≤ γ) {t : ℝ} (ht : t ∈ S) (hY : Word b L s Y) (v : V) : ∃ q : ℂ, ‖q‖ = 1 ∧ ‖Y (U t v) - q • U t (Y v)‖ ≤ s.card * L * γ * ‖v‖ := by
  induction hY with
  | none => exact ⟨1, norm_one, by simp⟩
  | @more s i l Y hi hl hY ih =>
    obtain ⟨q, q1, hq⟩ := ih
    refine ⟨q * turn (ω i * t) ^ l, by rw [norm_mul, q1, norm_pow, turn_norm, one_pow, one_mul], ?_⟩
    have e : (b i ^ l * Y) (U t v) - (q * turn (ω i * t) ^ l) • U t ((b i ^ l * Y) v) = (b i ^ l) (Y (U t v) - q • U t (Y v)) + q • ((b i ^ l) (U t (Y v)) - turn (ω i * t) ^ l • U t ((b i ^ l) (Y v))) := by
      rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, map_sub, map_smul, smul_sub, smul_smul]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have a := (Foretold.pow_small (below (h.small i)) l (Y (U t v) - q • U t (Y v))).trans hq
    have c : ‖q • ((b i ^ l) (U t (Y v)) - turn (ω i * t) ^ l • U t ((b i ^ l) (Y v)))‖ ≤ L * γ * ‖v‖ := by
      rw [norm_smul, q1, one_mul]
      refine (h.pow i ht l _).trans (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) g0) (word_small h.small hY v) (norm_nonneg _) (by positivity))
    rw [Finset.card_insert_of_notMem hi]
    push_cast
    linarith

/-- If `C` makes the state `X Φ` hardly shorter, then products of things that `C` leaves alone show nearly the same after `C`. -/
theorem same_after {C X X' : V →L[ℂ] V} (small : ∀ v, ‖C v‖ ≤ ‖v‖) (com : X * C = C * X) (com' : X' * C = C * X') {Φ : V} (one : ‖Φ‖ = 1) {η : ℝ} (e0 : 0 ≤ η) (high : ‖X Φ‖ ^ 2 - η ^ 2 ≤ ‖C (X Φ)‖ ^ 2) : ‖⟪X (C Φ), X' (C Φ)⟫_ℂ - ⟪X Φ, X' Φ⟫_ℂ‖ ≤ η * ‖X'‖ := by
  set d := adjoint C (C (X Φ)) - X Φ
  have hd : ‖d‖ ≤ η := by
    refine le_of_sq_le_sq ?_ e0
    have n : ‖adjoint C (C (X Φ))‖ ≤ ‖C (X Φ)‖ := by
      have : ‖adjoint C‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact small v
      exact below this _
    have x : RCLike.re ⟪adjoint C (C (X Φ)), X Φ⟫_ℂ = ‖C (X Φ)‖ ^ 2 := by rw [adjoint_inner_left, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [show d = adjoint C (C (X Φ)) - X Φ from rfl, @norm_sub_sq ℂ, x]
    have := pow_le_pow_left₀ (norm_nonneg _) n 2
    linarith
  have e : ⟪X (C Φ), X' (C Φ)⟫_ℂ - ⟪X Φ, X' Φ⟫_ℂ = ⟪d, X' Φ⟫_ℂ := by
    rw [show d = adjoint C (C (X Φ)) - X Φ from rfl, inner_sub_left, adjoint_inner_left, ← ContinuousLinearMap.mul_apply X, com, ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply X', com', ContinuousLinearMap.mul_apply]
  rw [e]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul hd ?_ (norm_nonneg _) e0)
  simpa [one] using X'.le_opNorm Φ

omit [CompleteSpace V] in
/-- Two states that are near each other show nearly the same. -/
theorem near_same {X X' : V →L[ℂ] V} {u v : V} {q : ℂ} (q1 : ‖q‖ = 1) (u1 : ‖u‖ ≤ 1) (v1 : ‖v‖ ≤ 1) {η : ℝ} (h : ‖u - q • v‖ ≤ η) : ‖⟪X u, X' u⟫_ℂ - ⟪X v, X' v⟫_ℂ‖ ≤ 2 * η * ‖X‖ * ‖X'‖ := by
  have qq : ⟪X (q • v), X' (q • v)⟫_ℂ = ⟪X v, X' v⟫_ℂ := by
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, q1]
    simp
  have e : ⟪X u, X' u⟫_ℂ - ⟪X v, X' v⟫_ℂ = ⟪X (u - q • v), X' u⟫_ℂ + ⟪X (q • v), X' (u - q • v)⟫_ℂ := by
    rw [← qq, map_sub, map_sub, inner_sub_left, inner_sub_right]
    ring
  have η0 : 0 ≤ η := (norm_nonneg _).trans h
  have le : ∀ (C : V →L[ℂ] V) (a : V) (r : ℝ), ‖a‖ ≤ r → ‖C a‖ ≤ ‖C‖ * r := fun C a r ha => (C.le_opNorm a).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have qv : ‖q • v‖ ≤ 1 := by rw [norm_smul, q1, one_mul]; exact v1
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have a : ‖⟪X (u - q • v), X' u⟫_ℂ‖ ≤ ‖X‖ * η * (‖X'‖ * 1) := (norm_inner_le_norm _ _).trans (mul_le_mul (le X _ _ h) (le X' _ _ u1) (norm_nonneg _) (by positivity))
  have c : ‖⟪X (q • v), X' (u - q • v)⟫_ℂ‖ ≤ ‖X‖ * 1 * (‖X'‖ * η) := (norm_inner_le_norm _ _).trans (mul_le_mul (le X _ _ qv) (le X' _ _ h) (norm_nonneg _) (by positivity))
  linarith

/-- **Every state that hardly changes is a mixture of histories in which every clock goes on.** Take any finite set `s` of clocks, each with its own rate. The law may turn them unevenly, up to `γ`, and may change the state, up to `ρ`. Let the clocks have enough energy: any steps of the hands, each made fewer than `L` times, find something, except with a chance of at most `ε ^ 2`. Then `Φ` is a mixture of histories. In each of them every clock shows its position up to `x + γ` at every time in `S`. -/
theorem Runs.mixture [DecidableEq ι] (h : Runs U S b ω γ) (g0 : 0 ≤ γ) {Φ : V} (one : ‖Φ‖ = 1) {ρ : ℝ} (r0 : 0 ≤ ρ) (rest : ∀ t ∈ S, ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U t Φ - p • Φ‖ ≤ ρ) (hL : L ≠ 0) {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (high : ∀ Y, Word b L s Y → 1 - ε ^ 2 ≤ ‖Y Φ‖ ^ 2) {x : ℝ} (x0 : 0 < x) :
    Mixture U S b ω s L Φ (x + γ) (ε + 2 * (ρ + s.card * L * γ) + 4 * s.card / (L * x ^ 2)) := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have com : ∀ i j, Commute (b i) (b j) := h.others
  obtain ⟨J, _, χ, w, w1, -, chance, near, seen⟩ := compared (p := fun _ => (1 : V →L[ℂ] V)) (q := b) (fun i => single (h.small i)) (fun i j => by rw [alone, alone]; exact com i j) hL Φ s
  simp only [alone] at near seen
  rw [one, one_pow] at chance
  simp only [one, one_pow, mul_one] at near
  classical
  -- the total weight
  have total : 1 - ε ^ 2 ≤ ∑ j, ‖χ j‖ ^ 2 := by
    have := seen 1 1 1 (ε ^ 2) fun Y hY => by
      have a := high Y hY
      have b' := pow_le_pow_left₀ (norm_nonneg _) (word_small h.small hY Φ) 2
      rw [one] at b'
      rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]
      have : ((‖Y Φ‖ : ℂ) ^ 2 - 1) = ((‖Y Φ‖ ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
      show ‖(‖Y Φ‖ : ℂ) ^ 2 - 1‖ ≤ _
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have e : ∑ j, ⟪(1 : V →L[ℂ] V) (χ j), (1 : V →L[ℂ] V) (χ j)⟫_ℂ - 1 = ((∑ j, ‖χ j‖ ^ 2 - 1 : ℝ) : ℂ) := by
      push_cast
      refine congrArg (· - 1) (Finset.sum_congr rfl fun j _ => ?_)
      rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at this
    linarith [(abs_le.mp this).1]
  -- the good histories
  let good : J → Prop := fun j => χ j ≠ 0 ∧ ∀ i ∈ s, ‖b i (χ j) - w j i • χ j‖ ≤ x * ‖χ j‖
  have rare : ∑ j with ¬ good j, ‖χ j‖ ^ 2 ≤ 4 * s.card / (L * x ^ 2) := by
    have each : ∀ j ∈ Finset.univ.filter fun j => ¬ good j, ‖χ j‖ ^ 2 ≤ (x ^ 2)⁻¹ * ∑ i ∈ s, ‖b i (χ j) - w j i • χ j‖ ^ 2 := fun j hj => by
      by_cases z : χ j = 0
      · rw [z, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · have ng := (Finset.mem_filter.mp hj).2
        obtain ⟨i, hi, far⟩ : ∃ i ∈ s, x * ‖χ j‖ < ‖b i (χ j) - w j i • χ j‖ := by
          by_contra c
          push_neg at c
          exact ng ⟨z, c⟩
        rw [le_inv_mul_iff₀ (by positivity), ← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) far.le 2).trans (Finset.single_le_sum (f := fun i => ‖b i (χ j) - w j i • χ j‖ ^ 2) (fun _ _ => sq_nonneg _) hi)
    refine (Finset.sum_le_sum each).trans ?_
    rw [← Finset.mul_sum]
    have t : ∑ j with ¬ good j, ∑ i ∈ s, ‖b i (χ j) - w j i • χ j‖ ^ 2 ≤ s.card * (4 / L) := by
      refine (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans ?_
      rw [Finset.sum_comm, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ near
    refine (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq ?_
    field_simp
  have split : ∑ j with good j, ‖χ j‖ ^ 2 + ∑ j with ¬ good j, ‖χ j‖ ^ 2 = ∑ j, ‖χ j‖ ^ 2 := Finset.sum_filter_add_sum_filter_not _ _ _
  have sub : ∀ F : J → ℂ, ∑ j : {j // good j}, F j = ∑ j with good j, F j := fun F => (Finset.sum_subtype _ (fun j => by simp) F).symm
  have subr : ∀ F : J → ℝ, ∑ j : {j // good j}, F j = ∑ j with good j, F j := fun F => (Finset.sum_subtype _ (fun j => by simp) F).symm
  have ee : ε ^ 2 ≤ ε := by nlinarith
  have rg : 0 ≤ 2 * (ρ + s.card * L * γ) := by positivity
  have mass : ∀ j, ‖χ j‖ ≠ 0 → ‖whole (χ j)‖ = 1 := fun j hj => by
    have := whole_norm 1 (χ j)
    rwa [ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, inv_mul_cancel₀ hj] at this
  -- what products show
  have pairs : ∀ t ∈ S, ∀ X X' : V →L[ℂ] V, (∀ i ∈ s, X * b i = b i * X) → (∀ i ∈ s, X' * b i = b i * X') → ∀ η, 0 ≤ η → (∀ Y, Word b L s Y → ‖X Φ‖ ^ 2 - η ^ 2 ≤ ‖Y (X Φ)‖ ^ 2) →
      ‖∑ j : {j // good j}, ((‖χ j‖ ^ 2 : ℝ) : ℂ) * ⟪X (U t (whole (χ j))), X' (U t (whole (χ j)))⟫_ℂ - ⟪X Φ, X' Φ⟫_ℂ‖ ≤ ((2 * (ρ + s.card * L * γ) + 4 * s.card / (L * x ^ 2)) * ‖X‖ + η) * ‖X'‖ := by
    intro t ht X X' hX hX' η η0 hη
    have put : ∀ j, χ j ≠ 0 → ((‖χ j‖ ^ 2 : ℝ) : ℂ) * ⟪X (U t (whole (χ j))), X' (U t (whole (χ j)))⟫_ℂ = ⟪X (U t (χ j)), X' (U t (χ j))⟫_ℂ := fun j hj => by
      have n0 : (‖χ j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hj
      rw [whole, map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      push_cast
      field_simp
    have s1 : ∑ j : {j // good j}, ((‖χ j‖ ^ 2 : ℝ) : ℂ) * ⟪X (U t (whole (χ j))), X' (U t (whole (χ j)))⟫_ℂ = ∑ j with good j, ⟪X (U t (χ j)), X' (U t (χ j))⟫_ℂ := by
      rw [← sub fun j => ⟪X (U t (χ j)), X' (U t (χ j))⟫_ℂ]
      exact Finset.sum_congr rfl fun j _ => put j j.2.1
    have s2 : ∑ j with good j, ⟪X (U t (χ j)), X' (U t (χ j))⟫_ℂ = ∑ j, ⟪X (U t (χ j)), X' (U t (χ j))⟫_ℂ - ∑ j with ¬ good j, ⟪X (U t (χ j)), X' (U t (χ j))⟫_ℂ := eq_sub_of_add_eq (Finset.sum_filter_add_sum_filter_not _ _ _)
    have lost : ‖∑ j with ¬ good j, ⟪X (U t (χ j)), X' (U t (χ j))⟫_ℂ‖ ≤ 4 * s.card / (L * x ^ 2) * (‖X‖ * ‖X'‖) := by
      refine (norm_sum_le_of_le _ fun j _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right rare (by positivity)))
      have a := X.le_opNorm (U t (χ j))
      have c := X'.le_opNorm (U t (χ j))
      rw [LinearIsometryEquiv.norm_map] at a c
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul a c (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have all := seen (X * ((U t).toContinuousLinearEquiv : V →L[ℂ] V)) (X' * ((U t).toContinuousLinearEquiv : V →L[ℂ] V)) ⟪X Φ, X' Φ⟫_ℂ (2 * (ρ + s.card * L * γ) * ‖X‖ * ‖X'‖ + η * ‖X'‖) fun Y hY => by
      show ‖⟪X (U t (Y Φ)), X' (U t (Y Φ))⟫_ℂ - ⟪X Φ, X' Φ⟫_ℂ‖ ≤ _
      obtain ⟨q, q1, hq⟩ := h.word g0 ht hY Φ
      obtain ⟨p, p1, hp⟩ := rest t ht
      rw [one, mul_one] at hq
      have small := word_small h.small hY
      have len : ‖Y Φ‖ ≤ 1 := by rw [← one]; exact small Φ
      have q0 : q ≠ 0 := norm_ne_zero_iff.mp (by rw [q1]; exact one_ne_zero)
      have shift : ‖U t (Y Φ) - (q⁻¹ * p) • Y Φ‖ ≤ ρ + s.card * L * γ := by
        have e : U t (Y Φ) - (q⁻¹ * p) • Y Φ = q⁻¹ • (Y (U t Φ - p • Φ) - (Y (U t Φ) - q • U t (Y Φ))) := by
          rw [map_sub, map_smul, sub_sub_sub_cancel_left, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ q0, one_smul]
        rw [e, norm_smul, norm_inv, q1, inv_one, one_mul]
        exact (norm_sub_le _ _).trans (add_le_add ((small _).trans hp) hq)
      have a := near_same (X := X) (X' := X') (by rw [norm_mul, norm_inv, q1, p1, inv_one, one_mul]) (by rw [LinearIsometryEquiv.norm_map]; exact len) len shift
      have c := same_after small (word_com hX hY).eq (word_com hX' hY).eq one η0 (hη Y hY)
      have := norm_add_le (⟪X (U t (Y Φ)), X' (U t (Y Φ))⟫_ℂ - ⟪X (Y Φ), X' (Y Φ)⟫_ℂ) (⟪X (Y Φ), X' (Y Φ)⟫_ℂ - ⟪X Φ, X' Φ⟫_ℂ)
      rw [sub_add_sub_cancel] at this
      linarith
    have all' : ‖∑ j, ⟪X (U t (χ j)), X' (U t (χ j))⟫_ℂ - ⟪X Φ, X' Φ⟫_ℂ‖ ≤ 2 * (ρ + s.card * L * γ) * ‖X‖ * ‖X'‖ + η * ‖X'‖ := all
    rw [s1, s2, sub_right_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith
  refine ⟨{j // good j}, inferInstance, fun j => ‖χ j‖ ^ 2, fun j => whole (χ j), fun j => w j, fun j => sq_nonneg _, fun j => mass j (norm_ne_zero_iff.mpr j.2.1), fun j => w1 j, ?_, ?_, ?_, ?_, ?_⟩
  · rw [subr fun j => ‖χ j‖ ^ 2]
    have : 0 ≤ ∑ j with ¬ good j, ‖χ j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · rw [subr fun j => ‖χ j‖ ^ 2]
    linarith
  · intro j i hi t ht
    have n1 := mass j (norm_ne_zero_iff.mpr j.2.1)
    have n0 : 0 < ‖χ j‖ := norm_pos_iff.mpr j.2.1
    have a := h.ticks i t ht (whole (χ j))
    rw [n1, mul_one] at a
    have c : ‖b i (whole (χ j)) - w j i • whole (χ j)‖ ≤ x := by
      have := whole_norm (b i - w j i • 1) (χ j)
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply] at this
      rw [this, inv_mul_le_iff₀ n0, mul_comm]
      exact j.2.2 i hi
    have e : b i (U t (whole (χ j))) - (w j i * turn (ω i * t)) • U t (whole (χ j)) = (b i (U t (whole (χ j))) - turn (ω i * t) • U t (b i (whole (χ j)))) + turn (ω i * t) • U t (b i (whole (χ j)) - w j i • whole (χ j)) := by
      rw [map_sub, map_smul, smul_sub, smul_smul, mul_comm (w j i)]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, turn_norm, one_mul, LinearIsometryEquiv.norm_map]
    linarith
  · intro t ht B hB
    refine (pairs t ht 1 B (fun i _ => by rw [one_mul, mul_one]) hB ε e0 fun Y hY => ?_).trans ?_
    · rw [ContinuousLinearMap.one_apply, one, one_pow]
      exact high Y hY
    · have n1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := mul_le_of_le_one_right (show 0 ≤ 2 * (ρ + s.card * L * γ) + 4 * s.card / (L * x ^ 2) by positivity) n1
      linarith
  · intro t ht X X' hX hX' η η0 hη
    refine (pairs t ht X X' hX hX' η η0 hη).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := mul_nonneg e0 (norm_nonneg X)
    linarith

/-- **With one number `x` for all errors.** For `n` clocks `L ≥ 4 n / x ^ 3` steps are enough. -/
theorem Runs.histories [DecidableEq ι] (h : Runs U S b ω γ) (g0 : 0 ≤ γ) {Φ : V} (one : ‖Φ‖ = 1) {ρ : ℝ} (r0 : 0 ≤ ρ) (rest : ∀ t ∈ S, ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U t Φ - p • Φ‖ ≤ ρ) (hL : L ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1) (many : 4 * s.card / x ^ 3 ≤ L) (high : ∀ Y, Word b L s Y → 1 - x ^ 2 ≤ ‖Y Φ‖ ^ 2) :
    Mixture U S b ω s L Φ (x + γ) (2 * x + 2 * (ρ + s.card * L * γ)) := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  obtain ⟨J, i, c, ψ, w, c0, n1, w1, up, low, goes, shows, pairs⟩ := h.mixture g0 one r0 rest hL x0.le x1 high x0
  have k : 4 * s.card / (L * x ^ 2) ≤ x := by
    rw [div_le_iff₀ (by positivity)] at many ⊢
    linarith [show x * (L * x ^ 2) = L * x ^ 3 by ring]
  exact ⟨J, i, c, ψ, w, c0, n1, w1, up, by linarith, goes, fun t ht B hB => (shows t ht B hB).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), fun t ht X X' hX hX' η η0 hη => (pairs t ht X X' hX hX' η η0 hη).trans (mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) η) (norm_nonneg _))⟩

/-- **The hand and its reverse.** If a hand of length at most one points nearly at `w`, its reverse points nearly at the mirror image of `w`. So the hand has a nearly sharp value and is like a number. -/
theorem back {a : V →L[ℂ] V} (small : ‖a‖ ≤ 1) {ψ : V} (one : ‖ψ‖ = 1) {w : ℂ} (hw : ‖w‖ = 1) {y : ℝ} (h : ‖a ψ - w • ψ‖ ≤ y) : ‖adjoint a ψ - conj w • ψ‖ ^ 2 ≤ 2 * y := by
  have s : ‖adjoint a ψ‖ ≤ 1 := by rw [← one]; exact below (by rw [LinearIsometryEquiv.norm_map]; exact small) ψ
  have ww : conj w * w = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hw]; simp
  have e : ⟪adjoint a ψ, conj w • ψ⟫_ℂ = 1 + conj w * ⟪ψ, a ψ - w • ψ⟫_ℂ := by
    rw [inner_smul_right, adjoint_inner_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, one]
    have : conj w * (⟪ψ, a ψ⟫_ℂ - w * ((1 : ℝ) : ℂ) ^ 2) = conj w * ⟪ψ, a ψ⟫_ℂ - conj w * w := by push_cast; ring
    show _ = 1 + conj w * (⟪ψ, a ψ⟫_ℂ - w * ((1 : ℝ) : ℂ) ^ 2)
    rw [this, ww]
    ring
  have r : -y ≤ (conj w * ⟪ψ, a ψ - w • ψ⟫_ℂ).re := by
    have := Complex.abs_re_le_norm (conj w * ⟪ψ, a ψ - w • ψ⟫_ℂ)
    rw [norm_mul, RCLike.norm_conj, hw, one_mul] at this
    have c := norm_inner_le_norm (𝕜 := ℂ) ψ (a ψ - w • ψ)
    rw [one, one_mul] at c
    linarith [(abs_le.mp (this.trans (c.trans h))).1]
  have f := @norm_sub_sq ℂ V _ _ _ (adjoint a ψ) (conj w • ψ)
  rw [e, norm_smul, RCLike.norm_conj, hw, one_mul, one] at f
  have f' : ‖adjoint a ψ - conj w • ψ‖ ^ 2 = ‖adjoint a ψ‖ ^ 2 - 2 * (1 + (conj w * ⟪ψ, a ψ - w • ψ⟫_ℂ).re) + 1 ^ 2 := f
  have := pow_le_pow_left₀ (norm_nonneg _) s 2
  rw [f']
  linarith

#print axioms alone
#print axioms single
#print axioms below
#print axioms word_small
#print axioms word_com
#print axioms Runs.pow
#print axioms Runs.word
#print axioms same_after
#print axioms near_same
#print axioms Runs.mixture
#print axioms Runs.histories
#print axioms back
end Anyclocks
