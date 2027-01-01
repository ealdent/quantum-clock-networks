import Twoways
import Morewaves

/- **Any matter that never changes in light can be put into a closed universe that swings.** In `Populated` and the files after it there are closed universes with a size, with light and with matter, and their states are written down for one atom. Here the matter is anything. Given is one state of matter and light that never changes. A further wave `k` of the light and the size of the universe are added. The sum of `K` terms in which each term has one quantum more in `k`, and the size is one level higher, never changes either (`world`, `world_rests`). In its histories the light goes on, the size grows from almost nothing and shrinks again, as Friedmann's equation says, and the matter obeys Schrödinger's equation (`any_universe`). All means of quantities of the matter are those of the first state, also together with the hands of the other waves (`world_shows`). -/
namespace Anymatter
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory
open Overall OneTime Within Unfolds Matched Allwaves Inlight ContinuousLinearMap
open Histories hiding push
open Accord hiding only shown
open Stored Waveclocks Overtones Travels Anyroom
open Atomlight Truecounts Strength Truelight
open Friedmann (link link_ge)
open Populated Onestate
open Morewaves (carried all_turn)

/-- The sum that says how strongly the size is tied to the wave. -/
theorem tied_sum (M : ℕ) {K : ℕ} (K0 : K ≠ 0) : 2 * M + K + 1 / 2 - 2 * (2 * M + K + 1 / 2) / K ≤ 2 * ((K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, if i + 1 < K then link (M + i) else 0) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero K0
  have low : ∀ N : ℕ, (N : ℝ) * (2 * M + N + 1) ≤ 2 * ∑ i ∈ Finset.range N, link (M + i) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have := link_ge (M + N)
      push_cast at this ⊢
      nlinarith
  have s : ∑ i ∈ Finset.range (N + 1), (if i + 1 < N + 1 then link (M + i) else 0) = ∑ i ∈ Finset.range N, link (M + i) := by
    rw [Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero]
    exact Finset.sum_congr rfl fun i hi => if_pos (by have := Finset.mem_range.mp hi; omega)
  rw [Nat.succ_eq_add_one, s]
  have p : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr N.succ_pos
  have l := low N
  have x : 2 * (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range N, link (M + i)) = (2 * ∑ i ∈ Finset.range N, link (M + i)) / ((N + 1 : ℕ) : ℝ) := by rw [div_eq_inv_mul]; ring
  rw [x, sub_le_iff_le_add, ← add_div, le_div_iff₀ p]
  push_cast at l ⊢
  nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

section floors
variable {κ : Type*} [Countable κ] {Q W : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Matter in a universe with a size.** `Q` belongs to the matter and `W` to matter and size together. `ι m` puts the matter into a universe whose size has the level `m`. The levels of the size have the energies `-2 m`, up to a constant. `D` and `A` are the parts of the squared size, up to the level `C`: the first one does not swing, and the second one leads one level up. What the matter does, it does at each size in the same way. -/
structure Floors (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (R : ℝ → W ≃ₗᵢ[ℂ] W) (ι : ℕ → Q →L[ℂ] W) (A D : W →L[ℂ] W) (C : ℕ) : Prop where
  apart : ∀ m m' p q, ⟪ι m p, ι m' q⟫_ℂ = if m = m' then ⟪p, q⟫_ℂ else 0
  turns : ∀ m t q, R t (ι m q) = turn (2 * m * t) • ι m (P t q)
  grows : ∀ m < C, ∀ q, A (ι m q) = (link m : ℂ) • ι (m + 1) q
  stays : ∀ m ≤ C, ∀ q, D (ι m q) = ((2 * m + 3 / 2 : ℝ) : ℂ) • ι m q
  leA : ∀ x, 2 * ‖⟪x, A x⟫_ℂ‖ ≤ (⟪x, D x⟫_ℂ).re
  normA : ‖A‖ ≤ C + 2
  normD : ‖D‖ ≤ 2 * C + 3 / 2

variable {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {R : ℝ → W ≃ₗᵢ[ℂ] W} {ι : ℕ → Q →L[ℂ] W} {A D : W →L[ℂ] W} {C : ℕ} {f : κ → ℝ} {k : κ}

/-- Matter and light in a universe whose size has the level `m`. -/
noncomputable def raise (ι : ℕ → Q →L[ℂ] W) (m : ℕ) : Field κ Q →L[ℂ] Field κ W := (ι m).compLpL 2 Measure.count

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
theorem raise_at (ι : ℕ → Q →L[ℂ] W) (m : ℕ) (v : Field κ Q) (n : κ →₀ ℕ) : raise ι m v n = ι m (v n) := Measure.ae_count_iff.mp ((ι m).coeFn_compLpL v) n

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
/-- Something that is done to matter and size, seen from the matter. -/
theorem raise_beside {B : W →L[ℂ] W} {B' : Q →L[ℂ] Q} {m m' : ℕ} {c : ℂ} (h : ∀ q, B (ι m q) = c • ι m' (B' q)) (v : Field κ Q) : beside B (raise ι m v) = c • raise ι m' (beside B' v) := same fun n => by
  rw [beside_at, raise_at, h, at_smul, raise_at, beside_at]

/-- The numbers of quanta do not notice the size. -/
theorem raise_put (m : ℕ) (p : κ →₀ ℕ) (v : Field κ Q) : adjoint (take (W := W) p) (raise ι m v) = raise ι m (adjoint (take (W := Q) p) v) := same fun n => by
  by_cases h : p ≤ n
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + p := ⟨n - p, (tsub_add_cancel_of_le h).symm⟩
    rw [put_at, raise_at, raise_at, put_at]
  · rw [put_none p _ h, raise_at, put_none p _ h, map_zero]

omit [CompleteSpace Q] [CompleteSpace W] in
theorem raise_take (m : ℕ) (p : κ →₀ ℕ) (v : Field κ Q) : take (W := W) p (raise ι m v) = raise ι m (take (W := Q) p v) := same fun n => by
  rw [take_at, raise_at, raise_at, take_at]

omit [CompleteSpace Q] [CompleteSpace W] in
theorem raise_dim (m : ℕ) (k : κ) (N : ℕ) (v : Field κ Q) : dim k N (raise ι m v) = raise ι m (dim k N v) := same fun n => by
  rw [dim_at, raise_at, raise_at, dim_at, map_smul]

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
/-- Different sizes have nothing in common, and at the same size everything is as it was. -/
theorem raise_inner (h : Floors P R ι A D C) (m m' : ℕ) (v w : Field κ Q) : ⟪raise ι m v, raise ι m' w⟫_ℂ = if m = m' then ⟪v, w⟫_ℂ else 0 := by
  rw [L2.inner_def]
  simp only [raise_at, h.apart]
  split
  · rw [L2.inner_def]
  · simp

/-- **The state of the universe**, made from a state `v` of matter and light. It is an even sum of `K` terms. From term to term the wave `k` has one quantum more, and the size is one level higher. -/
noncomputable def world (ι : ℕ → Q →L[ℂ] W) (k : κ) (M K : ℕ) (v : Field κ Q) : Field κ W := ((√K : ℝ) : ℂ)⁻¹ • ∑ i ∈ Finset.range K, raise ι (M + i) (adjoint (take (W := Q) (Finsupp.single k i)) v)

omit [CompleteSpace W] in
/-- A sum over the terms, seen from the state. -/
theorem world_inner (h : Floors P R ι A D C) (M K : ℕ) (c : ℕ → ℂ) (s : ℕ) (v w : Field κ Q) :
    ⟪world ι k M K v, ((√K : ℝ) : ℂ)⁻¹ • ∑ i ∈ Finset.range K, c i • raise ι (M + (i + s)) (adjoint (take (W := Q) (Finsupp.single k (i + s))) w)⟫_ℂ = ((K : ℂ)⁻¹ * ∑ i ∈ Finset.range K, if i + s < K then c i else 0) * ⟪v, w⟫_ℂ := by
  have q : conj (((√K : ℝ) : ℂ)⁻¹) * ((√K : ℝ) : ℂ)⁻¹ = (K : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg K), Complex.ofReal_natCast]
  have full : ∀ i : ℕ, ⟪adjoint (take (W := Q) (Finsupp.single k i)) v, adjoint (take (W := Q) (Finsupp.single k i)) w⟫_ℂ = ⟪v, w⟫_ℂ := fun i => by
    rw [adjoint_inner_left, ← ContinuousLinearMap.mul_apply, show take (W := Q) (Finsupp.single k i) * adjoint (take (W := Q) (Finsupp.single k i)) = 1 from lower_full _, ContinuousLinearMap.one_apply]
  rw [world, inner_smul_left, inner_smul_right, ← mul_assoc, q, inner_sum, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, sum_inner, Finset.sum_congr rfl fun j _ => raise_inner h (M + j) (M + (i + s)) _ _]
  simp only [add_right_inj]
  rw [Finset.sum_ite_eq']
  by_cases l : i + s < K
  · rw [if_pos (Finset.mem_range.mpr l), if_pos l, full]
  · rw [if_neg fun e => l (Finset.mem_range.mp e), if_neg l, mul_zero, zero_mul]

omit [CompleteSpace W] in
theorem world_one (h : Floors P R ι A D C) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) (v w : Field κ Q) : ⟪world ι k M K v, world ι k M K w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have e := world_inner (k := k) h M K (fun _ => 1) 0 v w
  have b : ∑ i ∈ Finset.range K, (if i + 0 < K then (1 : ℂ) else 0) = K := by
    rw [Finset.sum_congr rfl fun i hi => if_pos (by rw [add_zero]; exact Finset.mem_range.mp hi), Finset.sum_const, Finset.card_range, nsmul_one]
  simp only [one_smul, add_zero] at e
  simp only [add_zero] at b
  rw [b, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr K0), one_mul] at e
  exact e

omit [CompleteSpace W] in
theorem world_norm (h : Floors P R ι A D C) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) (v : Field κ Q) : ‖world ι k M K v‖ = ‖v‖ := by
  have e := world_one (k := k) h M K0 v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have : ‖world ι k M K v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast e
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

omit [CompleteSpace W] in
/-- What does not touch the wave `k` and the size, is done to the matter and to the other waves. -/
theorem world_goes {X : Field κ W →L[ℂ] Field κ W} {X' : Field κ Q →L[ℂ] Field κ Q} (h1 : ∀ m v, X (raise ι m v) = raise ι m (X' v)) (h2 : ∀ i v, X' (adjoint (take (W := Q) (Finsupp.single k i)) v) = adjoint (take (W := Q) (Finsupp.single k i)) (X' v)) (M K : ℕ) (v : Field κ Q) : X (world ι k M K v) = world ι k M K (X' v) := by
  rw [world, map_smul, map_sum, world]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [h1, h2]

/-- A quantity of the matter, together with `m` quanta that are put into a wave `l`, has the same mean in the state of the universe as in the state of matter and light. -/
theorem world_tells (h : Floors P R ι A D C) (B : W →L[ℂ] W) (B' : Q →L[ℂ] Q) (fits : ∀ m q, B (ι m q) = ι m (B' q)) (k l : κ) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) (m : ℕ) (v : Field κ Q) :
    ⟪world ι k M K v, adjoint (take (W := W) (Finsupp.single l m)) (beside B (world ι k M K v))⟫_ℂ = ⟪v, adjoint (take (W := Q) (Finsupp.single l m)) (beside B' v)⟫_ℂ := by
  have h1 : ∀ (m' : ℕ) (x : Field κ Q), adjoint (take (W := W) (Finsupp.single l m)) (beside B (raise ι m' x)) = raise ι m' (adjoint (take (W := Q) (Finsupp.single l m)) (beside B' x)) := fun m' x => by
    rw [raise_beside (B' := B') (m' := m') (c := 1) (fun q => by rw [fits, one_smul]), one_smul, raise_put]
  have h2 : ∀ (i : ℕ) (x : Field κ Q), adjoint (take (W := Q) (Finsupp.single l m)) (beside B' (adjoint (take (W := Q) (Finsupp.single k i)) x)) = adjoint (take (W := Q) (Finsupp.single k i)) (adjoint (take (W := Q) (Finsupp.single l m)) (beside B' x)) := fun i x =>
    (congrArg (adjoint (take (W := Q) (Finsupp.single l m))) (DFunLike.congr_fun (beside_put (κ := κ) B' (Finsupp.single k i)).eq x)).trans (DFunLike.congr_fun (put_com (W := Q) (Finsupp.single l m) (Finsupp.single k i)).eq (beside B' x))
  have g : adjoint (take (W := W) (Finsupp.single l m)) (beside B (world ι k M K v)) = world ι k M K (adjoint (take (W := Q) (Finsupp.single l m)) (beside B' v)) :=
    world_goes (ι := ι) (k := k) (X := adjoint (take (W := W) (Finsupp.single l m)) ∘L beside B) (X' := adjoint (take (W := Q) (Finsupp.single l m)) ∘L beside B') h1 h2 M K v
  rw [g, world_one h M K0]

omit [CompleteSpace W] in
/-- The energy that stands against the size, in the state. -/
theorem world_stay (h : Floors P R ι A D C) {M K : ℕ} (K0 : K ≠ 0) (cap : M + K ≤ C) {v : Field κ Q} (one : ‖v‖ = 1) : ⟪world ι k M K v, beside D (world ι k M K v)⟫_ℂ = ((2 * M + K + 1 / 2 : ℝ) : ℂ) := by
  have e : beside (κ := κ) D (world ι k M K v) = ((√K : ℝ) : ℂ)⁻¹ • ∑ i ∈ Finset.range K, ((2 * ((M + i : ℕ) : ℝ) + 3 / 2 : ℝ) : ℂ) • raise ι (M + (i + 0)) (adjoint (take (W := Q) (Finsupp.single k (i + 0))) v) := by
    rw [world, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [raise_beside (B' := 1) (m' := M + i) (c := ((2 * ((M + i : ℕ) : ℝ) + 3 / 2 : ℝ) : ℂ)) fun q => by rw [h.stays _ (by have := Finset.mem_range.mp hi; omega), ContinuousLinearMap.one_apply], show beside (κ := κ) (1 : Q →L[ℂ] Q) = 1 from Uneventful.beside_one, ContinuousLinearMap.one_apply, add_zero]
  rw [e, world_inner h, Finset.sum_congr rfl fun i hi => if_pos (by rw [add_zero]; exact Finset.mem_range.mp hi), ← Complex.ofReal_sum, inner_self_eq_norm_sq_to_K, one]
  have s : ∀ K : ℕ, ∑ i ∈ Finset.range K, (2 * ((M + i : ℕ) : ℝ) + 3 / 2) = K * (2 * M + K + 1 / 2) := fun K => by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [s, Complex.ofReal_mul, Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr K0), one_mul]
  simp

/-- **How strongly the size is tied to the wave `k`**: nearly as strongly as possible. -/
theorem world_tied (h : Floors P R ι A D C) {M K : ℕ} (K0 : K ≠ 0) (cap : M + K ≤ C) {v : Field κ Q} (one : ‖v‖ = 1) : 2 * M + K + 1 / 2 - 2 * (2 * M + K + 1 / 2) / K ≤ 2 * (⟪hand k (world ι k M K v), beside (κ := κ) A (world ι k M K v)⟫_ℂ).re := by
  have e : adjoint (hand (W := W) k) (beside (κ := κ) A (world ι k M K v)) = ((√K : ℝ) : ℂ)⁻¹ • ∑ i ∈ Finset.range K, (link (M + i) : ℂ) • raise ι (M + (i + 1)) (adjoint (take (W := Q) (Finsupp.single k (i + 1))) v) := by
    rw [world, map_smul, map_smul, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have two : adjoint (take (W := Q) (Finsupp.single k 1)) (adjoint (take (W := Q) (Finsupp.single k i)) v) = adjoint (take (W := Q) (Finsupp.single k (i + 1))) v := by
      rw [← ContinuousLinearMap.mul_apply, ← Inlight.star_mul', take_add, ← Finsupp.single_add]
    rw [raise_beside (B' := 1) (m' := M + i + 1) (c := (link (M + i) : ℂ)) fun q => by rw [h.grows _ (by have := Finset.mem_range.mp hi; omega), ContinuousLinearMap.one_apply], show beside (κ := κ) (1 : Q →L[ℂ] Q) = 1 from Uneventful.beside_one, ContinuousLinearMap.one_apply, map_smul, hand_take, raise_put, two, add_assoc]
  rw [← adjoint_inner_right, e, world_inner h, inner_self_eq_norm_sq_to_K, one]
  have r : ((K : ℂ)⁻¹ * ∑ i ∈ Finset.range K, (if i + 1 < K then (link (M + i) : ℂ) else 0)) * ((1 : ℝ) : ℂ) ^ 2 = (((K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, if i + 1 < K then link (M + i) else 0 : ℝ) : ℂ) := by
    push_cast
    rw [one_pow, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  exact (tied_sum M K0).trans_eq (by rw [← Complex.ofReal_re ((K : ℝ)⁻¹ * _), ← r]; rfl)

section goes
variable {g : κ → Q →L[ℂ] Q} {G : κ → W →L[ℂ] W} {N : κ → ℕ} {s : Finset κ}

/-- The strength of another wave does not notice a quantum more in the wave `k`. -/
theorem dim_put {j : κ} (N : ℕ) {p : κ →₀ ℕ} (no : p j = 0) (v : Field κ Q) : dim j N (adjoint (take (W := Q) p) v) = adjoint (take (W := Q) p) (dim j N v) := same fun n => by
  by_cases h : p ≤ n
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + p := ⟨n - p, (tsub_add_cancel_of_le h).symm⟩
    rw [put_at, dim_at, dim_at, put_at, Finsupp.add_apply, no, add_zero]
  · rw [put_none p _ h, dim_at, put_none p _ h, smul_zero]

/-- What light and matter do to each other, they do at each size in the same way. -/
theorem raise_glow (fits : ∀ j m q, G j (ι m q) = ι m (g j q)) (fits' : ∀ j m q, adjoint (G j) (ι m q) = ι m (adjoint (g j) q)) (m : ℕ) (v : Field κ Q) : glow G N s (raise ι m v) = raise ι m (glow g N s v) := by
  have b : ∀ (B : W →L[ℂ] W) (B' : Q →L[ℂ] Q), (∀ q, B (ι m q) = ι m (B' q)) → ∀ v : Field κ Q, beside B (raise ι m v) = raise ι m (beside B' v) := fun B B' h v => by
    rw [raise_beside (B' := B') (m' := m) (c := 1) (fun q => by rw [h, one_smul]), one_smul]
  rw [glow, glow, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, map_add]
  simp only [strong, Inlight.star_mul', beside_star, dim_star, ContinuousLinearMap.mul_apply, hand_take]
  rw [raise_dim, raise_take, b _ _ (fits j m), b _ _ (fits' j m), raise_put, raise_dim]

/-- If the matter does not touch the wave `k`, it does not notice a quantum more in it. -/
theorem glow_put (gk : g k = 0) (i : ℕ) (v : Field κ Q) : glow g N s (adjoint (take (W := Q) (Finsupp.single k i)) v) = adjoint (take (W := Q) (Finsupp.single k i)) (glow g N s v) := by
  rw [glow, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : j = k
  · have z : beside (κ := κ) (g j) = 0 := by
      rw [e, gk]
      exact ContinuousLinearMap.ext fun x => same fun n => by rw [beside_at, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, at_zero]
    rw [z]
    simp
  · have no : (Finsupp.single k i : κ →₀ ℕ) j = 0 := Finsupp.single_eq_of_ne e
    have c1 : ∀ x : Field κ Q, take (W := Q) (Finsupp.single j 1) (adjoint (take (W := Q) (Finsupp.single k i)) x) = adjoint (take (W := Q) (Finsupp.single k i)) (take (W := Q) (Finsupp.single j 1) x) := fun x =>
      (DFunLike.congr_fun (put_take (W := Q) (lone (Ne.symm e) i 1)).eq x).symm
    have c2 : ∀ x : Field κ Q, adjoint (take (W := Q) (Finsupp.single j 1)) (adjoint (take (W := Q) (Finsupp.single k i)) x) = adjoint (take (W := Q) (Finsupp.single k i)) (adjoint (take (W := Q) (Finsupp.single j 1)) x) := fun x =>
      DFunLike.congr_fun (put_com (W := Q) (Finsupp.single j 1) (Finsupp.single k i)).eq x
    have c3 : ∀ (B : Q →L[ℂ] Q) (x : Field κ Q), beside B (adjoint (take (W := Q) (Finsupp.single k i)) x) = adjoint (take (W := Q) (Finsupp.single k i)) (beside B x) := fun B x =>
      DFunLike.congr_fun (beside_put (κ := κ) B (Finsupp.single k i)).eq x
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, map_add]
    simp only [strong, Inlight.star_mul', beside_star, dim_star, ContinuousLinearMap.mul_apply, hand_take]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact (congrArg _ ((congrArg _ (dim_put _ no v)).trans (c1 _))).trans (c3 _ _)
    · exact (congrArg _ ((congrArg _ (c3 _ v)).trans (c2 _))).trans (dim_put _ no _)

/-- Quanta that are added turn with their energy. -/
theorem put_ticks (p : κ →₀ ℕ) (t : ℝ) (v : Field κ Q) : law f P t (adjoint (take (W := Q) p) v) = turn (-energy f p * t) • adjoint (take (W := Q) p) (law f P t v) := same fun n => by
  by_cases h : p ≤ n
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + p := ⟨n - p, (tsub_add_cancel_of_le h).symm⟩
    rw [law_at, put_at, at_smul, put_at, law_at, smul_smul, ← turn_add, energy_add]
    congr 2
    ring
  · rw [law_at, put_none p _ h, at_smul, put_none p _ h, map_zero, smul_zero, smul_zero]

omit [CompleteSpace Q] [CompleteSpace W] in
theorem raise_ticks (h : Floors P R ι A D C) (m : ℕ) (t : ℝ) (v : Field κ Q) : law f R t (raise ι m v) = turn (2 * m * t) • raise ι m (law f P t v) := same fun n => by
  rw [law_at, raise_at, h.turns, at_smul, raise_at, law_at, map_smul, smul_comm]

/-- **The state of the universe never changes**, if matter and light together have the energy `2 M`, and this state of matter and light never changes. The light in the wave `k` has the energy `2` for each quantum, and one level of the size has the energy `-2`. So the terms of `world` have one energy. -/
theorem world_rests (h : Floors P R ι A D C) (two : f k = 2) (gk : g k = 0) (fits : ∀ j m q, G j (ι m q) = ι m (g j q)) (fits' : ∀ j m q, adjoint (G j) (ι m q) = ι m (adjoint (g j) q)) {U' : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (hU' : Evolves (law f P) U' fun _ => glow g N s) (hU : Evolves (law f R) U fun _ => glow G N s) {Ψ : Field κ Q} {E : ℝ} (rest : ∀ t, U' t Ψ = turn (-E * t) • Ψ) (M K : ℕ) (t : ℝ) : U t (world ι k M K Ψ) = turn ((2 * M - E) * t) • world ι k M K Ψ := by
  have ticks : ∀ (i : ℕ) (t : ℝ) (x : Field κ Q), law f R t (raise ι (M + i) (adjoint (take (W := Q) (Finsupp.single k i)) x)) = turn (2 * M * t) • raise ι (M + i) (adjoint (take (W := Q) (Finsupp.single k i)) (law f P t x)) := fun i t x => by
    rw [raise_ticks h, put_ticks, map_smul, smul_smul, ← turn_add, energy_one, two]
    congr 2
    push_cast
    ring
  have acts : ∀ (i : ℕ) (x : Field κ Q), glow G N s (raise ι (M + i) (adjoint (take (W := Q) (Finsupp.single k i)) x)) = raise ι (M + i) (adjoint (take (W := Q) (Finsupp.single k i)) (glow g N s x)) := fun i x => by
    rw [raise_glow fits fits', glow_put gk]
  have each : ∀ i : ℕ, U t (raise ι (M + i) (adjoint (take (W := Q) (Finsupp.single k i)) Ψ)) = turn ((2 * M - E) * t) • raise ι (M + i) (adjoint (take (W := Q) (Finsupp.single k i)) Ψ) := fun i => by
    have c : U t (raise ι (M + i) (adjoint (take (W := Q) (Finsupp.single k i)) Ψ)) = turn (2 * M * t) • raise ι (M + i) (adjoint (take (W := Q) (Finsupp.single k i)) (U' t Ψ)) := carried hU' hU (raise ι (M + i) ∘L adjoint (take (W := Q) (Finsupp.single k i))) (c := 2 * M) (ticks i) (fun _ x => acts i x) t Ψ
    rw [c, rest, map_smul, map_smul, smul_smul, ← turn_add]
    congr 2
    ring
  rw [world, all_turn (U t) _ _ _ _ each]

omit [CompleteSpace W] in
theorem world_sub (M K : ℕ) (v w : Field κ Q) : world ι k M K (v - w) = world ι k M K v - world ι k M K w := by
  simp only [world, map_sub, Finset.sum_sub_distrib, smul_sub]

omit [CompleteSpace W] in
theorem world_smul (M K : ℕ) (c : ℂ) (v : Field κ Q) : world ι k M K (c • v) = c • world ι k M K v := by
  simp only [world, map_smul, ← Finset.smul_sum]
  rw [smul_comm]

omit [CompleteSpace W] in
/-- The strength of another wave is as sharp in the universe as in the state of matter and light. -/
theorem world_near (h : Floors P R ι A D C) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) {j : κ} (jk : j ≠ k) (N : ℕ) (ρ : ℂ) (v : Field κ Q) : ‖dim j N (world ι k M K v) - ρ • world ι k M K v‖ = ‖dim j N v - ρ • v‖ := by
  rw [world_goes (X' := dim j N) (fun m v => raise_dim m j N v) (fun i v => dim_put N (Finsupp.single_eq_of_ne jk) v), ← world_smul, ← world_sub, world_norm h M K0]

omit [CompleteSpace W] in
/-- The wave `k` has fewer than `K` quanta, if it is empty in the state of matter and light. -/
theorem world_few {Ψ : Field κ Q} (empty : ∀ n, Ψ n ≠ 0 → n k = 0) (M K : ℕ) (n : κ →₀ ℕ) (hn : world ι k M K Ψ n ≠ 0) : n k < K := by
  by_contra no
  refine hn ?_
  rw [world, at_smul, at_sum, Finset.sum_eq_zero fun i hi => ?_, smul_zero]
  rw [raise_at]
  by_cases h : (Finsupp.single k i : κ →₀ ℕ) ≤ n
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + Finsupp.single k i := ⟨n - Finsupp.single k i, (tsub_add_cancel_of_le h).symm⟩
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at no
    have := Finset.mem_range.mp hi
    have z : Ψ n' = 0 := by
      by_contra z
      have := empty n' z
      omega
    rw [put_at, z, map_zero]
  · rw [put_none _ _ h, map_zero]

omit [CompleteSpace W] in
theorem world_faint (h : Floors P R ι A D C) {Ψ : Field κ Q} (one : ‖Ψ‖ = 1) (empty : ∀ n, Ψ n ≠ 0 → n k = 0) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) (N : ℕ) : ‖dim k N (world ι k M K Ψ) - ((0 : ℝ) : ℂ) • world ι k M K Ψ‖ ≤ √(K / N) := by
  refine (dim_near _ k N (δ := √(K / N)) fun n hn => ?_).trans (by rw [world_norm h M K0, one, mul_one])
  have r := root_step N 0 (n k)
  rw [zero_add, show root N 0 = 0 by simp [root]] at r
  exact r.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by exact_mod_cast (world_few empty M K n hn).le) (Nat.cast_nonneg _)))

/-- **The size follows the wave `k` in every mixture that shows enough.** -/
theorem world_follows (h : Floors P R ι A D C) {M K : ℕ} (K0 : K ≠ 0) (cap : M + K ≤ C) {Ψ : Field κ Q} (unit : ‖Ψ‖ = 1) {Φ : Field κ W} (hΦ : Φ = world ι k M K Ψ) {J : Type*} [Fintype J] {φ : J → Field κ W} {z : J → ℂ} (z1 : ∀ j, ‖z j‖ = 1) (one : ∑ j, ‖φ j‖ ^ 2 = 1) {y ν E : ℝ} (y0 : 0 ≤ y) (ν0 : 0 ≤ ν) (hE : E = 2 * M + K + 1 / 2) (goes : ∑ j, ‖hand k (φ j) - z j • φ j‖ ^ 2 ≤ y ^ 2)
    (shows : ∀ X : Field κ W →L[ℂ] Field κ W, (∀ i ∈ s, X * adjoint (hand (W := W) i) = adjoint (hand (W := W) i) * X) → ‖∑ j, ⟪φ j, X (φ j)⟫_ℂ - ⟪Φ, X Φ⟫_ℂ‖ ≤ 2 * ν * ‖X‖) :
    |∑ j, shown D (φ j) - E| ≤ 2 * ν * (2 * C + 3 / 2) ∧ ∑ j, ‖2 * ⟪φ j, beside A (φ j)⟫_ℂ - z j * (shown D (φ j) : ℂ)‖ ≤ √(2 * (E + 2 * ν * (2 * C + 3 / 2)) * (2 * E / K + 2 * (2 * ν * (C + 2)) + 2 * (y * (C + 2)) + 2 * ν * (2 * C + 3 / 2))) := by
  have alone : ‖∑ j, ⟪φ j, beside D (φ j)⟫_ℂ - ⟪Φ, beside D Φ⟫_ℂ‖ ≤ 2 * ν * ‖D‖ :=
    (shows (beside D) fun i _ => by rw [hand_take]; exact (beside_put D _).eq).trans (mul_le_mul_of_nonneg_left (beside_norm D) (by positivity))
  have meanD : |∑ j, shown D (φ j) - E| ≤ 2 * ν * (2 * C + 3 / 2) := by
    have s := alone.trans (mul_le_mul_of_nonneg_left h.normD (by positivity))
    rw [hΦ, world_stay h K0 cap unit] at s
    have r := (Complex.abs_re_le_norm _).trans s
    rwa [Complex.sub_re, Complex.re_sum, Complex.ofReal_re, ← hE] at r
  have bothA := (Twoways.hands_show ν0 shows A k).trans (mul_le_mul_of_nonneg_left h.normA (by positivity))
  simp only [adjoint_inner_right] at bothA
  exact ⟨meanD, locked (κ := κ) (lift h.leA) z1 one y0 h.normA goes bothA (F := E) (e := 2 * E / K) meanD (by rw [hE, hΦ]; exact world_tied h K0 cap unit)⟩

end goes

end floors
section lives
variable {κ : Type*} [Countable κ]

/-- **What happens in a closed universe with any matter.** The state `Φ` is a mixture of the histories `χ j`. `S` is the squared size. It consists of `D`, which does not swing, and of `A` and its adjoint, which do. `E` is the mean of the squared size in the state itself, where it never changes. All statements hold for all times `t` from zero to `T` and up to the error `ε`, and the time `t` is the same in all of them. -/
structure Lives {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (f : κ → ℝ) (k : κ) (s : Finset κ) (S A D : W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (Φ : Field κ W) (T E ε : ℝ) {J : Type} [Fintype J] (χ : J → Field κ W) (w : J → κ → ℂ) : Prop where
  /-- In each history every wave has a position on its circle at the time zero. -/
  phases : ∀ j i, ‖w j i‖ = 1
  /-- The chances of the histories add up to one. -/
  chances : ∑ j, ‖χ j‖ ^ 2 = 1
  /-- Taken together, the histories show at every time what the state shows, for everything that leaves the reversed hands of the waves of `s` alone. This is everything that belongs to size, matter and other waves, and also the products of the reversed hands with such quantities. The numbers of quanta in the waves of `s` are not among them. -/
  same : ∀ t, 0 ≤ t → t ≤ T → ∀ X : Field κ W →L[ℂ] Field κ W, (∀ i ∈ s, X * adjoint (hand (W := W) i) = adjoint (hand (W := W) i) * X) → ‖∑ j, ⟪U t (χ j), X (U t (χ j))⟫_ℂ - ⟪Φ, X Φ⟫_ℂ‖ ≤ ε * ‖X‖
  /-- The waves of `s` go on, each at its own frequency. -/
  light : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∑ j, ‖hand i (U t (χ j)) - (w j i * turn (-f i * t)) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  /-- The squared size is its mean in this history times `1 + cos`. It grows from almost nothing, shrinks again to almost nothing, and the wave `k` shows how far this has gone. -/
  size : ∀ t, 0 ≤ t → t ≤ T → ∑ j, |shown S (U t (χ j)) - shown D (U t (χ j)) * (1 + (w j k * turn (-2 * t)).re)| ≤ ε * E
  /-- In each history the size swings nearly as far as it can. -/
  full : ∀ t, 0 ≤ t → t ≤ T → ∑ j, √(shown D (U t (χ j)) ^ 2 - reach A (U t (χ j)) ^ 2) ≤ ε * E

/-- **Any matter in a closed universe.** `Ψ` is a state of any matter `Q` and of light. The law `U'` of the two only turns it: it never changes. The matter acts on the waves of `s` in any way `g`. Put them into a universe with a size and with a further wave `k`, which does not touch the matter. Then there is a state `world` of the whole that never changes. The size is tied to the wave `k`, and it swings in the histories. The numbers `K`, `N₀` and `δ` depend only on the time `T`, the strength `a` and the error `ε`. -/
theorem world_lives [DecidableEq κ] {T a ε : ℝ} (T0 : 0 ≤ T) (a0 : 0 ≤ a) (e0 : 0 < ε) : ∃ (K N₀ : ℕ) (δ : ℝ), K ≠ 0 ∧ 0 < δ ∧ ∀ {Q W : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {k : κ} {s : Finset κ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {R : ℝ → W ≃ₗᵢ[ℂ] W} {ι : ℕ → Q →L[ℂ] W} {A D : W →L[ℂ] W} {g : κ → Q →L[ℂ] Q} {G : κ → W →L[ℂ] W} {N : κ → ℕ} {M : ℕ} {U' : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Ψ : Field κ Q} {ρ : κ → ℝ},
    Floors P R ι A D (M + K) → (∀ j m q, G j (ι m q) = ι m (g j q)) → (∀ j m q, adjoint (G j) (ι m q) = ι m (adjoint (g j) q)) → f k = 2 → k ∈ s → g k = 0 → ∑ j ∈ s, ‖G j‖ ≤ a → (∀ j ∈ s, N₀ ≤ N j) → Evolves (law f P) U' (fun _ => glow g N s) → Evolves (law f R) U (fun _ => glow G N s) →
    ‖Ψ‖ = 1 → (∀ t, U' t Ψ = turn (-(2 * M) * t) • Ψ) → (∀ n, Ψ n ≠ 0 → n k = 0) → ρ k = 0 → (∀ j, |ρ j| ≤ 1) → (∀ j ∈ s, j ≠ k → ‖dim j (N j) Ψ - (ρ j : ℂ) • Ψ‖ ≤ δ) →
    (∀ t, U t (world ι k M K Ψ) = world ι k M K Ψ) ∧ ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), Lives f k s (D + (A + adjoint A)) A D U (world ι k M K Ψ) T (2 * M + K + 1 / 2) ε χ w ∧
      ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive G (fun i => -f i) s fun i => ρ i * w j i)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2 := by
  obtain ⟨q, K, L, N₀, c0, c1, c2, c5, c3, c4, K0, L0, N0, n1, n2, n3, n4, n5⟩ := Oneatom.numbers (T := T) a0 e0
  have N1 : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero N0
  have K1 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero K0
  refine ⟨K, N₀, √(K : ℝ) * √(1 / N₀), K0, by positivity, fun {Q W} _ _ _ _ _ _ {f k s P R ι A D g G N M U' U Ψ ρ} h fits fits' two hk gk hG big hU' hU one rest' empty ρk ρ1 near => ?_⟩
  have rest : ∀ t, U t (world ι k M K Ψ) = world ι k M K Ψ := fun t => by
    rw [world_rests h two gk fits fits' hU' hU rest' M K t, sub_self, zero_mul, show turn 0 = 1 by simp [turn], one_smul]
  refine ⟨rest, ?_⟩
  have big' : ∀ j ∈ s, (N₀ : ℝ) ≤ N j := fun j hj => by exact_mod_cast big j hj
  have hη : ∀ j ∈ s, √(1 / (N j : ℝ)) ≤ √(1 / N₀) := fun j hj => Real.sqrt_le_sqrt (one_div_le_one_div_of_le N1 (big' j hj))
  have near' : ∀ j ∈ s, ‖dim j (N j) (world ι k M K Ψ) - (ρ j : ℂ) • world ι k M K Ψ‖ ≤ √(K : ℝ) * √(1 / N₀) := fun j hj => by
    by_cases e : j = k
    · rw [e, ρk]
      refine (world_faint h one empty M K0 (N k)).trans ?_
      rw [div_eq_mul_one_div, Real.sqrt_mul (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hη k hk) (Real.sqrt_nonneg _)
    · rw [world_near h M K0 e]
      exact near j hj e
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := sharp_light G N s hU (Φ := world ι k M K Ψ) (by rw [world_norm h M K0, one]) (fun t => ⟨1, by rw [one_smul]; exact rest t⟩) L0 hη (Real.sqrt_nonneg _) T0 ρ1 (by positivity) near' hG rfl rfl rfl
  set ν : ℝ := T * (a * (2 * (L * √(1 / N₀)))) with hν
  set y : ℝ := 2 / √(L : ℝ) + 2 * ν with hy
  have ν0 : 0 ≤ ν := by positivity
  have y0 : 0 ≤ y := by positivity
  have y2 : y ≤ 2 * q := by linarith
  obtain ⟨s0, s3, -⟩ := Alltogether.estimates (K := K) (M := M) (C := ((M + K : ℕ) : ℝ)) (E := 2 * M + K + 1 / 2) c0 c1 c2 e0 (Nat.cast_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero K0) n1 (by push_cast; ring) rfl ν0 y0 n3 y2
  have s1 : √(68 * q) * (2 * M + K + 1 / 2) ≤ ε * (2 * M + K + 1 / 2) := mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨e0.le, c2⟩) (by positivity)
  have s4 : 4 * √(68 * q) ≤ ε ^ 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (sq_nonneg ε)).2
    have e4 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
    rw [mul_pow, Real.sq_sqrt (by positivity), e4]
    linarith
  have len : ∀ t, ∑ j, ‖U t (χ j)‖ ^ 2 = 1 := fun t => by simpa only [LinearIsometryEquiv.norm_map] using sum
  have turned : ∀ t j, ‖w j k * turn (-2 * t)‖ = 1 := fun t j => by rw [norm_mul, w1, turn_norm, one_mul]
  have follows := fun t t0 tT => world_follows h K0 le_rfl one rfl (turned t) (len t) y0 ν0 rfl (by have := (all t t0 tT).1 k hk; rwa [two] at this) (all t t0 tT).2.2.1
  refine ⟨J, i, χ, w, ⟨w1, sum, fun t t0 tT X hX => ((all t t0 tT).2.2.1 X hX).trans (mul_le_mul_of_nonneg_right (by linarith) X.opNorm_nonneg), fun t t0 tT i hi => ((all t t0 tT).1 i hi).trans (pow_le_pow_left₀ y0 (by linarith) 2), fun t t0 tT => ((Finset.sum_le_sum fun j _ => as_seen A D (U t (χ j)) _).trans (follows t t0 tT).2).trans (s0.trans s1), fun t t0 tT => ?_⟩, fun t t0 tT m hm => ?_⟩
  · refine Oneatom.misses (r := fun j => reach A (U t (χ j))) (d := fun j => ‖2 * ⟪U t (χ j), beside A (U t (χ j))⟫_ℂ - w j k * turn (-2 * t) * (shown D (U t (χ j)) : ℂ)‖) (fun j => mul_nonneg zero_le_two (norm_nonneg _)) (fun j => lift h.leA (U t (χ j))) (fun j => ?_) (by positivity) e0.le ?_ ((follows t t0 tT).2.trans s0) s4
    · have pos : 0 ≤ shown D (U t (χ j)) := (mul_nonneg zero_le_two (norm_nonneg _)).trans (lift h.leA (U t (χ j)))
      have n : ‖w j k * turn (-2 * t) * (shown D (U t (χ j)) : ℂ)‖ = shown D (U t (χ j)) := by rw [norm_mul, turned, Complex.norm_real, Real.norm_of_nonneg pos, one_mul]
      have m : ‖2 * ⟪U t (χ j), beside (κ := κ) A (U t (χ j))⟫_ℂ‖ = reach A (U t (χ j)) := by rw [norm_mul, Complex.norm_ofNat, reach]
      have := norm_sub_norm_le (w j k * turn (-2 * t) * (shown D (U t (χ j)) : ℂ)) (2 * ⟪U t (χ j), beside (κ := κ) A (U t (χ j))⟫_ℂ)
      rwa [n, m, norm_sub_rev] at this
    · have := (abs_le.mp ((follows t t0 tT).1.trans s3)).2
      linarith
  refine ((all t t0 tT).2.2.2 m hm).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ t0) 2)
  have : 2 * a * (y + (√(K : ℝ) * √(1 / N₀) + L * √(1 / N₀) + 2 * ν)) ≤ 2 * a * (5 * q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end lives

section size
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- The matter in a universe whose size has the level `m`. -/
noncomputable def floor (m : ℕ) : Q →L[ℂ] Field Unit Q := LinearMap.mkContinuous
  { toFun := fun q => only (Finsupp.single () m) q
    map_add' := fun p q => by
      classical
      refine same fun n => ?_
      rw [at_add, only_at, only_at, only_at]
      split <;> simp
    map_smul' := fun c q => Friedmann.only_smul _ c q } 1 fun q => by
  rw [one_mul]
  exact (Uneventful.only_norm (Finsupp.single () m) q).le

omit [CompleteSpace Q] in
theorem floor_is [CompleteSpace Q] (m : ℕ) (q : Q) : floor m q = only (Finsupp.single () m) q := rfl

/-- **The size of `Populated` is such a size**, for any matter with any law. -/
theorem floors (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (C : ℕ) : Floors P (sizes P) floor (grow C) (stay C) C where
  apart m m' p q := by
    classical
    rw [floor_is, floor_is, only_inner, only_at]
    by_cases h : m = m'
    · rw [h, if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg fun e => h (by simpa using e), inner_zero_right]
  turns m t q := by
    rw [floor_is, floor_is, sizes, Atomlight.law_only, energy_one]
    congr 2
    ring
  grows m hm q := by rw [floor_is, floor_is, grow_only hm, Friedmann.only_smul]
  stays m hm q := by rw [floor_is, stay_only hm, Friedmann.only_smul]
  leA := size_le C
  normA := Oneatom.grow_norm C
  normD := Oneatom.stay_norm C

theorem floor_does (B : Q →L[ℂ] Q) (m : ℕ) (q : Q) : beside (κ := Unit) B (floor m q) = floor m (B q) := by rw [floor_is, floor_is, beside_only]

omit [Countable κ] in
theorem floor_back (g : κ → Q →L[ℂ] Q) (j : κ) (m : ℕ) (q : Q) : adjoint (does g j) (floor m q) = floor m (adjoint (g j) q) := by rw [does, beside_star, floor_does]

/-- **The matter and the other waves are in the universe as they were before.** `B` is a quantity of the matter. Together with `m` quanta that are put into a wave `l`, it has the same mean in the state of the universe as in the state `v` of matter and light. -/
theorem world_shows (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (k l : κ) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) (B : Q →L[ℂ] Q) (m : ℕ) (v : Field κ Q) :
    ⟪world floor k M K v, adjoint (take (W := Field Unit Q) (Finsupp.single l m)) (beside (beside B) (world floor k M K v))⟫_ℂ = ⟪v, adjoint (take (W := Q) (Finsupp.single l m)) (beside B v)⟫_ℂ :=
  world_tells (floors P 0) (beside (κ := Unit) B) B (fun m q => floor_does B m q) k l M K0 m v

end size

section universe_
variable {κ : Type*} [Countable κ]

/-- **What happens in a closed universe with any matter**, with the size and the matter apart. `P` is the law of the matter alone, `g` is what it does when a quantum is taken from a wave, and `ρ i` is the strength of the wave `i`. The state `Φ` is a mixture of finitely many histories `χ j`, with a position `w j i` of each wave.

* `Lives`: the light goes on, and the universe grows from almost nothing and shrinks again. All errors are at most `ε`.
* In each history the mean of the squared size obeys Friedmann's equation `Breathes`. What is missing is the number `q j ^ 2`, which does not change, and all `q j` together are at most `ε E`.
* The matter obeys Schrödinger's equation in the waves that go on, up to the error `t ε`. -/
def Goes [DecidableEq κ] {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] (f : κ → ℝ) (k : κ) (s : Finset κ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (g : κ → Q →L[ℂ] Q) (ρ : κ → ℝ) (C : ℕ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (Φ : Field κ (Field Unit Q)) (T E ε : ℝ) {J : Type} [Fintype J] (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ) : Prop :=
  Lives f k s (square C) (grow C) (stay C) U Φ T E ε χ w ∧
    (∃ q : J → ℝ, ∑ j, q j ≤ ε * E ∧ ∀ j, 0 ≤ q j ∧ Breathes (fun t => shown (square C) (U t (χ j))) (shown (stay C) (χ j)) (q j ^ 2)) ∧
    ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → Q ≃ₗᵢ[ℂ] Q, (∀ j, Evolves P (m j) (drive g (fun i => -f i) s fun i => ρ i * w j i)) → ∑ j, ‖U t (χ j) - law f (sizes (m j)) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2

/-- **Any matter that never changes in light, in a closed universe.** `Ψ` is a state of any matter `Q` and of light. Matter and light together have the energy `2 M`, and the state never changes. The further wave `k` is empty in it and does not touch the matter. Then the state `world` of the universe with a size never changes either. In its histories the light goes on, the size obeys Friedmann's equation, and the matter obeys Schrödinger's equation. The numbers `K`, `N₀` and `δ` depend only on the time `T`, the strength `a` and the error `ε`. -/
theorem any_universe [DecidableEq κ] {T a ε : ℝ} (T0 : 0 ≤ T) (a0 : 0 ≤ a) (e0 : 0 < ε) : ∃ (K N₀ : ℕ) (δ : ℝ), K ≠ 0 ∧ 0 < δ ∧ ∀ {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {f : κ → ℝ} {k : κ} {s : Finset κ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {g : κ → Q →L[ℂ] Q} {N : κ → ℕ} {M : ℕ} {U' : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q} {U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)} {Ψ : Field κ Q} {ρ : κ → ℝ},
    f k = 2 → k ∈ s → g k = 0 → ∑ j ∈ s, ‖g j‖ ≤ a → (∀ j ∈ s, N₀ ≤ N j) → Evolves (law f P) U' (fun _ => glow g N s) → Evolves (law f (sizes P)) U (fun _ => glow (does g) N s) →
    ‖Ψ‖ = 1 → (∀ t, U' t Ψ = turn (-(2 * M) * t) • Ψ) → (∀ n, Ψ n ≠ 0 → n k = 0) → ρ k = 0 → (∀ j, |ρ j| ≤ 1) → (∀ j ∈ s, j ≠ k → ‖dim j (N j) Ψ - (ρ j : ℂ) • Ψ‖ ≤ δ) →
    (∀ t, U t (world floor k M K Ψ) = world floor k M K Ψ) ∧ ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ), Goes f k s P g ρ (M + K) U (world floor k M K Ψ) T (2 * M + K + 1 / 2) ε χ w := by
  obtain ⟨K, N₀, δ, K0, δ0, all⟩ := world_lives (κ := κ) T0 a0 e0
  refine ⟨K, N₀, δ, K0, δ0, fun {Q} _ _ _ {f k s P g N M U' U Ψ ρ} two hk gk hG big hU' hU one rest empty ρk ρ1 near => ?_⟩
  obtain ⟨r, J, i, χ, w, H, obeys⟩ := all (floors P (M + K)) (fun j m q => floor_does (g j) m q) (floor_back g) two hk gk ((Finset.sum_le_sum fun j _ => beside_norm (κ := Unit) (g j)).trans hG) big hU' hU one rest empty ρk ρ1 near
  have sum : ∑ j, √(shown (stay (M + K)) (χ j) ^ 2 - reach (grow (M + K)) (χ j) ^ 2) ≤ ε * (2 * M + K + 1 / 2) :=
    (Finset.sum_le_sum fun j _ => le_of_eq (by rw [(kept hU (M + K) (χ j) 0).1, (kept hU (M + K) (χ j) 0).2])).trans (H.full 0 le_rfl T0)
  exact ⟨r, J, i, χ, w, H, ⟨_, sum, fun j => ⟨Real.sqrt_nonneg _, Alltogether.breathes hU (M + K) (χ j)⟩⟩, fun t t0 tT m hm => obeys t t0 tT (fun j => sizes (m j)) fun j => beside_size (fun i => by rw [norm_mul, H.phases, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact ρ1 i) (hm j)⟩

end universe_

#print axioms tied_sum
#print axioms raise_at
#print axioms raise_beside
#print axioms raise_put
#print axioms raise_take
#print axioms raise_dim
#print axioms raise_inner
#print axioms world_inner
#print axioms world_one
#print axioms world_norm
#print axioms world_goes
#print axioms world_tells
#print axioms world_stay
#print axioms world_tied
#print axioms dim_put
#print axioms raise_glow
#print axioms glow_put
#print axioms put_ticks
#print axioms raise_ticks
#print axioms world_rests
#print axioms world_sub
#print axioms world_smul
#print axioms world_near
#print axioms world_few
#print axioms world_faint
#print axioms world_follows
#print axioms world_lives
#print axioms floor_is
#print axioms floors
#print axioms floor_does
#print axioms floor_back
#print axioms world_shows
#print axioms any_universe
end Anymatter
