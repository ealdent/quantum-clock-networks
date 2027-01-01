import Anystart
import Clockbeside
import Followed
import Mathlib.RingTheory.RootsOfUnity.Complex

/- **A clock inside the universe, and one law in its reading for all histories.**

`Anystart.every_start_tells_time` shows that nearly all of what a state without time says comes from histories along which the other matter obeys Schrödinger's equation. Each of these histories has a time of its own, and nothing chooses one of them. Here the other matter is a clock and a rest, and the rest is asked when the clock shows a given mark.

**What is proved.**
1. `shows`, `moves_on`: along one history the rest at a later moment and a later mark is the rest at the earlier moment and mark, moved by its own energy. The movement does not depend on the history. Here the moment of the history and the mark of the clock are tied together by the way the question is put.
2. `alone`: if the answers at one mark are added up over all moments of a history, no moment is named any more. Then the sum changes with the mark by Schrödinger's equation of the rest. The error is what the clock shows at the two ends of the history (`ends`).
3. `one_law`, `one_time`: the same for all good histories together, those in which space grows and those in which it shrinks, in the one state that belongs to any smooth start of a universe like ours with one size. The only time in this law is the mark of the clock.
4. `hand_moves`: such a clock exists for every rest. It has `m` levels, evenly spaced. `marks`: the squares of the answers at `m` evenly spaced marks add up to the square of the state. So there is a mark at which the clock shows at least the `m`-th part of all (`some_mark`, `some_all`).

To ask for the rest under the condition that a clock shows a mark is the rule of Page and Wootters, and it is put in here too. What is derived is the law that the answers obey, in an equation in which the size of space and the fields are quantum variables too, and the error.

**What this does not show.** The law says something only if the clock is tied to the size of space: it has to show the marks in question inside the histories and not at their ends. This is a property of the state. If the clock has one level only, it shows all marks equally at all moments (`Nohistory.start_free`); then the sum over a history does not change with the mark at all, and the law only says that it is nearly at rest. The answers are added up over the moments of histories that are found with packets. They are not yet a sum over a fixed region of sizes and fields; for that see `Nohistory.balance`. Two readings of the clock, one after the other, are not treated. The clock is ideal: it does not act on the rest or on the fields, its levels are evenly spaced, and it comes back to the same mark after the time `2 π / ω`. The energies of clock and rest are bounded and do not change with the size of space, as for matter at rest. How fast the clock runs is put in with its energy. The least time `t₀` for which the histories last is chosen after the clock, and it is not shown that it is longer than one step `2 π / (m ω)` of the clock. The starts are on a grid and overlap, so the sums are sums of weights. All limits of `Anystart` stay: one size for all places, finitely many fields, a positive potential, and a `K` that is not computed. -/
namespace Clockinside
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Mostof Clockbeside

variable {W Y : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- **A clock in the content.** `H` is the energy of the content, and `g` is the energy of the rest of it, without the clock. `L s` is the question "what is the rest, if the clock shows `s`". It is a bounded map of norm at most one, and it moves with the clock: its slope is `i (L s ∘ H - g ∘ L s)`. This means that the clock and the rest do not act on each other, and that the hand of the clock is moved by the energy of the clock alone. -/
structure Hand (H : W →L[ℂ] W) (g : Y →L[ℂ] Y) (L : ℝ → W →L[ℂ] Y) : Prop where
  moves : ∀ s, HasDerivAt L (Complex.I • (L s ∘L H - g ∘L L s)) s
  one : ∀ s, ‖L s‖ ≤ 1

/-- The clock can be read from any mark on. -/
theorem Hand.later {H : W →L[ℂ] W} {g : Y →L[ℂ] Y} {L : ℝ → W →L[ℂ] Y} (y : Hand H g L) (a : ℝ) : Hand H g fun s => L (a + s) :=
  ⟨fun s => (y.moves (a + s)).comp_const_add a s, fun _ => y.one _⟩

/-- A solution of Schrödinger's equation on an interval keeps its length. -/
theorem keeps {g : Y →L[ℂ] Y} (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T : ℝ} {ψ : ℝ → Y} (c : ContinuousOn ψ (Icc 0 T)) (d : ∀ s ∈ Ioo 0 T, HasDerivAt ψ (-(Complex.I • g (ψ s))) s) {s : ℝ} (hs : s ∈ Icc 0 T) : ‖ψ s‖ = ‖ψ 0‖ := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]
  have e : ∀ t ∈ Ioo 0 s, HasDerivAt (fun t => ‖ψ t‖ ^ 2) 0 t := fun t ht => by
    letI : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal ℂ Y
    refine (d t ⟨ht.1, ht.2.trans_le hs.2⟩).norm_sq.congr_deriv ?_
    have c : (⟪ψ t, g (ψ t)⟫_ℂ).im = 0 := by
      have := self (ψ t) (ψ t)
      rw [← inner_conj_symm] at this
      have := congrArg Complex.im this
      rw [Complex.conj_im] at this
      linarith
    show 2 * (⟪ψ t, -(Complex.I • g (ψ t))⟫_ℂ).re = 0
    rw [inner_neg_right, inner_smul_right, Complex.neg_re, Complex.mul_re, c, Complex.I_re]
    ring
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_slope (fun t => ‖ψ t‖ ^ 2) (fun _ => 0) h ((c.mono (Icc_subset_Icc_right hs.2)).norm.pow 2) e
  have z := (eq_div_iff (by linarith : s - 0 ≠ 0)).mp ht
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith

/-- Two solutions of Schrödinger's equation on an interval with the same start are the same. -/
theorem only {g : Y →L[ℂ] Y} (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T : ℝ} {ψ χ : ℝ → Y} (cψ : ContinuousOn ψ (Icc 0 T)) (cχ : ContinuousOn χ (Icc 0 T)) (dψ : ∀ s ∈ Ioo 0 T, HasDerivAt ψ (-(Complex.I • g (ψ s))) s) (dχ : ∀ s ∈ Ioo 0 T, HasDerivAt χ (-(Complex.I • g (χ s))) s) (e : ψ 0 = χ 0) {s : ℝ} (hs : s ∈ Icc 0 T) : ψ s = χ s := by
  have k := keeps self (ψ := fun s => ψ s - χ s) (cψ.sub cχ) (fun s hs => ((dψ s hs).sub (dχ s hs)).congr_deriv (by rw [map_sub, smul_sub]; abel)) hs
  have z : ‖ψ s - χ s‖ = 0 := by simpa [e] using k
  exact sub_eq_zero.mp (norm_eq_zero.mp z)

/-- The movement of the rest by its own energy `g`. -/
noncomputable def own [CompleteSpace Y] (g : Y →L[ℂ] Y) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) : Joined.Motion Y := Followed.driven g (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr self)

variable [CompleteSpace Y] {H : W →L[ℂ] W} {g : Y →L[ℂ] Y} {L : ℝ → W →L[ℂ] Y}

/-- **The rest follows its own law along every history.** Let the content obey Schrödinger's equation along a history, with the relative error `η`. Then the rest at the moment `s` and the mark `s` is the rest at the start and the mark zero, moved by its own energy for the time `s`. The movement `own g self` does not know the history. The mark is tied to the moment here by the way the question is put. -/
theorem shows (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (y : Hand H g L) {T η : ℝ} {x : ℝ → W} (t : Schrodinger (fun _ => H) T η x) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖L s (x s) - (own g self).go s (L 0 (x 0))‖ ≤ η * ‖x 0‖ := by
  obtain ⟨φ, cφ, dφ, φ0, near⟩ := t
  have cL : Continuous L := continuous_iff_continuousAt.mpr fun s => (y.moves s).continuousAt
  have e : L s (φ s) = (own g self).go s (L 0 (x 0)) := by
    refine only self (ψ := fun s => L s (φ s)) (χ := fun s => (own g self).go s (L 0 (x 0))) (cL.continuousOn.clm_apply cφ) ((own g self).flows _).continuousOn (fun s hs => ?_) (fun s _ => ?_) ?_ hs
    · have d : HasDerivAt (fun s => L s (φ s)) _ s := ((ContinuousLinearMap.restrictScalarsL ℂ W Y ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (y.moves s)).clm_apply (dφ s hs)
      refine d.congr_deriv ?_
      show (Complex.I • (L s ∘L H - g ∘L L s)) (φ s) + L s (-(Complex.I • H (φ s))) = -(Complex.I • g (L s (φ s)))
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_neg, map_smul, smul_sub]
      abel
    · have := Followed.driven_moves g (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr self) (L 0 (x 0)) s
      refine this.congr_deriv ?_
      rw [neg_smul]; rfl
    · show L 0 (φ 0) = (own g self).go 0 (L 0 (x 0))
      rw [φ0, (own g self).zero]
  rw [← e, ← map_sub]
  calc ‖L s (x s - φ s)‖ ≤ ‖L s‖ * ‖x s - φ s‖ := (L s).le_opNorm _
    _ ≤ 1 * (η * ‖x 0‖) := mul_le_mul (y.one s) (near s hs) (norm_nonneg _) zero_le_one
    _ = η * ‖x 0‖ := one_mul _

/-- The mark and the history go on together. Along a history the rest at the moment `s + u` and the mark `b + u` is the rest at the moment `s` and the mark `b`, moved by its own energy for the time `u`. -/
theorem moves_on (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (y : Hand H g L) {T η : ℝ} {x : ℝ → W} (t : Schrodinger (fun _ => H) T η x) {s u : ℝ} (s0 : 0 ≤ s) (u0 : 0 ≤ u) (h : s + u ≤ T) (b : ℝ) :
    ‖L (b + u) (x (s + u)) - (own g self).go u (L b (x s))‖ ≤ 2 * η * ‖x 0‖ := by
  obtain ⟨φ, cφ, dφ, φ0, near⟩ := t
  have cL : Continuous L := continuous_iff_continuousAt.mpr fun s => (y.moves s).continuousAt
  have e : L (b + u) (φ (s + u)) = (own g self).go u (L b (φ s)) := by
    have c : ContinuousOn (fun u => φ (s + u)) (Icc 0 (T - s)) := cφ.comp (continuous_const.add continuous_id).continuousOn fun u hu => ⟨add_nonneg s0 hu.1, by linarith [hu.2]⟩
    refine only self (ψ := fun u => L (b + u) (φ (s + u))) (χ := fun u => (own g self).go u (L b (φ s))) ((cL.comp (continuous_const.add continuous_id)).continuousOn.clm_apply c) ((own g self).flows _).continuousOn (fun u hu => ?_) (fun u _ => ?_) ?_ (T := T - s) ⟨u0, by linarith⟩
    · have a := (dφ (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).comp_const_add s u
      have d : HasDerivAt (fun u => L (b + u) (φ (s + u))) _ u := ((ContinuousLinearMap.restrictScalarsL ℂ W Y ℝ ℝ).hasFDerivAt.comp_hasDerivAt u ((y.moves (b + u)).comp_const_add b u)).clm_apply a
      refine d.congr_deriv ?_
      show (Complex.I • (L (b + u) ∘L H - g ∘L L (b + u))) (φ (s + u)) + L (b + u) (-(Complex.I • H (φ (s + u)))) = -(Complex.I • g (L (b + u) (φ (s + u))))
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_neg, map_smul, smul_sub]
      abel
    · have := Followed.driven_moves g (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr self) (L b (φ s)) u
      refine this.congr_deriv ?_
      rw [neg_smul]; rfl
    · show L (b + 0) (φ (s + 0)) = (own g self).go 0 (L b (φ s))
      rw [add_zero, add_zero, (own g self).zero]
  have n : ∀ r ∈ Icc 0 T, ∀ a, ‖L a (x r - φ r)‖ ≤ η * ‖x 0‖ := fun r hr a =>
    ((L a).le_opNorm _).trans ((mul_le_mul (y.one a) (near r hr) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have n1 := n (s + u) ⟨by linarith, h⟩ (b + u)
  have n2 := n s ⟨s0, by linarith⟩ b
  have split : L (b + u) (x (s + u)) - (own g self).go u (L b (x s)) = L (b + u) (x (s + u) - φ (s + u)) - (own g self).go u (L b (x s - φ s)) := by
    rw [map_sub, map_sub, map_sub, e]; abel
  rw [split]
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometry.norm_map]
  linarith

omit [CompleteSpace Y] in
/-- If two answers are near each other, so is what they say about a question. -/
theorem near_square {B : Y →L[ℂ] Y} (B1 : ‖B‖ ≤ 1) {u v : Y} {e a : ℝ} (n : ‖u - v‖ ≤ e) (v1 : ‖v‖ ≤ a) : |(⟪u, B u⟫_ℂ).re - (⟪v, B v⟫_ℂ).re| ≤ e * e + 2 * e * a := by
  have s : ⟪u, B u⟫_ℂ - ⟪v, B v⟫_ℂ = ⟪u - v, B (u - v)⟫_ℂ + ⟪u - v, B v⟫_ℂ + ⟪v, B (u - v)⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]; ring
  have b : ∀ p q : Y, ‖⟪p, B q⟫_ℂ‖ ≤ ‖p‖ * ‖q‖ := fun p q => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((B.le_opNorm q).trans (mul_le_of_le_one_left (norm_nonneg _) B1)) (norm_nonneg _))
  have d0 := norm_nonneg (u - v)
  have e0 := d0.trans n
  have a0 := (norm_nonneg v).trans v1
  rw [← Complex.sub_re, s]
  calc _ ≤ ‖⟪u - v, B (u - v)⟫_ℂ + ⟪u - v, B v⟫_ℂ + ⟪v, B (u - v)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u - v‖ * ‖u - v‖ + ‖u - v‖ * ‖v‖ + ‖v‖ * ‖u - v‖ := (norm_add₃_le).trans (add_le_add (add_le_add (b _ _) (b _ _)) (b _ _))
    _ ≤ e * e + e * a + a * e := by gcongr
    _ = e * e + 2 * e * a := by ring

omit [CompleteSpace Y] in
/-- A question is at most as large as the answer. -/
theorem at_most {B : Y →L[ℂ] Y} (B1 : ‖B‖ ≤ 1) (u : Y) : |(⟪u, B u⟫_ℂ).re| ≤ ‖u‖ ^ 2 :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((B.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) B1)) (norm_nonneg _)).trans_eq (sq _).symm))

/-- **The question at the mark `b`, with no moment.** `x` is what the state says along a history. The rest is asked with `B` at the mark `b` at the moments `0, σ, …, (N - 1) σ` of the history, and the answers are added up. So it is not said at which moment the clock shows `b`. -/
noncomputable def asked (L : ℝ → W →L[ℂ] Y) (B : Y →L[ℂ] Y) (x : ℝ → W) (σ : ℝ) (N : ℕ) (b : ℝ) : ℝ := ∑ i ∈ Finset.range N, (⟪L b (x (i * σ)), B (L b (x (i * σ)))⟫_ℂ).re

/-- The same sum, if the rest is first moved for the time `u` by its own energy. -/
noncomputable def moved (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (L : ℝ → W →L[ℂ] Y) (B : Y →L[ℂ] Y) (x : ℝ → W) (σ : ℝ) (N : ℕ) (b u : ℝ) : ℝ := ∑ i ∈ Finset.range N, (⟪(own g self).go u (L b (x (i * σ))), B ((own g self).go u (L b (x (i * σ))))⟫_ℂ).re

/-- **What the clock shows at the two ends of a history**: how much there is at the mark `b + k σ` in the first `k` moments, and at the mark `b` in the last `k` of `N`. This is small if the clock shows no mark between `b` and `b + k σ` when the history begins and when it ends. -/
noncomputable def ends (L : ℝ → W →L[ℂ] Y) (x : ℝ → W) (σ : ℝ) (N k : ℕ) (b : ℝ) : ℝ := ∑ i ∈ Finset.range k, (‖L (b + k * σ) (x (i * σ))‖ ^ 2 + ‖L b (x ((N - k + i : ℕ) * σ))‖ ^ 2)

/-- **The mark alone, for one history.** Let the content obey Schrödinger's equation along a history for the time `T`, with the relative error `η`. Ask the rest at the mark `b`, added up over all moments of the history. If the mark is moved on by `k σ`, the sum changes as Schrödinger's equation of the rest says for the time `k σ`. No moment of the history is named. The error is what the clock shows at the two ends, and a multiple of `η`. -/
theorem alone (selfH : ∀ u v, ⟪H u, v⟫_ℂ = ⟪u, H v⟫_ℂ) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (y : Hand H g L) {T η : ℝ} (η0 : 0 ≤ η) {x : ℝ → W} (t : Schrodinger (fun _ => H) T η x) {σ : ℝ} (σ0 : 0 ≤ σ) {k N : ℕ} (hk : k ≤ N) (hT : N * σ ≤ T) (b : ℝ) {B : Y →L[ℂ] Y} (B1 : ‖B‖ ≤ 1) :
    |asked L B x σ N (b + k * σ) - moved self L B x σ N b (k * σ)| ≤ ends L x σ N k b + 4 * η * (1 + 2 * η) * (N * ‖x 0‖ ^ 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [asked, moved, ends, Nat.add_sub_cancel]
  have size : ∀ s ∈ Icc 0 T, ‖x s‖ ≤ (1 + η) * ‖x 0‖ := by
    obtain ⟨φ, cφ, dφ, φ0, near⟩ := t
    intro s hs
    have a := keeps selfH cφ dφ hs
    have c := norm_add_le (x s - φ s) (φ s)
    rw [sub_add_cancel, a, φ0] at c
    linarith [near s hs]
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, P = fun i : ℕ => (⟪L (b + k * σ) (x (i * σ)), B (L (b + k * σ) (x (i * σ)))⟫_ℂ).re := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℝ, Q = fun i : ℕ => (⟪(own g self).go (k * σ) (L b (x (i * σ))), B ((own g self).go (k * σ) (L b (x (i * σ))))⟫_ℂ).re := ⟨_, rfl⟩
  have inner : ∀ i < n, |P (k + i) - Q i| ≤ 4 * η * (1 + 2 * η) * ‖x 0‖ ^ 2 := fun i hi => by
    have i0 : (0 : ℝ) ≤ i * σ := by positivity
    have le : (i : ℝ) * σ + k * σ ≤ T := by
      refine le_trans ?_ hT
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ σ0
      exact_mod_cast (by omega : i + k ≤ n + k)
    have a := moves_on self y t i0 (by positivity : (0 : ℝ) ≤ k * σ) le b
    have e : (((k + i : ℕ) : ℝ)) * σ = i * σ + k * σ := by push_cast; ring
    have v1 : ‖(own g self).go (k * σ) (L b (x (i * σ)))‖ ≤ (1 + η) * ‖x 0‖ := by
      rw [LinearIsometry.norm_map]
      exact ((L b).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (y.one b)).trans (size _ ⟨i0, le_trans (by linarith [(by positivity : (0 : ℝ) ≤ k * σ)]) le⟩))
    have c := near_square B1 a v1
    rw [hP, hQ]
    beta_reduce
    rw [e]
    exact c.trans (le_of_eq (by ring))
  have first : ∀ i, |P i| ≤ ‖L (b + k * σ) (x (i * σ))‖ ^ 2 := fun i => by rw [hP]; exact at_most B1 _
  have last : ∀ i, |Q i| ≤ ‖L b (x (i * σ))‖ ^ 2 := fun i => by
    rw [hQ]; exact (at_most B1 _).trans_eq (by rw [LinearIsometry.norm_map])
  rw [← hP, ← hQ]
  have s1 : ∑ i ∈ Finset.range (n + k), P i = ∑ i ∈ Finset.range k, P i + ∑ i ∈ Finset.range n, P (k + i) := by rw [add_comm n k, Finset.sum_range_add]
  have s2 : ∑ i ∈ Finset.range (n + k), Q i = ∑ i ∈ Finset.range n, Q i + ∑ i ∈ Finset.range k, Q (n + i) := Finset.sum_range_add _ _ _
  have s3 : ∑ i ∈ Finset.range k, P i + ∑ i ∈ Finset.range n, P (k + i) - (∑ i ∈ Finset.range n, Q i + ∑ i ∈ Finset.range k, Q (n + i)) = ∑ i ∈ Finset.range k, (P i - Q (n + i)) + ∑ i ∈ Finset.range n, (P (k + i) - Q i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  rw [s1, s2, s3]
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  · exact (abs_sub _ _).trans (add_le_add (first i) (last (n + i)))
  · calc _ ≤ ∑ _i ∈ Finset.range n, 4 * η * (1 + 2 * η) * ‖x 0‖ ^ 2 := Finset.sum_le_sum fun i hi => inner i (Finset.mem_range.mp hi)
      _ = 4 * η * (1 + 2 * η) * (n * ‖x 0‖ ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by
        have : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n k
        gcongr

/-! ### A clock with finitely many levels -/

omit [CompleteSpace Y] in
/-- The slope of a sum of fixed maps with numbers in front. -/
theorem sum_slope {m : ℕ} (c : ℂ) (p : Fin m → W →L[ℂ] Y) {f : Fin m → ℝ → ℂ} {f' : Fin m → ℂ} {s : ℝ} (h : ∀ k, HasDerivAt (f k) (f' k) s) : HasDerivAt (fun s => c • ∑ k, f k s • p k) (c • ∑ k, f' k • p k) s :=
  (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (h k).smul_const (p k)).const_smul c

/-- The rest, if the clock shows `s`. The clock has the levels `0, ω, …, (m - 1) ω`, as in `Clockbeside.joint`, and its hand is the state in which all levels are equally strong. -/
noncomputable def hand (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (m : ℕ) (ω s : ℝ) : Both m Y →L[ℂ] Y := ((1 / √m : ℝ) : ℂ) • ∑ k : Fin m, OneTime.turn (ω * (k : ℕ) * s) • PiLp.proj 2 (fun _ : Fin m => Y) k

omit [CompleteSpace Y] in
theorem hand_at (m : ℕ) (ω s : ℝ) (w : Both m Y) : hand Y m ω s w = ((1 / √m : ℝ) : ℂ) • ∑ k : Fin m, OneTime.turn (ω * (k : ℕ) * s) • w k := by
  simp [hand]

/-- Turning by the `m`-th part of a full turn adds up to zero, except for no turn at all. -/
theorem round {m : ℕ} (m0 : m ≠ 0) (k l : Fin m) : ∑ j : Fin m, (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I / m) ^ ((k : ℕ) * (j : ℕ))) * Complex.exp (2 * Real.pi * Complex.I / m) ^ ((l : ℕ) * (j : ℕ)) = if k = l then (m : ℂ) else 0 := by
  have z := Complex.isPrimitiveRoot_exp m m0
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Complex.exp (2 * Real.pi * Complex.I / m) := ⟨_, rfl⟩
  rw [← hζ] at z ⊢
  have n1 : ‖ζ‖ = 1 := z.norm'_eq_one m0
  have inv : (starRingEnd ℂ) ζ = ζ⁻¹ := (Complex.inv_eq_conj n1).symm
  have ζ0 : ζ ≠ 0 := by rintro rfl; simp at n1
  have e : ∀ j : ℕ, (starRingEnd ℂ) (ζ ^ ((k : ℕ) * j)) * ζ ^ ((l : ℕ) * j) = (ζ⁻¹ ^ (k : ℕ) * ζ ^ (l : ℕ)) ^ j := fun j => by rw [map_pow, inv, mul_pow, ← pow_mul, ← pow_mul]
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => (ζ⁻¹ ^ (k : ℕ) * ζ ^ (l : ℕ)) ^ j) m]
  split_ifs with h
  · rw [h, ← mul_pow, inv_mul_cancel₀ ζ0]; simp
  · have ne : ζ⁻¹ ^ (k : ℕ) * ζ ^ (l : ℕ) ≠ 1 := fun h' => h <| by
      have : ζ ^ (k : ℕ) = ζ ^ (l : ℕ) := by
        have h1 : ζ ^ (k : ℕ) ≠ 0 := pow_ne_zero _ ζ0
        rw [inv_pow] at h'
        field_simp at h'
        exact h'.symm
      exact Fin.ext (z.pow_inj k.2 l.2 this)
    rw [geom_sum_eq ne, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k : ℕ), mul_comm (l : ℕ), pow_mul, pow_mul, inv_pow, z.pow_eq_one]
    simp

omit [CompleteSpace Y] in
/-- **The clock always shows something.** The squares of the answers at `m` evenly spaced marks add up to the square of the state. One can begin at any mark `a`. -/
theorem marks {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) (a : ℝ) (w : Both m Y) : ∑ j : Fin m, ‖hand Y m ω (a + 2 * Real.pi * (j : ℕ) / (m * ω)) w‖ ^ 2 = ‖w‖ ^ 2 := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Complex.exp (2 * Real.pi * Complex.I / m) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin m → Y, v = fun k : Fin m => OneTime.turn (ω * (k : ℕ) * a) • w k := ⟨_, rfl⟩
  have m0' : (m : ℂ) ≠ 0 := by exact_mod_cast m0
  have ω0' : (ω : ℂ) ≠ 0 := by exact_mod_cast ω0
  have mp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero m0
  have step : ∀ j : Fin m, hand Y m ω (a + 2 * Real.pi * (j : ℕ) / (m * ω)) w = ((1 / √m : ℝ) : ℂ) • ∑ k : Fin m, ζ ^ ((k : ℕ) * (j : ℕ)) • v k := fun j => by
    rw [hand_at]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hv, hζ, smul_smul, ← Complex.exp_nat_mul]
    congr 1
    simp only [OneTime.turn]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have sq : ∀ u : Y, ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := fun u => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have vw : ∀ k : Fin m, ‖v k‖ = ‖w k‖ := fun k => by rw [hv]; simp [norm_smul, OneTime.turn, Complex.norm_exp]
  have all : ∑ j : Fin m, ⟪∑ k : Fin m, ζ ^ ((k : ℕ) * (j : ℕ)) • v k, ∑ l : Fin m, ζ ^ ((l : ℕ) * (j : ℕ)) • v l⟫_ℂ = m * ∑ k, ⟪v k, v k⟫_ℂ := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l : Fin m, ∑ j : Fin m, ζ ^ ((k : ℕ) * (j : ℕ)) * ((starRingEnd ℂ) (ζ ^ ((l : ℕ) * (j : ℕ))) * ⟪v l, v k⟫_ℂ) = if l = k then (m : ℂ) * ⟪v l, v k⟫_ℂ else 0 := fun l => by
      have e : ∀ j : Fin m, ζ ^ ((k : ℕ) * (j : ℕ)) * ((starRingEnd ℂ) (ζ ^ ((l : ℕ) * (j : ℕ))) * ⟪v l, v k⟫_ℂ) = (starRingEnd ℂ) (ζ ^ ((l : ℕ) * (j : ℕ))) * ζ ^ ((k : ℕ) * (j : ℕ)) * ⟪v l, v k⟫_ℂ := fun j => by ring
      simp only [e]
      rw [← Finset.sum_mul, hζ, round m0 l k]
      split_ifs <;> simp
    simp only [this]
    simp
  have c : ∀ j : Fin m, ‖hand Y m ω (a + 2 * Real.pi * (j : ℕ) / (m * ω)) w‖ ^ 2 = (m : ℝ)⁻¹ * ‖∑ k : Fin m, ζ ^ ((k : ℕ) * (j : ℕ)) • v k‖ ^ 2 := fun j => by
    rw [step, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt mp.le]; ring
  simp only [c]
  rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
  simp only [← vw]
  have all' : (∑ j : Fin m, ‖∑ k : Fin m, ζ ^ ((k : ℕ) * (j : ℕ)) • v k‖ ^ 2) = m * ∑ k, ‖v k‖ ^ 2 := by
    have := all
    simp only [← sq] at this
    exact_mod_cast this
  rw [all']
  field_simp

omit [CompleteSpace Y] in
/-- No mark shows more than there is. -/
theorem hand_le {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) (s : ℝ) : ‖hand Y m ω s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← marks m0 ω0 s w]
  have := Finset.single_le_sum (f := fun j : Fin m => ‖hand Y m ω (s + 2 * Real.pi * (j : ℕ) / (m * ω)) w‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero m0⟩)
  simpa using this

omit [CompleteSpace Y] in
/-- **Such a clock exists for every rest.** Put the clock with `m` levels beside any system with the energy `g`, so that they do not act on each other. Its marks move with the clock as `Hand` asks. -/
theorem hand_moves {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) (g : Y →L[ℂ] Y) : Hand (joint m g ω) g (hand Y m ω) := by
  refine ⟨fun s => ?_, hand_le m0 ω0⟩
  have d := sum_slope ((1 / √m : ℝ) : ℂ) (fun k : Fin m => PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => Y) k) fun k => Anyroom.turn_moves (ω * (k : ℕ)) s
  refine d.congr_deriv (ContinuousLinearMap.ext fun w => ?_)
  have r : (Complex.I • (hand Y m ω s ∘L joint m g ω - g ∘L hand Y m ω s)) w = Complex.I • (hand Y m ω s (joint m g ω w) - g (hand Y m ω s w)) := rfl
  have e : ∀ k : Fin m, joint m g ω w k = g (w k) + ((ω * (k : ℕ) : ℝ) : ℂ) • w k := fun _ => rfl
  have l : ∀ (c : ℂ) (f : Fin m → ℂ), (c • ∑ k : Fin m, f k • PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin m => Y) k) w = c • ∑ k, f k • w k := fun c f => by simp
  rw [r, l, hand_at, hand_at, map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib, smul_comm Complex.I, Finset.smul_sum (r := Complex.I)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e, map_smul, smul_add, add_sub_cancel_left, smul_smul, smul_smul]
  congr 1
  ring

omit [CompleteSpace Y] in
/-- **At one of the marks there is enough to ask.** For any finitely many answers there is a mark at which the clock shows at least the `m`-th part of the whole weight. -/
theorem some_mark {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) {X : Type*} (F : Finset X) (w : X → Both m Y) : ∃ a, ∑ i ∈ F, ‖w i‖ ^ 2 ≤ m * ∑ i ∈ F, ‖hand Y m ω a (w i)‖ ^ 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero m0⟩⟩
  obtain ⟨j, -, h⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) (f := fun _ : Fin m => (∑ i ∈ F, ‖w i‖ ^ 2) / m) (g := fun j : Fin m => ∑ i ∈ F, ‖hand Y m ω (0 + 2 * Real.pi * (j : ℕ) / (m * ω)) (w i)‖ ^ 2) Finset.univ_nonempty (by
    rw [Finset.sum_comm]
    simp only [marks m0 ω0 0]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast m0)])
  exact ⟨_, by rwa [div_le_iff₀' (by exact_mod_cast Nat.pos_of_ne_zero m0)] at h⟩

omit [CompleteSpace Y] in
/-- The same for answers along histories, added up over their moments: there is a mark at which the clock shows at least the `m`-th part of all. -/
theorem some_all {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) {X : Type*} (F : Finset X) (x₀ : X → ℝ → Both m Y) (σ : ℝ) (N : X → ℕ) : ∃ b, ∑ x ∈ F, ∑ i ∈ Finset.range (N x), ‖x₀ x (i * σ)‖ ^ 2 ≤ m * ∑ x ∈ F, asked (hand Y m ω) (ContinuousLinearMap.id ℂ Y) (x₀ x) σ (N x) b := by
  obtain ⟨b, hb⟩ := some_mark m0 ω0 (F.sigma fun x => Finset.range (N x)) fun i => x₀ i.1 (i.2 * σ)
  rw [Finset.sum_sigma, Finset.sum_sigma] at hb
  refine ⟨b, hb.trans (le_of_eq ?_)⟩
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  have := inner_self_eq_norm_sq (𝕜 := ℂ) (hand Y m ω b (x₀ x (i * σ)))
  exact this.symm

omit [CompleteSpace Y] in
/-- The energy of clock and rest is self-adjoint if the energy of the rest is. -/
theorem both_self (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (m : ℕ) (ω : ℝ) (u v : Both m Y) : ⟪joint m g ω u, v⟫_ℂ = ⟪u, joint m g ω v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ w : Both m Y, joint m g ω w k = g (w k) + ((ω * (k : ℕ) : ℝ) : ℂ) • w k := fun _ => rfl
  rw [e, e, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, self]

/-! ### The universe -/

section cosmos
open Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Anypart Manystarts Manytones Mostgood Everyfield Fieldhistories Allthrough Likeours Fieldexists Anystart
open Fieldenergy (join)

variable {n : ℕ}

/-- **The history that begins at `z` is followed for `j` steps.** It is a history of the universe with the content `H`. It stays in the range of sizes from `α₁` to `β₁` for the time `t`, at least `t₀`, and goes out of it at the end. The steps end less than one step before. -/
def Until (V : (Fin (n + 1) → ℝ) → ℝ) (H : W →L[ℂ] W) (α₁ β₁ t₀ τ : ℝ) (q : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) (j : ℕ) : Prop :=
  ∃ t q' p', Motion (timed V (content fun _ => H) proper) t q' p' ∧ q' 0 = z.1 ∧ p' 0 = z.2 ∧ (∀ s ∈ Icc 0 t, q' s 0 ∈ Icc α₁ β₁) ∧ (q' t 0 = α₁ ∧ 0 < p' t 0 ∨ q' t 0 = β₁ ∧ p' t 0 < 0) ∧ t₀ ≤ t ∧ j * τ ≤ t ∧ t < (j + 1) * τ ∧ ∀ s ∈ Icc 0 (j * τ), q j z s = q' s

variable {V : (Fin (n + 1) → ℝ) → ℝ} {α₁ β₁ t₀ : ℝ} {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {δ τ R η : ℝ} {q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ}

omit [CompleteSpace Y] in
/-- A good start is followed for a number of steps, and the error is measured against its weight. -/
theorem good_until {Ψ : (Fin (n + 1) → ℝ) → W} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} (τ0 : 0 ≤ τ) (l : Lives V (fun _ => H) α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ z) :
    ∃ j : ℕ, Until V H α₁ β₁ t₀ τ q z j ∧ Schrodinger (fun _ => H) (j * τ) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ z) ∧ ‖answer K R (q j) (p j) (M j) (c j) (A j) Ψ z 0‖ ^ 2 = heft K R M₀ Ψ z := by
  obtain ⟨-, t, q', p', y, q0, p0', stays, leaves, long, j, le, lt, same, -, p0, -, m0, c0, a0, time⟩ := l
  have e : answer K R (q j) (p j) (M j) (c j) (A j) Ψ z 0 = beside K R (q j z) (p j z) (M j z) (c j z) (A j z) Ψ 0 [] := by
    simp [answer, told, beside, front]
  refine ⟨j, ⟨t, q', p', y, q0, p0', stays, leaves, long, le, lt, same⟩, time, ?_⟩
  rw [e, begun_is (by rw [same 0 ⟨le_rfl, by positivity⟩, q0]) p0 m0 c0 a0, heft]

/-- **One law in the mark for all good starts together.** -/
theorem one_law (selfH : ∀ u v, ⟪H u, v⟫_ℂ = ⟪u, H v⟫_ℂ) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {Ψ : (Fin (n + 1) → ℝ) → W} (τ0 : 0 ≤ τ) (η0 : 0 ≤ η) {X : Type*} {z : X → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)} {G : Finset X} (good : ∀ x ∈ G, Lives V (fun _ => H) α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (z x)) :
    ∃ x₀ : X → ℝ → W, ∃ j : X → ℕ, (∀ x ∈ G, Until V H α₁ β₁ t₀ τ q (z x) (j x) ∧ x₀ x = answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (z x) ∧ ‖x₀ x 0‖ ^ 2 = heft K R M₀ Ψ (z x)) ∧
      ∀ L : ℝ → W →L[ℂ] Y, Hand H g L → ∀ F ⊆ G, ∀ σ, 0 ≤ σ → ∀ N : X → ℕ, (∀ x ∈ F, N x * σ ≤ j x * τ) → ∀ k : ℕ, (∀ x ∈ F, k ≤ N x) → ∀ b, ∀ B : Y →L[ℂ] Y, ‖B‖ ≤ 1 →
        |∑ x ∈ F, asked L B (x₀ x) σ (N x) (b + k * σ) - ∑ x ∈ F, moved self L B (x₀ x) σ (N x) b (k * σ)| ≤ ∑ x ∈ F, ends L (x₀ x) σ (N x) k b + 4 * η * (1 + 2 * η) * ∑ x ∈ F, N x * heft K R M₀ Ψ (z x) := by
  have h : ∀ x, ∃ j : ℕ, x ∈ G → Until V H α₁ β₁ t₀ τ q (z x) j ∧ Schrodinger (fun _ => H) (j * τ) η (answer K R (q j) (p j) (M j) (c j) (A j) Ψ (z x)) ∧ ‖answer K R (q j) (p j) (M j) (c j) (A j) Ψ (z x) 0‖ ^ 2 = heft K R M₀ Ψ (z x) := fun x => by
    by_cases hx : x ∈ G
    · obtain ⟨j, h⟩ := good_until τ0 (good x hx)
      exact ⟨j, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose j h using h
  refine ⟨fun x => answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (z x), j, fun x hx => ⟨(h x hx).1, rfl, (h x hx).2.2⟩, fun L y F sub σ σ0 N hN k hk b B B1 => ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [← (h x (sub hx)).2.2]
  exact alone selfH self y η0 (h x (sub hx)).2.1 σ0 (hk x hx) (hN x hx) b B1

/-- **One law in the reading of the clock, for all good histories together.** The universe is the one of `Anystart.every_start_tells_time`. Its other matter is a clock with `m` levels, `ω` apart, and any other system with the bounded energy `g`. They do not act on each other. Take any smooth start at one size of space. For each large `K` exactly one state has this start, it is not zero in the region that is asked, and nearly all of what it says there comes from the good starts `G`.

Now ask the rest at the mark `b` of the clock. Take any part `F` of the good histories, those in which space grows and those in which it shrinks. Follow each one as long as one likes before it leaves the range of sizes, and add up the answers over all its moments and over all histories in `F`. So it is not said where in a history the clock shows `b`. If the mark is moved on by `k σ`, the sum changes as Schrödinger's equation of the rest alone says for the time `k σ`. The only time in this law is the mark of the clock. The error is what the clock shows at the ends of the histories (`ends`), and a multiple of `η`. There is a mark at which the clock shows at least the `m`-th part of all, so the law does not speak of nothing.

The law is of use if the clock is tied to the size of space, so that it shows the marks from `b` to `b + k σ` inside the histories and not at their ends. If the clock has one level only, it shows all marks equally at all moments. Then the ends count as much as any other moments. -/
theorem one_time {m : ℕ} (m0 : m ≠ 0) {ω : ℝ} (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {U Q : (Fin n → ℝ) → ℝ} (sU : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) U) (sQ : ContDiff ℝ (2 * (n + 1) + 3 : ℕ) Q) {Λ D L k : ℝ} (U0 : ∀ f, Λ ≤ U f) (Q0 : ∀ f, 0 ≤ Q f) (D0 : 0 ≤ D) (L0 : 0 ≤ L) (Λ0 : 0 < Λ)
    {α α₁ α₂ β₂ β₁ β a₀ R₀ r : ℝ} (bend : k < Real.exp (2 * α) * Λ) (a₁ : α < α₁) (a₂ : α₁ < α₂) (w : α₂ < β₂) (b₂ : β₂ < β₁) (b₁ : β₁ < β) (h₀ : a₀ ∈ Icc α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1)
    {S : (Fin n → ℝ) → ℝ} {φ φ₁ : (Fin n → ℝ) → Both m Y} (sS : ContDiff ℝ (2 * n + 2 : ℕ) S) (sφ : ContDiff ℝ (2 * n + 2 : ℕ) φ) (sφ₁ : ContDiff ℝ (2 * n + 2 : ℕ) φ₁) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (φ f ≠ 0 ∨ φ₁ f ≠ 0))
    {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → Real.exp (3 * (β₁ - α₁)) * δ < Real.exp (4 * α) * (Real.exp (2 * α) * Λ - k) → 0 < ε → ∃ t₀, 0 < t₀ ∧ ∀ τ, 0 < τ → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
      ∃ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ Ψ₁ Ψ₂ ∧
        (∀ f, Ψ (join a₀ f) = Complex.exp (Complex.I * (K * S f : ℝ)) • φ f ∧ Ψ₁ 0 (join a₀ f) = (Complex.I * K) • Complex.exp (Complex.I * (K * S f : ℝ)) • φ₁ f) ∧
        (∀ Ψ' Ψ₁' Ψ₂', Solves univ K metric 0 0 0 0 (ours U Q D L k) (content fun _ => joint m g ω) Ψ' Ψ₁' Ψ₂' → (∀ f, Ψ' (join a₀ f) = Ψ (join a₀ f) ∧ Ψ₁' 0 (join a₀ f) = Ψ₁ 0 (join a₀ f)) → Ψ' = Ψ) ∧
        0 < ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ∧
        ∀ s₀ k₀ : Fin (n + 1) → ℝ, ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ Lives (ours U Q D L k) (fun _ => joint m g ω) α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x) ∧
          (∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K s₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Lives (ours U Q D L k) (fun _ => joint m g ω) α₁ β₁ t₀ M₀ δ τ R η q p M c A K Ψ (start K R s₀ k₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
          ∃ x₀ : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℝ → Both m Y, ∃ j : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ, (∀ x ∈ G, Until (ours U Q D L k) (joint m g ω) α₁ β₁ t₀ τ q (start K R s₀ k₀ x) (j x) ∧ x₀ x = answer K R (q (j x)) (p (j x)) (M (j x)) (c (j x)) (A (j x)) Ψ (start K R s₀ k₀ x) ∧ ‖x₀ x 0‖ ^ 2 = heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
            ∀ F ⊆ G, ∀ σ, 0 ≤ σ → ∀ N : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) → ℕ, (∀ x ∈ F, N x * σ ≤ j x * τ) →
              (∀ k : ℕ, (∀ x ∈ F, k ≤ N x) → ∀ b, ∀ B : Y →L[ℂ] Y, ‖B‖ ≤ 1 →
                |∑ x ∈ F, asked (hand Y m ω) B (x₀ x) σ (N x) (b + k * σ) - ∑ x ∈ F, moved self (hand Y m ω) B (x₀ x) σ (N x) b (k * σ)| ≤ ∑ x ∈ F, ends (hand Y m ω) (x₀ x) σ (N x) k b + 4 * η * (1 + 2 * η) * ∑ x ∈ F, N x * heft K R M₀ Ψ (start K R s₀ k₀ x)) ∧
              ∃ b, ∑ x ∈ F, ∑ i ∈ Finset.range (N x), ‖x₀ x (i * σ)‖ ^ 2 ≤ m * ∑ x ∈ F, asked (hand Y m ω) (ContinuousLinearMap.id ℂ Y) (x₀ x) σ (N x) b := by
  obtain ⟨R, c₀, R0', c0, H⟩ := every_start_tells_time sU sQ U0 Q0 D0 L0 Λ0 (h := fun _ => joint m g ω) contDiff_const (fun _ => both_self self m ω) bend a₁ a₂ w b₂ b₁ h₀ R0 hr sS sφ sφ₁ some even₀ wide
  refine ⟨R, c₀, R0', c0, fun δ ε δ0 few ε0 => ?_⟩
  obtain ⟨t₀, t0, H⟩ := H δ ε δ0 few ε0
  refine ⟨t₀, t0, fun τ τ0 => ?_⟩
  obtain ⟨q, p, M, c, A, H⟩ := H τ τ0
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, H⟩ := H η η0
  refine ⟨K₀, K1, fun K hK => ?_⟩
  obtain ⟨Ψ, Ψ₁, Ψ₂, so, st, single, pos, H⟩ := H K hK
  refine ⟨Ψ, Ψ₁, Ψ₂, so, st, single, pos, fun s₀ k₀ => ?_⟩
  obtain ⟨G, hG, sum, rest⟩ := H s₀ k₀
  obtain ⟨x₀, j, hj, law⟩ := one_law (both_self self m ω) self τ0.le η0.le fun x hx => (hG x hx).2
  exact ⟨G, hG, sum, rest, x₀, j, hj, fun F sub σ σ0 N hN => ⟨fun k hk b B B1 => law _ (hand_moves m0 ω0 g) F sub σ σ0 N hN k hk b B B1, some_all m0 ω0 F x₀ σ N⟩⟩

end cosmos

#print axioms Hand.later
#print axioms keeps
#print axioms only
#print axioms shows
#print axioms moves_on
#print axioms near_square
#print axioms at_most
#print axioms alone
#print axioms sum_slope
#print axioms hand_at
#print axioms round
#print axioms marks
#print axioms hand_le
#print axioms hand_moves
#print axioms some_mark
#print axioms some_all
#print axioms both_self
#print axioms good_until
#print axioms one_law
#print axioms one_time
end Clockinside
