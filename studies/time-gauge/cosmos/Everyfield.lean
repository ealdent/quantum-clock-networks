import Mostgravity

/- **A universe with one size and any fields that act on each other: its equation, and why its size never stands still.**

The universe has one size `exp a` for all places, `a = q 0`, and a field `q x.succ` at each of `n` places. The equation without time is `K⁻² (-Ψ_aa + ∑ Ψ_xx) = V Ψ + 2 K⁻¹ E Ψ` (`law`). `V` is any smooth function of the size and of all fields, so the places can act on each other in any way. `E` is the energy of the content, a self-adjoint operator. `timed` is the same equation with a lapse `N`.

**What is proved.** Friedmann's equation: along each history the square of the speed of the size is the square of the lapse times the energy of the fields, up to what Hamilton's rule is broken by at the start (`friedmann`). If the energy of the fields is at least `v > 0`, then the size of space grows at all moments or shrinks at all moments (`never_still`). So the size itself shows the time. `Tells` says what it means that a start tells time: a history that obeys Hamilton's equations starts there, a packet goes along it, and what the state says through this packet obeys Schrödinger's equation with the energy of the content in the time of the lapse, up to `η`. For relativity with a flat space, a field on a lattice and a positive energy `Λ` of empty space the energy is positive, and it changes with the size at most at the rate 6 (`energy_low`, `energy_rate`). With the lapse `exp (-3 a)` the time is the one of a clock at rest, and the content has its own energy `h` (`proper_content`).

**What this does not show.** One size for all places is an approximation: here the fields do not act back on the shape of space from place to place. A curved space with positive curvature is not included, because its term in `V` is negative. The theorem on all states of this universe is in `Allthrough`. -/
namespace Everyfield
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Manystarts Manytones Mostof Mostgood Mostgravity

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The metric on the variables: `-1` for the size of space, which has the number `0`, and `1` for the field at each of the `n` places. -/
def metric (_ : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) : ℝ := if i = j then (if i = 0 then -1 else 1) else 0

/-- **The equation without time of a universe with one size and a field at `n` places.** `V` is any function of the size and of all fields, and `E` is the energy of the content. -/
noncomputable def law (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) : Law (Fin (n + 1)) W := weak metric (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) V E

/-- The same equation with the lapse `N`. -/
noncomputable def timed (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (N : (Fin (n + 1) → ℝ) → ℝ) : Law (Fin (n + 1)) W := total fun _ : Unit => times (law V E) N

/-- The sizes between `α` and `β`, and fields of at most `r`. -/
def box (α β r : ℝ) : Set (Fin (n + 1) → ℝ) := {q | q 0 ∈ Icc α β ∧ ∀ x : Fin n, |q x.succ| ≤ r}

/-- The sizes between `α` and `β`, without the ends, and any fields. -/
def slab (α β : ℝ) : Set (Fin (n + 1) → ℝ) := {q | q 0 ∈ Ioo α β}

theorem slab_open (α β : ℝ) : IsOpen (slab α β : Set (Fin (n + 1) → ℝ)) := isOpen_Ioo.preimage (continuous_apply 0)

theorem box_compact (α β r : ℝ) : IsCompact (box α β r : Set (Fin (n + 1) → ℝ)) := by
  have c : IsCompact (univ.pi fun i : Fin (n + 1) => if i = 0 then Icc α β else Icc (-r) r) := isCompact_univ_pi fun i => by split_ifs <;> exact isCompact_Icc
  have e : box α β r = univ.pi fun i : Fin (n + 1) => if i = 0 then Icc α β else Icc (-r) r := by
    ext q
    simp only [box, mem_setOf_eq, mem_univ_pi]
    constructor
    · intro h i
      refine Fin.cases ?_ (fun x => ?_) i
      · simpa using h.1
      · simpa using abs_le.mp (h.2 x)
    · intro h
      exact ⟨by simpa using h 0, fun x => abs_le.mpr (by simpa using h x.succ)⟩
  rw [e]
  exact c

/-- Hamilton's function: the square of the momentum of the size counts with the negative sign. -/
theorem law_ham (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (p q : Fin (n + 1) → ℝ) : ham (law V E) p q = -(p 0) ^ 2 + ∑ x : Fin n, p x.succ ^ 2 + V q := by
  have a : ∑ i, ∑ j, metric q i j * p i * p j = ∑ i : Fin (n + 1), (if i = 0 then -1 else 1) * p i ^ 2 := Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_eq_single i (fun j _ h => by simp [metric, Ne.symm h]) fun h => absurd (Finset.mem_univ i) h]
    simp only [metric, if_true]
    ring
  show ∑ i, ∑ j, metric q i j * p i * p j + 2 * ∑ i, (0 : ℝ) * p i + V q = _
  rw [a, Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

/-- The coefficients of the equation are smooth if `V` and `E` are. -/
theorem law_fine {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (U : Set (Fin (n + 1) → ℝ)) : Fine U m metric (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) V E where
  metric i j := contDiffOn_const
  even q _ i j := by
    by_cases h : i = j
    · rw [h]
    · rw [metric, metric, if_neg h, if_neg (Ne.symm h)]
  shift i := contDiffOn_const
  single i := contDiffOn_const
  rest := contDiffOn_const
  loss := contDiffOn_const
  V := sV.contDiffOn
  energy := sE.contDiffOn

/-- **A start that tells time.** The place is in `k₀`, Hamilton's rule is true there up to `δ`, its history goes on for the time `T` and stays between the sizes `α` and `β`, and what the state says about the content along it follows Schrödinger's equation with the energy `N E` and the relative error `η`. -/
structure Tells (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (N : (Fin (n + 1) → ℝ) → ℝ) (α β : ℝ) (k₀ : Set (Fin (n + 1) → ℝ)) (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) (δ T R η : ℝ)
    (q p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : Prop where
  place : z.1 ∈ k₀
  rule : |-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1| ≤ δ
  history : Motion (timed V E N) T (q z) (p z)
  start : q z 0 = z.1 ∧ p z 0 = z.2
  inside : tube T R (q z) ⊆ slab α β
  packet : Goes (timed V E N) T (q z) (p z) (M z) (c z) (A z)
  shape : M z 0 = M₀ ∧ c z 0 = 1 ∧ A z 0 = 0
  time : Schrodinger (fun s => N (q z s) • E (q z s)) T η (answer K R q p M c A Ψ z)

/-- A state that is zero on the slab outside the box has all of its weight in the box. -/
theorem weight_in {α β r : ℝ} {g : (Fin (n + 1) → ℝ) → ℝ} (cg : Continuous g) (g0 : ∀ q, 0 ≤ g q) (z : ∀ q, q 0 ∈ Icc α β → q ∉ box α β r → g q = 0) {B : Set (Fin (n + 1) → ℝ)} (cB : IsCompact B) (sub : ∀ q ∈ B, q 0 ∈ Icc α β) : ∫ q in B, g q ≤ ∫ q in box α β r, g q := by
  have e : ∫ q in B, g q = ∫ q in B ∩ box α β r, g q :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero cB.measurableSet inter_subset_left fun q hq => z q (sub q hq.1) fun h => hq.2 ⟨hq.1, h⟩
  rw [e]
  exact setIntegral_mono_set (cg.continuousOn.integrableOn_compact (box_compact α β r)) (.of_forall g0) (Filter.Eventually.of_forall inter_subset_right)

/-! ### The size of space never stands still -/

theorem law_smooth {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) : (law V E).Smooth m := by
  have o := weak_smooth isOpen_univ (law_fine (m := m) sV sE univ)
  exact ⟨fun i j => contDiffOn_univ.mp (o.metric i j), fun i => contDiffOn_univ.mp (o.shift i), contDiffOn_univ.mp o.V, fun i => contDiffOn_univ.mp (o.first i), contDiffOn_univ.mp o.fade, contDiffOn_univ.mp o.tail, contDiffOn_univ.mp o.energy, fun q i j => (law_fine (m := m) sV sE univ).even q (mem_univ q) i j⟩

/-- **Friedmann's equation.** Along a history the square of the speed of the size is the square of the lapse times the energy of the field, less what Hamilton's rule was broken by at the start. -/
theorem friedmann {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {T : ℝ} {q p : ℝ → Fin (n + 1) → ℝ} (y : Motion (timed V E N) T q p) {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivAt (fun s => q s 0) (-(N (q s) * p s 0)) s ∧ N (q s) * (-(p s 0) ^ 2 + ∑ x : Fin n, p s x.succ ^ 2 + V (q s)) = N (q 0) * (-(p 0 0) ^ 2 + ∑ x : Fin n, p 0 x.succ ^ 2 + V (q 0)) := by
  have o : (timed V E N).Smooth m := total_smooth fun _ => times_smooth (law_smooth sV sE) sN
  constructor
  · refine (y.goes s hs 0).congr_deriv ?_
    have a : speed (timed V E N) (p s) (q s) 0 = speed (times (law V E) N) (p s) (q s) 0 := by simp [speed, timed, total]
    rw [a, speed_times]
    have b : speed (law V E) (p s) (q s) 0 = -(p s 0) := by
      show ∑ j, metric (q s) 0 j * p s j + 0 = _
      rw [Finset.sum_eq_single 0 (fun j _ h => by simp [metric, Ne.symm h]) fun h => absurd (Finset.mem_univ _) h]
      simp [metric]
    rw [b]
    ring
  · have k := ham_kept o y s hs
    simp only [timed, ham_total, Fintype.sum_unique, law_ham] at k
    exact k

/-- **The size of space never stands still.** Let the energy be at least `v` between the sizes `α` and `β`, let the lapse be positive and change there by at most the factor `C`, and let `C δ < v`. Then along the history of each start that tells time, space gets larger at all moments or smaller at all moments. So the size itself shows the time. -/
theorem never_still {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) {α β v C δ : ℝ}
    (low : ∀ q ∈ slab α β, v ≤ V q) (N0 : ∀ q, 0 < N q) (pace : ∀ q ∈ slab α β, ∀ q' ∈ slab α β, N q ≤ C * N q') (few : C * δ < v) {k₀ : Set (Fin (n + 1) → ℝ)} {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} {T R η : ℝ}
    {q p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ} {M : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ} {c : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ} {A : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ} {K : ℝ} {Ψ : (Fin (n + 1) → ℝ) → W} {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)}
    (t : Tells V E N α β k₀ M₀ δ T R η q p M c A K Ψ z) : StrictMonoOn (fun s => q z s 0) (Icc 0 T) ∨ StrictAntiOn (fun s => q z s 0) (Icc 0 T) := by
  have stays : ∀ s ∈ Icc 0 T, q z s ∈ slab α β := fun s hs => t.inside ⟨(s, 0), ⟨hs, by simp⟩, by simp⟩
  have moving : ∀ s ∈ Icc 0 T, p z s 0 ≠ 0 := fun s hs h => by
    obtain ⟨-, k⟩ := friedmann sV sE sN t.history hs
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hs.1.trans hs.2⟩
    rw [t.start.1, t.start.2, h] at k
    have a := low _ (stays s hs)
    have b : N z.1 * (-(z.2 0) ^ 2 + ∑ x : Fin n, z.2 x.succ ^ 2 + V z.1) ≤ N z.1 * δ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans t.rule) (N0 _).le
    have d : 0 ≤ δ := (abs_nonneg _).trans t.rule
    have e : N z.1 * δ ≤ N (q z s) * (C * δ) := by
      have at0 : z.1 ∈ slab α β := t.start.1 ▸ stays 0 h0
      have := mul_le_mul_of_nonneg_right (pace _ at0 _ (stays s hs)) d
      linarith
    have f : N (q z s) * (C * δ) < N (q z s) * v := mul_lt_mul_of_pos_left few (N0 _)
    have sq : 0 ≤ ∑ x : Fin n, p z s x.succ ^ 2 := by positivity
    have g : N (q z s) * v ≤ N (q z s) * (-(0 : ℝ) ^ 2 + ∑ x : Fin n, p z s x.succ ^ 2 + V (q z s)) := mul_le_mul_of_nonneg_left (by linarith) (N0 _).le
    linarith
  have cp : ContinuousOn (fun s => p z s 0) (Icc 0 T) := fun s hs => (t.history.pushed s hs 0).continuousAt.continuousWithinAt
  have cq : ContinuousOn (fun s => q z s 0) (Icc 0 T) := fun s hs => (t.history.goes s hs 0).continuousAt.continuousWithinAt
  have sign : (∀ s ∈ Icc 0 T, p z s 0 < 0) ∨ ∀ s ∈ Icc 0 T, 0 < p z s 0 := by
    by_contra no
    push_neg at no
    obtain ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩ := no
    obtain ⟨s, hs, e⟩ := isPreconnected_Icc.intermediate_value hb ha cp ⟨h₂, h₁⟩
    exact moving s hs e
  refine sign.imp (fun h => strictMonoOn_of_deriv_pos (convex_Icc 0 T) cq fun s hs => ?_) fun h => strictAntiOn_of_deriv_neg (convex_Icc 0 T) cq fun s hs => ?_
  · rw [((friedmann sV sE sN t.history (interior_subset hs)).1).deriv]
    nlinarith [h s (interior_subset hs), N0 (q z s)]
  · rw [((friedmann sV sE sN t.history (interior_subset hs)).1).deriv]
    nlinarith [h s (interior_subset hs), N0 (q z s), mul_pos (N0 (q z s)) (h s (interior_subset hs))]

/-! ### Relativity: a universe with one size and a field on a lattice -/

/-- **The potential of relativity** for a flat universe with the size `exp a`: the energy `Λ` of empty space, the mass `μ` of the field, and the energy in the differences between neighbours. Each volume counts with `exp (6 a)`, and the differences with `exp (4 a)`. -/
noncomputable def energy (nb : Fin n → Finset (Fin n)) (Λ μ : ℝ) (q : Fin (n + 1) → ℝ) : ℝ := Real.exp (6 * q 0) * (Λ + μ ^ 2 * ∑ x : Fin n, q x.succ ^ 2) + Real.exp (4 * q 0) * ∑ x : Fin n, ∑ y ∈ nb x, (q x.succ - q y.succ) ^ 2

/-- The energy of the content, if `h a` is its energy in its own time at the size `exp a`. -/
noncomputable def content (h : ℝ → W →L[ℂ] W) (q : Fin (n + 1) → ℝ) : W →L[ℂ] W := Real.exp (3 * q 0) • h (q 0)

/-- **The lapse for which the time is the one of a clock at rest.** -/
noncomputable def proper (q : Fin (n + 1) → ℝ) : ℝ := Real.exp (-(3 * q 0))

/-- With this lapse the content has the energy `h`. -/
theorem proper_content (h : ℝ → W →L[ℂ] W) (q : Fin (n + 1) → ℝ) : proper q • content h q = h (q 0) := by
  rw [proper, content, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem energy_smooth (nb : Fin n → Finset (Fin n)) (Λ μ : ℝ) {m : ℕ} : ContDiff ℝ m (energy nb Λ μ) := by
  have c : ∀ i : Fin (n + 1), ContDiff ℝ m fun q : Fin (n + 1) → ℝ => q i := fun i => contDiff_apply ℝ ℝ i
  exact ((Real.contDiff_exp.comp (contDiff_const.mul (c 0))).mul (contDiff_const.add (contDiff_const.mul (ContDiff.sum fun x _ => (c x.succ).pow 2)))).add
    ((Real.contDiff_exp.comp (contDiff_const.mul (c 0))).mul (ContDiff.sum fun x _ => ContDiff.sum fun y _ => ((c x.succ).sub (c y.succ)).pow 2))

theorem content_smooth {h : ℝ → W →L[ℂ] W} {m : ℕ} (sh : ContDiff ℝ m h) : ContDiff ℝ m (content (n := n) h) := by
  have c : ContDiff ℝ m fun q : Fin (n + 1) → ℝ => q 0 := contDiff_apply ℝ ℝ 0
  exact (Real.contDiff_exp.comp (contDiff_const.mul c)).smul (sh.comp c)

theorem proper_smooth {m : ℕ} : ContDiff ℝ m (proper (n := n)) := by
  have c : ContDiff ℝ m fun q : Fin (n + 1) → ℝ => q 0 := contDiff_apply ℝ ℝ 0
  exact Real.contDiff_exp.comp (contDiff_const.mul c).neg

/-- The energy of empty space is a lower bound for the whole. -/
theorem energy_low (nb : Fin n → Finset (Fin n)) {Λ : ℝ} (μ : ℝ) (q : Fin (n + 1) → ℝ) : Real.exp (6 * q 0) * Λ ≤ energy nb Λ μ q := by
  have a : 0 ≤ μ ^ 2 * ∑ x : Fin n, q x.succ ^ 2 := by positivity
  have b : 0 ≤ Real.exp (4 * q 0) * ∑ x : Fin n, ∑ y ∈ nb x, (q x.succ - q y.succ) ^ 2 := by positivity
  have c : Real.exp (6 * q 0) * Λ ≤ Real.exp (6 * q 0) * (Λ + μ ^ 2 * ∑ x : Fin n, q x.succ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
  rw [energy]
  linarith

/-- How fast the energy changes with the size: at most six times the energy itself. -/
theorem energy_rate (nb : Fin n → Finset (Fin n)) {Λ : ℝ} (Λ0 : 0 ≤ Λ) (μ : ℝ) (q : Fin (n + 1) → ℝ) : ∃ d, HasDerivAt (fun t : ℝ => energy nb Λ μ (q + t • along 0)) d 0 ∧ |d| ≤ 6 * energy nb Λ μ q := by
  obtain ⟨u, hu⟩ : ∃ u, u = Λ + μ ^ 2 * ∑ x : Fin n, q x.succ ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ x : Fin n, ∑ y ∈ nb x, (q x.succ - q y.succ) ^ 2 := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have e : (fun t : ℝ => energy nb Λ μ (q + t • along 0)) = fun t => Real.exp (6 * (q 0 + t)) * u + Real.exp (4 * (q 0 + t)) * v := funext fun t => by
    have z : (q + t • (along 0 : Fin (n + 1) → ℝ)) 0 = q 0 + t := by simp [along]
    have s : ∀ x : Fin n, (q + t • (along 0 : Fin (n + 1) → ℝ)) x.succ = q x.succ := fun x => by simp [along]
    simp only [energy, z, s, hu, hv]
  have d : ∀ c : ℝ, HasDerivAt (fun t : ℝ => Real.exp (c * (q 0 + t))) (Real.exp (c * q 0) * c) 0 := fun c => by
    have l : HasDerivAt (fun t : ℝ => c * (q 0 + t)) c 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul c
    simpa using l.exp
  refine ⟨Real.exp (6 * q 0) * 6 * u + Real.exp (4 * q 0) * 4 * v, ?_, ?_⟩
  · rw [e]
    exact ((d 6).mul_const u).add ((d 4).mul_const v)
  · have a := mul_nonneg (Real.exp_nonneg (6 * q 0)) u0
    have b := mul_nonneg (Real.exp_nonneg (4 * q 0)) v0
    rw [energy, ← hu, ← hv, abs_le]
    constructor <;> nlinarith

#print axioms slab_open
#print axioms box_compact
#print axioms law_ham
#print axioms law_fine
#print axioms weight_in
#print axioms law_smooth
#print axioms friedmann
#print axioms never_still
#print axioms proper_content
#print axioms energy_smooth
#print axioms content_smooth
#print axioms proper_smooth
#print axioms energy_low
#print axioms energy_rate
end Everyfield
