import Placegravity
import Wholestory

/- **Time in every state that obeys the equations of relativity at every place.**

`Wholestory.places_time` is about any equations. `Placegravity` has the equations of general relativity on finitely many places: one of Hamilton's kind for each place, with DeWitt's metric, and three of the kind of the momentum for each place. Here both are put together.

**What is proved.** The heavy variables are the six numbers of the metric of space at each place. Let a state obey all these equations wherever space has a positive metric.
1. Choose any lapse and any shift, as functions of the metric, and any history that Hamilton's equations give for them. There is a packet along it. What the state says about the content along this history follows Schrödinger's equation with the energy `∑ N E + ∑ S P`. Here `E` is the energy of the content at a place, `P` its momentum, `N` the lapse and `S` the shift (`gravity_time`).
2. Hamilton's function of this history is the one of Arnowitt, Deser and Misner (`gravity_ham`). So the parameter of the history is the coordinate time that belongs to this lapse and this shift.
3. If one of the equations of Hamilton or of the momentum is broken at one place and at one moment of the history, the answer of the state is small at all its moments (the second part of `gravity_time`).
4. If the content at each place is a body at rest with a fixed energy of its own, and the energies do not disturb each other, the content at the place `x` gets older by the integral of `N x` (`gravity_ages`). If there is no shift, this is the time that relativity gives to a body at rest at `x`. With a shift it is the time of a body that moves at right angles to space.

**What is given and not derived.** The curvature `R` and the vectors `β` of the momentum are any smooth functions here. An explicit choice is made in `Latticegravity`. The order of the factors is open.

**What this does not show.** It is not shown that there are states that obey all these equations. On a lattice the equations do not go together as they do in the continuum, and there may be few such states or none. No limit of many places is taken. The history is one of space without the content: the content does not act back on it in this order of `1 / K`. -/
namespace Gravitytime
open scoped InnerProductSpace
open Set Function Historywave Anylaw Anyhistory Anyevolution Anypart Anylapse Anygoes Strongweak Placegravity

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **What has to be given for the equations of all places.** For each place `x`: the curvature of space `R x`, the terms `a`, `r`, `d` of the order of the factors, and the energy `E x` of the content. For each place and each of the three directions: the vector `β` of the momentum, the term `δ` of the order, and the momentum `P` of the content. The energies are in units in which the energy of gravity is counted with the factor `K`. -/
structure World (X : Type*) (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] where
  Λ : ℝ
  R : X → (X × Pair → ℝ) → ℝ
  a : X → (X × Pair → ℝ) → X × Pair → ℝ
  r : X → (X × Pair → ℝ) → ℝ
  d : X → (X × Pair → ℝ) → ℝ
  E : X → (X × Pair → ℝ) → W →L[ℂ] W
  β : X × Fin 3 → (X × Pair → ℝ) → X × Pair → ℝ
  δ : X × Fin 3 → (X × Pair → ℝ) → ℝ
  P : X × Fin 3 → (X × Pair → ℝ) → W →L[ℂ] W

/-- All of it is smooth where space has a positive metric, and the energies and momenta of the content are self-adjoint. -/
structure World.Good (w : World X W) (n : ℕ) : Prop where
  R : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (w.R x) (U X)
  a : ∀ x i, ContDiffOn ℝ (n + 2 : ℕ) (fun q => w.a x q i) (U X)
  r : ∀ x, ContDiffOn ℝ (n + 1 : ℕ) (w.r x) (U X)
  d : ∀ x, ContDiffOn ℝ (n + 1 : ℕ) (w.d x) (U X)
  E : ∀ x, ContDiffOn ℝ (n + 1 : ℕ) (w.E x) (U X)
  β : ∀ y i, ContDiffOn ℝ (n + 3 : ℕ) (fun q => w.β y q i) (U X)
  δ : ∀ y, ContDiffOn ℝ (n + 1 : ℕ) (w.δ y) (U X)
  P : ∀ y, ContDiffOn ℝ (n + 1 : ℕ) (w.P y) (U X)
  self : ∀ x, ∀ q ∈ U X, ∀ u v, ⟪w.E x q u, v⟫_ℂ = ⟪u, w.E x q v⟫_ℂ
  self' : ∀ y, ∀ q ∈ U X, ∀ u v, ⟪w.P y q u, v⟫_ℂ = ⟪u, w.P y q v⟫_ℂ

/-- Half of an energy. The equation `Anylaw` counts the energy of the content twice. -/
noncomputable def half (E : (X × Pair → ℝ) → W →L[ℂ] W) (q : X × Pair → ℝ) : W →L[ℂ] W := (1 / 2 : ℝ) • E q

/-- The equations of all places: one of Hamilton's kind for each place, and three of the kind of the momentum. -/
noncomputable def World.laws (w : World X W) : X ⊕ X × Fin 3 → Law (X × Pair) W
  | .inl x => weak (dewitt x) (fun _ _ => 0) (w.a x) (w.r x) (w.d x) (pot w.Λ (w.R x) x) (half (w.E x))
  | .inr y => weak (fun _ _ _ => 0) (w.β y) (fun _ _ => 0) (fun _ => 0) (w.δ y) (fun _ => 0) (half (w.P y))

/-- **A state that obeys the equations of relativity at every place**, in their usual form, wherever space has a positive metric. With the usual order of the factors the first ones read `K⁻² ∑ G ∂∂ Ψ + √g (R - 2Λ) Ψ = K⁻¹ E Ψ`. -/
structure World.Obeyed (w : World X W) (K : ℝ) (Ψ : (X × Pair → ℝ) → W) : Prop where
  energy : ∀ x, ∃ Ψ₁ Ψ₂, Solves (U X) K (dewitt x) (fun _ _ => 0) (w.a x) (w.r x) (w.d x) (pot w.Λ (w.R x) x) (half (w.E x)) Ψ Ψ₁ Ψ₂
  push : ∀ y, ∃ Ψ₁ Ψ₂, Solves (U X) K (fun _ _ _ => 0) (w.β y) (fun _ _ => 0) (fun _ => 0) (w.δ y) (fun _ => 0) (half (w.P y)) Ψ Ψ₁ Ψ₂

/-- The lapse at each place and the shift at each place in each direction, as one family. -/
def both (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) : X ⊕ X × Fin 3 → (X × Pair → ℝ) → ℝ := Sum.elim N S

/-- The equation that belongs to a choice of the lapse and the shift. The factor two stands here because `Motion` moves with half of Hamilton's function. -/
noncomputable def World.law (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) : Law (X × Pair) W := total fun y => times (w.laws y) (fun q => 2 * both N S y q)

/-- The value of Hamilton's rule at the place `x`: `(1/√g) (tr (π g π g) - (tr π g)² / 2) - √g (R - 2Λ)`. Relativity says that it is zero. -/
noncomputable def World.rule (w : World X W) (p q : X × Pair → ℝ) (x : X) : ℝ :=
  (√(met q x).det)⁻¹ * ((momat p x * met q x * momat p x * met q x).trace - (momat p x * met q x).trace ^ 2 / 2) - √(met q x).det * (w.R x q - 2 * w.Λ)

/-- The value of the momentum rule at the place `y.1` in the direction `y.2`. Relativity says that it is zero. -/
def World.rule' (w : World X W) (p q : X × Pair → ℝ) (y : X × Fin 3) : ℝ := 2 * ∑ i, w.β y q i * p i

theorem ham_inl (w : World X W) (p q : X × Pair → ℝ) (x : X) : ham (w.laws (.inl x)) p q = w.rule p q x := by
  rw [World.laws, place_ham, World.rule]
  simp

theorem ham_inr (w : World X W) (p q : X × Pair → ℝ) (y : X × Fin 3) : ham (w.laws (.inr y)) p q = w.rule' p q y := push_ham _ _ _ p q

/-- **Hamilton's function for a lapse and a shift is the one of Arnowitt, Deser and Misner**: the sum over the places of the lapse times Hamilton's rule and of the shift times the momentum rules. A history (`Anyhistory.Motion`) moves with the half of `ham`. -/
theorem gravity_ham (w : World X W) (N : X → (X × Pair → ℝ) → ℝ) (S : X × Fin 3 → (X × Pair → ℝ) → ℝ) (p q : X × Pair → ℝ) :
    1 / 2 * ham (w.law N S) p q = ∑ x, N x q * w.rule p q x + ∑ y, S y q * w.rule' p q y := by
  rw [World.law, ham_total, Fintype.sum_sum_type]
  simp only [both, Sum.elim_inl, Sum.elim_inr, ham_inl, ham_inr, mul_add, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- All the equations are smooth where space has a positive metric. -/
theorem laws_smooth {w : World X W} {n : ℕ} (o : w.Good n) : ∀ y, SmoothOn (U X) (w.laws y) n
  | .inl x => weak_smooth U_open (place_fine x w.Λ (o.R x) (fun _ => contDiffOn_const) (o.a x) (o.r x) (o.d x) ((o.E x).const_smul _))
  | .inr y => weak_smooth U_open (push_fine (o.β y) (o.δ y) ((o.P y).const_smul _))

/-- A state that obeys the equations in their usual form obeys them in the weak form in every compact part. -/
theorem laws_obeyed [CompleteSpace W] {w : World X W} {n : ℕ} (o : w.Good n) {K : ℝ} {Ψ : (X × Pair → ℝ) → W} (so : w.Obeyed K Ψ) {k : Set (X × Pair → ℝ)} (kc : IsCompact k) (kU : k ⊆ U X) : ∀ y, Obeys (w.laws y) K k Ψ
  | .inl x => by
    obtain ⟨Ψ₁, Ψ₂, s⟩ := so.energy x
    exact strong_weak U_open kc kU (place_fine x w.Λ (o.R x) (fun _ => contDiffOn_const) (o.a x) (o.r x) (o.d x) ((o.E x).const_smul _)).fit s
  | .inr y => by
    obtain ⟨Ψ₁, Ψ₂, s⟩ := so.push y
    exact strong_weak U_open kc kU (push_fine (o.β y) (o.δ y) ((o.P y).const_smul _)).fit s

/-- **Time in every state that obeys the equations of relativity at every place.** `w` are the equations, `N` is any lapse and `S` any shift. Take any history `q₀` of the metric that Hamilton's equations of Arnowitt, Deser and Misner give for them, and on which space keeps a positive metric. There is a packet along the history, for any width at the start. Let `Ψ` be any state that obeys all the equations. What it says about the content along the history follows Schrödinger's equation with the energy `∑ N E + ∑ S P`. And if one of the rules is broken somewhere at some moment, the answer is small at all moments. -/
theorem gravity_time [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (o : w.Good n) {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {T : ℝ} (T0 : 0 ≤ T) {q₀ p : ℝ → X × Pair → ℝ} (y : Motion (w.law N S) T q₀ p) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ U X)
    {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ M c A, M 0 = M₀ ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧ A 0 = 0 ∧ Goes (w.law N S) T q₀ p M c A ∧ (∃ R₀, 0 < R₀ ∧ ∀ R, 0 < R → R ≤ R₀ → tube T R q₀ ⊆ U X) ∧
      ∀ R, 0 < R → tube T R q₀ ⊆ U X → ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (X × Pair → ℝ) → W, w.Obeyed K Ψ →
        ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List (X × Pair), l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ m, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ m) →
        (∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • (∑ x, N x (q₀ s) • w.E x (q₀ s) + ∑ y, S y (q₀ s) • w.P y (q₀ s)) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 →
          ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ D / √K * B + D / √K ^ (n + 1) * m)
        ∧ (∀ x, ∀ t ∈ Icc 0 T, w.rule (p t) (q₀ t) x ≠ 0 → ∀ s ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ s‖ ≤ D / √K * B + D / √K ^ (n + 1) * m + D / (|w.rule (p t) (q₀ t) x| * √K) ^ (n + 1) * m)
        ∧ ∀ y, ∀ t ∈ Icc 0 T, w.rule' (p t) (q₀ t) y ≠ 0 → ∀ s ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ s‖ ≤ D / √K * B + D / √K ^ (n + 1) * m + D / (|w.rule' (p t) (q₀ t) y| * √K) ^ (n + 1) * m := by
  have self : ∀ y, ∀ q ∈ U X, ∀ u v, ⟪(w.laws y).energy q u, v⟫_ℂ = ⟪u, (w.laws y).energy q v⟫_ℂ := by
    rintro (x | y)
    · exact fun q hq => real_self (o.self x q hq) _
    · exact fun q hq => real_self (o.self' y q hq) _
  have sb : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (fun q => 2 * both N S y q) (U X) := by
    rintro (x | y)
    · exact contDiffOn_const.mul (sN x)
    · exact contDiffOn_const.mul (sS y)
  obtain ⟨M, c, A, M0, c0, cn, A0, g, near, h⟩ := Wholestory.places_time (C := w.laws) (N := fun y q => 2 * both N S y q) U_open (laws_smooth o) self sb T0 y inside even₀ wide
  refine ⟨M, c, A, M0, c0, cn, A0, g, near, fun R R0 hR => ?_⟩
  obtain ⟨D, D0, h⟩ := h R R0 hR
  refine ⟨D, D0, fun K K1 Ψ so B B0 hB m hm => ?_⟩
  have cΨ : ContinuousOn Ψ (U X) := by
    obtain ⟨Ψ₁, Ψ₂, s⟩ := so.energy (Classical.arbitrary X)
    exact s.cont
  obtain ⟨h₁, h₂⟩ := h K K1 Ψ cΨ (laws_obeyed o so (Historywave.tube y.cont) hR) B B0 hB m hm
  refine ⟨fun φ cφ dφ start t ht => h₁ φ cφ (fun s hs => ?_) start t ht, fun x t ht z s hs => ?_, fun y t ht z s hs => ?_⟩
  · have e : ∑ y, (2 * both N S y (q₀ s)) • (w.laws y).energy (q₀ s) = ∑ x, N x (q₀ s) • w.E x (q₀ s) + ∑ y, S y (q₀ s) • w.P y (q₀ s) := by
      have two : ∀ (a : ℝ) (A : W →L[ℂ] W), (2 * a) • ((1 / 2 : ℝ) • A) = a • A := fun a A => by rw [smul_smul]; congr 1; ring
      rw [Fintype.sum_sum_type]
      exact congrArg₂ _ (Finset.sum_congr rfl fun x _ => two _ _) (Finset.sum_congr rfl fun y _ => two _ _)
    rw [e]
    exact dφ s hs
  · have := h₂ (.inl x) t ht
    rw [ham_inl] at this
    exact this z s hs
  · have := h₂ (.inr y) t ht
    rw [ham_inr] at this
    exact this z s hs

/-! ### The age of a body at each place -/

omit [DecidableEq X] in
/-- If the energies `H x` are fixed and commute, and each is counted with a rate `r x` that changes continuously, then the product over `x` of `exp (- i τ x H x)` solves Schrödinger's equation. Here `τ x` is the integral of the rate `r x`. -/
theorem older [CompleteSpace W] {H : X → W →L[ℂ] W} (com : ∀ x y, Commute (H x) (H y)) {T : ℝ} (T0 : 0 ≤ T) {r : X → ℝ → ℝ} (cr : ∀ x, ContinuousOn (r x) (Icc 0 T)) (u : W) :
    ∃ φ : ℝ → W, φ 0 = u ∧ ContinuousOn φ (Icc 0 T) ∧ (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • (∑ x, r x s • H x) (φ s))) s)
      ∧ ∀ t ∈ Icc 0 T, φ t = (Finset.univ.noncommProd (fun x => NormedSpace.exp ℂ (-(Complex.I * ((∫ s in (0 : ℝ)..t, r x s : ℝ) : ℂ)) • H x)) fun x _ z _ _ => (((com x z).smul_left _).smul_right _).exp ℂ) u := by
  let r' : X → ℝ → ℝ := fun x s => r x (projIcc 0 T T0 s)
  have cr' : ∀ x, Continuous (r' x) := fun x => (continuousOn_iff_continuous_restrict.mp (cr x)).comp continuous_projIcc
  have is : ∀ x, ∀ s ∈ Icc 0 T, r' x s = r x s := fun x s hs => by
    show r x (projIcc 0 T T0 s) = _
    rw [projIcc_of_mem T0 hs]
  let a : X → ℝ → ℂ := fun x t => -(Complex.I * ((∫ s in (0 : ℝ)..t, r' x s : ℝ) : ℂ))
  have da : ∀ x t, HasDerivAt (a x) (-(Complex.I * (r' x t : ℂ))) t := fun x t =>
    (((intervalIntegral.integral_hasDerivAt_right ((cr' x).intervalIntegrable _ _) (cr' x).stronglyMeasurable.stronglyMeasurableAtFilter (cr' x).continuousAt).ofReal_comp).const_mul Complex.I).neg
  have dφ : ∀ s, HasDerivAt (fun t => NormedSpace.exp ℂ (∑ x, a x t • H x) u) (((∑ x, (-(Complex.I * (r' x s : ℂ))) • H x) * NormedSpace.exp ℂ (∑ x, a x s • H x)) u) s := fun s =>
    (((ContinuousLinearMap.apply ℂ W u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (exp_moves com (fun x => da x s) Finset.univ))
  refine ⟨_, by simp [a], fun s _ => (dφ s).continuousAt.continuousWithinAt, fun s hs => (dφ s).congr_deriv ?_, fun t ht => ?_⟩
  · rw [ContinuousLinearMap.mul_apply]
    simp only [is _ s (Ioo_subset_Icc_self hs), ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Finset.smul_sum, neg_smul, Finset.sum_neg_distrib, mul_smul, Complex.coe_smul]
  · have e : ∀ x, a x t = -(Complex.I * ((∫ s in (0 : ℝ)..t, r x s : ℝ) : ℂ)) := fun x => by
      have : ∫ s in (0 : ℝ)..t, r' x s = ∫ s in (0 : ℝ)..t, r x s := intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht.1] at hs
        exact is x s ⟨hs.1, hs.2.trans ht.2⟩
      simp only [a, this]
    show NormedSpace.exp ℂ (∑ x, a x t • H x) u = _
    rw [NormedSpace.exp_sum_of_commute (𝕂 := ℂ) Finset.univ (fun x => a x t • H x) fun x _ z _ _ => ((com x z).smul_left _).smul_right _]
    simp only [e]

/-- **A content at the place `x` with a fixed energy and no momentum gets older by the integral of the lapse at `x`.** The content at each place has a fixed energy `H x` of its own and no momentum, and these energies commute. Take any lapse, any shift and any history for them, as in `gravity_time`. Then what the state says about the content at the time `t` is, up to the error, the product over the places of `exp (- i τ x H x)` on what it says at the start, where `τ x` is the integral of `N x` along the history. If there is no shift, relativity gives this time to a body at rest at `x`. -/
theorem gravity_ages [Nonempty X] [CompleteSpace W] {w : World X W} {n : ℕ} (o : w.Good n) {H : X → W →L[ℂ] W} (own : ∀ x, ∀ q ∈ U X, w.E x q = H x) (rest : ∀ y, ∀ q ∈ U X, w.P y q = 0) (com : ∀ x y, Commute (H x) (H y))
    {N : X → (X × Pair → ℝ) → ℝ} {S : X × Fin 3 → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X)) (sS : ∀ y, ContDiffOn ℝ (n + 3 : ℕ) (S y) (U X))
    {T : ℝ} (T0 : 0 ≤ T) {q₀ p : ℝ → X × Pair → ℝ} (y : Motion (w.law N S) T q₀ p) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ U X)
    {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ M c A, M 0 = M₀ ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧ A 0 = 0 ∧ Goes (w.law N S) T q₀ p M c A ∧ (∃ R₀, 0 < R₀ ∧ ∀ R, 0 < R → R ≤ R₀ → tube T R q₀ ⊆ U X) ∧
      ∀ R, 0 < R → tube T R q₀ ⊆ U X → ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (X × Pair → ℝ) → W, w.Obeyed K Ψ →
        ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List (X × Pair), l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ m, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ m) →
        ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - (Finset.univ.noncommProd (fun x => NormedSpace.exp ℂ (-(Complex.I * ((∫ s in (0 : ℝ)..t, N x (q₀ s) : ℝ) : ℂ)) • H x))
          fun x _ z _ _ => (((com x z).smul_left _).smul_right _).exp ℂ) (told K R q₀ p M c A Ψ 0)‖ ≤ D / √K * B + D / √K ^ (n + 1) * m := by
  obtain ⟨M, c, A, M0, c0, cn, A0, g, near, h⟩ := gravity_time o sN sS T0 y inside even₀ wide
  refine ⟨M, c, A, M0, c0, cn, A0, g, near, fun R R0 hR => ?_⟩
  obtain ⟨D, D0, h⟩ := h R R0 hR
  refine ⟨D, D0, fun K K1 Ψ so B B0 hB m hm t ht => ?_⟩
  obtain ⟨φ, φ0, cφ, dφ, is⟩ := older com T0 (r := fun x s => N x (q₀ s)) (fun x => (sN x).continuousOn.comp y.cont inside) (told K R q₀ p M c A Ψ 0)
  rw [← is t ht]
  refine (h K K1 Ψ so B B0 hB m hm).1 φ cφ (fun s hs => ?_) φ0 t ht
  have i := inside s (Ioo_subset_Icc_self hs)
  have e : ∑ x, N x (q₀ s) • w.E x (q₀ s) + ∑ y, S y (q₀ s) • w.P y (q₀ s) = ∑ x, N x (q₀ s) • H x := by
    simp only [own _ _ i, rest _ _ i, smul_zero, Finset.sum_const_zero, add_zero]
  rw [e]
  exact dφ s hs

#print axioms ham_inl
#print axioms ham_inr
#print axioms gravity_ham
#print axioms laws_smooth
#print axioms laws_obeyed
#print axioms gravity_time
#print axioms older
#print axioms gravity_ages
end Gravitytime
