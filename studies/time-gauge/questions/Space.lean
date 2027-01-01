import Straight
import Whereabouts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- Space and time out of bare questions. Clocks may show a different time at every place. A time is then a function on space, and there is a question for each such time. Somebody knows the set of these questions only: not which function belongs to a question, not that there is a space, and not how many places it has. It is shown that the set fixes the places, which places are near each other, and the time at every place. -/
namespace Space
open Straight Whereabouts Filter Topology MeasureTheory
open scoped InnerProductSpace

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- **The energy has a lowest value**, or at least does not go down without end. The motion `V t` is the one that moves a question asked at some time to the question asked later by `t`. With the energy `H` it is `exp (i t H)`. So the energy of a state `x` that `V` changes at the rate `v` is the mean value `⟪x, -i v⟫`. -/
def Floor (V : ℝ → J →ₗᵢ[ℂ] J) : Prop := ∃ m : ℝ, ∀ x v, HasDerivAt (fun t => V t x) v 0 → m * ‖x‖ ^ 2 ≤ (⟪x, -Complex.I • v⟫_ℂ).re

/-- Numbers that multiply when times add up have a rate of change, if they have no jumps. -/
theorem rate {z : ℝ → ℂ} (one : z 0 = 1) (mul : ∀ s t, z (s + t) = z s * z t) (cont : Continuous z) : ∃ l, HasDerivAt z l 0 := by
  -- The mean of `z` over a short time is not zero, and it has a rate of change.
  obtain ⟨a, ha⟩ : ∃ a, ∫ s in (0 : ℝ)..a, z s ≠ 0 := by
    by_contra no
    push_neg at no
    have d := intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 0) (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
    rw [show (fun u => ∫ s in (0 : ℝ)..u, z s) = fun _ => 0 from funext no, one] at d
    exact one_ne_zero (d.unique (hasDerivAt_const 0 0))
  have e : ∀ t, (∫ s in (0 : ℝ)..t + a, z s) - ∫ s in (0 : ℝ)..t, z s = z t * ∫ s in (0 : ℝ)..a, z s := fun t => by
    rw [intervalIntegral.integral_interval_sub_left (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := a) z t
    rw [add_zero] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun s _ => mul t s
  have F : ∀ b, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, z s) (z b) b := fun b => intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 b) (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
  have d₁ : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t + a, z s) (z (0 + a)) 0 := by
    have := (F (0 + a)).scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const a)
    simpa using this
  have d := (d₁.sub (F 0)).mul_const (∫ s in (0 : ℝ)..a, z s)⁻¹
  refine ⟨_, d.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)⟩
  show z t = ((∫ s in (0 : ℝ)..t + a, z s) - ∫ s in (0 : ℝ)..t, z s) * _
  rw [e, mul_inv_cancel_right₀ ha]

/-- Whether the energy has a lowest value does not depend on a number in front of the states. -/
theorem Floor.number {V V' : ℝ → J →ₗᵢ[ℂ] J} (h : Floor V) (none : ∀ x, V 0 x = x) {z : ℝ → ℂ} (one : z 0 = 1) (mul : ∀ s t, z (s + t) = z s * z t) (cont : Continuous z) (e : ∀ t x, V' t x = z t • V t x) : Floor V' := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨l, hl⟩ := rate one mul cont
  refine ⟨m + (-Complex.I * l).re, fun x v hv => ?_⟩
  have inv : ∀ t, z (-t) * z t = 1 := fun t => by rw [← mul, neg_add_cancel, one]
  have n : HasDerivAt (fun t => z (-t)) (-l) 0 := by
    have := HasDerivAt.scomp (0 : ℝ) (h := fun t : ℝ => -t) (h' := -1) (g₁ := z) (g₁' := l) (by show HasDerivAt z l (-0); rwa [neg_zero]) (hasDerivAt_neg 0)
    simpa using this
  have d := n.smul hv
  have eq : (fun t => V t x) = fun t => z (-t) • V' t x := funext fun t => by rw [e, smul_smul, inv, one_smul]
  have d : HasDerivAt (fun t => V t x) (v - l • x) 0 := by
    rw [eq]
    refine d.congr_deriv ?_
    rw [e, none, neg_zero, one, one_smul, one_smul, neg_smul, sub_eq_add_neg]
  have := hm x _ d
  rw [smul_sub, inner_sub_right, Complex.sub_re, smul_smul, inner_smul_right x x (-Complex.I * l), inner_self_eq_norm_sq_to_K] at this
  have r : (-Complex.I * l * ((‖x‖ : ℝ) : ℂ) ^ 2).re = (-Complex.I * l).re * ‖x‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have : m * ‖x‖ ^ 2 ≤ (⟪x, -Complex.I • v⟫_ℂ).re - (-Complex.I * l * ((‖x‖ : ℝ) : ℂ) ^ 2).re := this
  rw [r] at this
  linarith

section accounts
variable {R Q N M : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup M] [NormedSpace ℝ M] {X Y : Type*} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y] [T1Space Y]
variable {E : R → Q → J →L[ℂ] J} {D : R → R → ℝ} {f : N →ₗ[ℝ] C(X, ℝ)} {g : M →ₗ[ℝ] C(Y, ℝ)} {t : R → N} {t' : R → M} {V : N → J →ₗᵢ[ℂ] J} {V' : M → J →ₗᵢ[ℂ] J}

/-- **An account of the bare questions by times.** The index `r` stands for one occasion on which the questions `E r q` are asked. It is a name and nothing else. The number `D a b` says how much the questions at `a` and at `b` differ.
    The account gives a time `t r` to every occasion. The times may have many directions, and nothing is said about what they are. It gives symmetries `V n` that let time go on by `n` and that move the questions along. And for short times the differences of the questions are in proportion to the time. -/
structure Times (E : R → Q → J →L[ℂ] J) (D : R → R → ℝ) (t : R → N) (V : N → J →ₗᵢ[ℂ] J) : Prop where
  none : ∀ x, V 0 x = x
  add : ∀ n m x, V (n + m) x = V n (V m x)
  cont : ∀ n x, Continuous fun s : ℝ => V (s • n) x
  moves : ∀ n r r', t r' = t r + n → ∀ q x, V n (E r q x) = E r' q (V n x)
  fits : Fits D t

/-- **An account by a space and by a time at every place of it.** The account says that there is a space `X`, open or closed. It says that on the occasion `r` the clock at the place `x` shows the time `f (t r) x`, and that every such function belongs to exactly one occasion. The symmetry `V n` lets every clock `x` go on by `f n x`.
    The energy that belongs to the rates `f n` has a lowest value if no clock goes back, and only then. -/
structure Account (E : R → Q → J →L[ℂ] J) (D : R → R → ℝ) (f : N →ₗ[ℝ] C(X, ℝ)) (t : R → N) (V : N → J →ₗᵢ[ℂ] J) : Prop where
  times : Times E D t V
  space : Functions f
  ground : ∀ n, Floor (fun s => V (s • n)) ↔ ∀ x, 0 ≤ f n x

/-- Nothing but a number leaves all the questions as they are. -/
def Whole (E : R → Q → J →L[ℂ] J) : Prop := ∀ W : J →L[ℂ] J, (∀ r q x, W (E r q x) = E r q (W x)) → ∃ z : ℂ, ∀ x, W x = z • x

/-- Two accounts of the same questions have the same law, up to a number in front of the states. -/
theorem law (whole : Whole E) (a : Times E D t V) (a' : Times E D t' V') {b : M} {S : N ≃ₗᵢ[ℝ] M} (h : ∀ r, t' r = b + S (t r)) (n : N) : ∃ z : ℂ, ∀ x, V' (S n) x = z • V n x := by
  obtain ⟨z, hz⟩ := whole ((V (-n)).toContinuousLinearMap ∘L (V' (S n)).toContinuousLinearMap) fun r q x => by
    obtain ⟨r', hr⟩ := a.fits.bij.2 (t r + n)
    show V (-n) (V' (S n) (E r q x)) = E r q (V (-n) (V' (S n) x))
    rw [a'.moves (S n) r r' (by rw [h, h, hr, map_add, add_assoc]), a.moves (-n) r' r (by rw [hr, add_neg_cancel_right])]
  refine ⟨z, fun x => ?_⟩
  have : V (-n) (V' (S n) x) = z • x := hz x
  rw [← map_smul, ← this, ← a.add, add_neg_cancel, a.none]

/-- And the energy has a lowest value for the same rates. -/
theorem same_ground [Nontrivial J] (whole : Whole E) (a : Times E D t V) (a' : Times E D t' V') {b : M} {S : N ≃ₗᵢ[ℝ] M} (h : ∀ r, t' r = b + S (t r)) (n : N) (l : Floor fun s : ℝ => V (s • n)) : Floor fun s : ℝ => V' (s • S n) := by
  obtain ⟨x, x0⟩ := exists_ne (0 : J)
  choose z hz using law whole a a' h
  have ne : ∀ n, V n x ≠ 0 := fun n h => x0 (norm_eq_zero.mp (by rw [← (V n).norm_map, h, norm_zero]))
  refine l.number (z := fun s => z (s • n)) (by simp only [zero_smul]; exact a.none) ?_ (fun s u => ?_) ?_ fun s x => by rw [← map_smul]; exact hz _ x
  · have := hz 0 x
    rw [map_zero, a.none, a'.none] at this
    show z ((0 : ℝ) • n) = 1
    rw [zero_smul]
    exact (smul_left_injective ℂ x0 (by simpa using this)).symm
  · have := hz (s • n + u • n) x
    rw [map_add, a'.add, hz, hz, map_smul, smul_smul, ← a.add] at this
    show z ((s + u) • n) = z (s • n) * z (u • n)
    rw [add_smul]
    exact (smul_left_injective ℂ (ne _) this).symm
  · have e : (fun s : ℝ => z (s • n)) = fun s => ⟪V (s • n) x, V' (s • S n) x⟫_ℂ / ⟪x, x⟫_ℂ := funext fun s => by
      rw [← map_smul, hz, inner_smul_right, LinearIsometry.inner_map_map, mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr x0)]
    rw [e]
    exact ((a.cont n x).inner (a'.cont (S n) x)).div_const _

/-- **Space and time come out of the bare questions.** Take the set of all questions, without anything that says when or where, and how much each two of the occasions differ. Let nothing but a number leave all the questions as they are.
    If two accounts by a space and by a time at every place both fit this set, then they have the same space and the same times: there is a one-to-one map `τ` between the places that takes near places to near places, both ways, and the clocks at the two places that belong together differ by the zero point and by the unit of time, which one may choose at every place. The direction of time is the same. The two laws do the same to every state, up to a number. -/
theorem emerges [Nontrivial J] (whole : Whole E) (a : Account E D f t V) (a' : Account E D g t' V') :
    ∃ (τ : Y ≃ₜ X) (b h : C(Y, ℝ)), (∀ y, 0 < h y) ∧ (∀ r y, g (t' r) y = b y + h y * f (t r) (τ y)) ∧
      ∃ S : N ≃ₗᵢ[ℝ] M, (∀ n y, g (S n) y = h y * f n (τ y)) ∧ ∀ n, ∃ z : ℂ, ∀ x, V' (S n) x = z • V n x := by
  obtain ⟨b, S, hS⟩ := one_time a.times.fits a'.times.fits
  have back : ∀ r, t r = S.symm (-b) + S.symm (t' r) := fun r => by rw [hS, map_add, S.symm_apply_apply, map_neg]; abel
  have order : ∀ n, (∀ x, 0 ≤ f n x) ↔ ∀ y, 0 ≤ g (S.toLinearEquiv n) y := fun n => by
    rw [← a.ground, ← a'.ground]
    refine ⟨fun l => same_ground whole a.times a'.times hS n l, fun l => ?_⟩
    have := same_ground whole a'.times a.times back (S n) l
    rwa [S.symm_apply_apply] at this
  obtain ⟨τ, h, pos, e⟩ := place order a.space a'.space
  exact ⟨τ, g b, h, pos, fun r y => by rw [hS, map_add]; show g b y + g (S (t r)) y = _; rw [show g (S (t r)) y = _ from e (t r) y], S, e, law whole a.times a'.times hS⟩

/-- A symmetry `W` that moves the occasions around by `π`, and keeps how much they differ, gives another account by times. -/
theorem Times.moved (a : Times E D t V) (W : J ≃ₗᵢ[ℂ] J) (π : R ≃ R) (moves : ∀ r q x, W (E r q x) = E (π r) q (W x)) (keeps : ∀ r r', D (π r) (π r') = D r r') :
    Times E D (fun r => t (π r)) fun n => W.symm.toLinearIsometry.comp ((V n).comp W.toLinearIsometry) where
  none := fun x => by show W.symm (V 0 (W x)) = x; rw [a.none, W.symm_apply_apply]
  add := fun n m x => by show W.symm (V (n + m) (W x)) = W.symm (V n (W (W.symm (V m (W x))))); rw [a.add, W.apply_symm_apply]
  cont := fun n x => W.symm.continuous.comp (a.cont n (W x))
  moves := fun n r r' h q x => by
    show W.symm (V n (W (E r q x))) = E r' q (W.symm (V n (W x)))
    exact W.injective (by rw [W.apply_symm_apply, moves, moves, a.moves n _ _ h, W.apply_symm_apply])
  fits := {
    bij := a.fits.bij.comp π.bijective
    first := fun ε e => by
      obtain ⟨δ, d, h⟩ := a.fits.first ε e
      exact ⟨δ, d, fun x y l => by have := h _ _ l; rwa [keeps] at this⟩
    small := fun ε e => by
      obtain ⟨δ, d, h⟩ := a.fits.small ε e
      exact ⟨δ, d, fun x y l => h _ _ (by rwa [keeps])⟩ }

/-- Seen after the symmetry `W`, the energy has a lowest value for the same motions. -/
theorem Floor.moved (V : ℝ → J →ₗᵢ[ℂ] J) (W : J ≃ₗᵢ[ℂ] J) : Floor (fun s => W.symm.toLinearIsometry.comp ((V s).comp W.toLinearIsometry)) ↔ Floor V := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, fun x v hv => ?_⟩
    have := hm (W.symm x) (W.symm v) (by
      have := (W.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      show W.symm (V s (W (W.symm x))) = W.symm (V s x)
      rw [W.apply_symm_apply])
    rwa [W.symm.norm_map, ← map_smul, W.symm.inner_map_map] at this
  · rintro ⟨m, hm⟩
    refine ⟨m, fun x v hv => ?_⟩
    have := hm (W x) (W v) (by
      have := (W.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      show V s (W x) = W (W.symm (V s (W x)))
      rw [W.apply_symm_apply])
    rwa [W.norm_map, ← map_smul, W.inner_map_map] at this

/-- **What leaves the set of the questions as it is.** Let a symmetry `W` move the occasions around by `π` and keep how much they differ. Then `W` does three things to the times and no more: it moves the places of space, it lets the clock at every place go on by some amount, and it changes the unit at every place. So the moves of space need not be put in. Those that keep the set are found among its symmetries, and nothing else is. -/
theorem symmetries [Nontrivial J] (whole : Whole E) (a : Account E D f t V) (W : J ≃ₗᵢ[ℂ] J) (π : R ≃ R) (moves : ∀ r q x, W (E r q x) = E (π r) q (W x)) (keeps : ∀ r r', D (π r) (π r') = D r r') :
    ∃ (τ : X ≃ₜ X) (b h : C(X, ℝ)), (∀ x, 0 < h x) ∧ ∀ r x, f (t (π r)) x = b x + h x * f (t r) (τ x) := by
  obtain ⟨τ, b, h, pos, e, -⟩ := emerges whole a ⟨a.times.moved W π moves keeps, a.space, fun n => (Floor.moved (fun s => V (s • n)) W).trans (a.ground n)⟩
  exact ⟨τ, b, h, pos, e⟩

end accounts

#print axioms rate
#print axioms Floor.number
#print axioms law
#print axioms emerges
#print axioms symmetries
end Space
