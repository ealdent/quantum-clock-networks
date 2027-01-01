import Anyroom
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/- **Matter in light.** So far nothing acted on the waves. Here matter and waves act on each other, and the energy between them does not depend on time. Take any state of the whole that never changes and in which the waves are hardly ever empty. It is a mixture of histories. In each of them the waves go on as if nothing acted on them, and the matter obeys Schrödinger's equation with the moving wave of this history as a force that depends on time. So a law that depends on time comes out of a law and a state that do not. -/
namespace Inlight
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Allwaves ContinuousLinearMap
open Anyroom (mink minks turn_conj)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ι : Type*} {J : Type*} [Fintype J]

section law

/-- **A law with an additional energy that may depend on time.** `U₀` is the law without it. `M` is the law with the additional energy `K t`. The equation is Schrödinger's equation, seen from the law `U₀`: `d/dt (U₀ t)⁻¹ (M t x) = - i (U₀ t)⁻¹ (K t (M t x))`. In this form the energy behind `U₀` need not be bounded. -/
structure Evolves (U₀ M : ℝ → V ≃ₗᵢ[ℂ] V) (K : ℝ → V →L[ℂ] V) : Prop where
  sym : ∀ t, adjoint (K t) = K t
  start : ∀ x, M 0 x = U₀ 0 x
  moves : ∀ x t, HasDerivAt (fun t => (U₀ t).symm (M t x)) (-Complex.I • (U₀ t).symm (K t (M t x))) t

variable {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {H : ℝ → V →L[ℂ] V} {C : V →L[ℂ] V} {r : ℝ}

omit [CompleteSpace V] in
theorem paced_back (paced : ∀ t x, C (U₀ t x) = turn (r * t) • U₀ t (C x)) (t : ℝ) (y : V) : C ((U₀ t).symm y) = conj (turn (r * t)) • (U₀ t).symm (C y) := by
  have h := paced t ((U₀ t).symm y)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  have tt : conj (turn (r * t)) * turn (r * t) = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, turn_norm]; simp
  rw [h, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, tt, one_smul]

/-- **How far two laws lead apart.** `U` is one law and `M j` are other ones, all seen from `U₀`. The operator `C` is turned evenly by `U₀`. Then `C` after the law `U` and the law `M j` after `C` differ by at most the time `T` times the difference of the energies. This holds for finitely many states together, in the mean square. -/
theorem drift {M : J → ℝ → V ≃ₗᵢ[ℂ] V} {K : J → ℝ → V →L[ℂ] V} (hU : Evolves U₀ U H) (hM : ∀ j, Evolves U₀ (M j) (K j)) (paced : ∀ t x, C (U₀ t x) = turn (r * t) • U₀ t (C x)) (x : J → V) {k : ℝ} (k0 : 0 ≤ k) {T : ℝ} (T0 : 0 ≤ T)
    (bound : ∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖(C * H t - K j t * C) (U t (x j))‖ ^ 2 ≤ k ^ 2) : ∑ j, ‖C (U T (x j)) - turn (r * T) • M j T (C (x j))‖ ^ 2 ≤ (T * k) ^ 2 := by
  set d : J → V := fun j => C (U T (x j)) - turn (r * T) • M j T (C (x j)) with hd
  set z : J → V := fun j => (M j T).symm (d j) with hz
  set D := √(∑ j, ‖d j‖ ^ 2) with hD
  have D0 : 0 ≤ D := Real.sqrt_nonneg _
  have DD : D ^ 2 = ∑ j, ‖d j‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let F : ℝ → ℂ := fun t => ∑ j, ⟪(U₀ t).symm (M j t (z j)), C ((U₀ t).symm (U t (x j)))⟫_ℂ
  let F' : ℝ → ℂ := fun t => ∑ j, (-Complex.I * conj (turn (r * t))) * ⟪M j t (z j), (C * H t - K j t * C) (U t (x j))⟫_ℂ
  have der : ∀ t, HasDerivAt F (F' t) t := fun t => by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have a := (hM j).moves (z j) t
    have c := (C.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hU.moves (x j) t)
    refine (a.inner ℂ c).congr_deriv ?_
    show ⟪(U₀ t).symm (M j t (z j)), C (-Complex.I • (U₀ t).symm (H t (U t (x j))))⟫_ℂ + ⟪-Complex.I • (U₀ t).symm (K j t (M j t (z j))), C ((U₀ t).symm (U t (x j)))⟫_ℂ = _
    have sym : ⟪K j t (M j t (z j)), C (U t (x j))⟫_ℂ = ⟪M j t (z j), K j t (C (U t (x j)))⟫_ℂ := by
      nth_rw 1 [← (hM j).sym t]
      rw [adjoint_inner_left]
    rw [map_smul, paced_back paced, paced_back paced, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, sym, ContinuousLinearMap.sub_apply, inner_sub_right, map_neg, Complex.conj_I]
    show _ = (-Complex.I * conj (turn (r * t))) * (⟪M j t (z j), C (H t (U t (x j)))⟫_ℂ - ⟪M j t (z j), K j t (C (U t (x j)))⟫_ℂ)
    ring
  have zz : ∀ j, ‖z j‖ = ‖d j‖ := fun j => LinearIsometryEquiv.norm_map _ _
  have le : ∀ t ∈ Set.Icc 0 T, ‖F' t‖ ≤ D * k := fun t ht => by
    have one : ‖-Complex.I * conj (turn (r * t))‖ = 1 := by rw [norm_mul, norm_neg, Complex.norm_I, RCLike.norm_conj, turn_norm, one_mul]
    refine (norm_sum_le_of_le (f := fun j => (-Complex.I * conj (turn (r * t))) * ⟪M j t (z j), (C * H t - K j t * C) (U t (x j))⟫_ℂ) (n := fun j => ‖d j‖ * ‖(C * H t - K j t * C) (U t (x j))‖) _ fun j _ => ?_).trans ?_
    · rw [norm_mul, one, one_mul]
      show _ ≤ ‖d j‖ * _
      rw [← zz, ← LinearIsometryEquiv.norm_map (M j t) (z j)]
      exact norm_inner_le_norm _ _
    · refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul_of_nonneg_left ?_ D0)
      rw [← Real.sqrt_sq k0]
      exact Real.sqrt_le_sqrt (bound t ht.1 ht.2)
  have m := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (der t).hasDerivWithinAt) le (Set.left_mem_Icc.mpr T0) (Set.right_mem_Icc.mpr T0)
  rw [sub_zero, Real.norm_of_nonneg T0] at m
  have e : F T - F 0 = conj (turn (r * T)) * ((D ^ 2 : ℝ) : ℂ) := by
    have tt : conj (turn (r * T)) * turn (r * T) = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, turn_norm]; simp
    rw [DD, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have a : ⟪(U₀ T).symm (M j T (z j)), C ((U₀ T).symm (U T (x j)))⟫_ℂ = conj (turn (r * T)) * ⟪d j, C (U T (x j))⟫_ℂ := by
      rw [paced_back paced, inner_smul_right, LinearIsometryEquiv.inner_map_map, hz, LinearIsometryEquiv.apply_symm_apply]
    have c : ⟪(U₀ 0).symm (M j 0 (z j)), C ((U₀ 0).symm (U 0 (x j)))⟫_ℂ = ⟪d j, M j T (C (x j))⟫_ℂ := by
      rw [(hM j).start, hU.start, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, ← LinearIsometryEquiv.inner_map_map (M j T), hz, LinearIsometryEquiv.apply_symm_apply]
    have n : ((‖d j‖ ^ 2 : ℝ) : ℂ) = ⟪d j, C (U T (x j))⟫_ℂ - turn (r * T) * ⟪d j, M j T (C (x j))⟫_ℂ := by
      rw [← inner_smul_right, ← inner_sub_right]
      show _ = ⟪d j, d j⟫_ℂ
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [a, c, n, mul_sub, ← mul_assoc, tt, one_mul]
  rw [e, norm_mul, RCLike.norm_conj, turn_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at m
  have : D ≤ T * k := by
    by_cases h0 : D = 0
    · rw [h0]; positivity
    · have pos : 0 < D := lt_of_le_of_ne D0 (Ne.symm h0)
      refine le_of_mul_le_mul_left ?_ pos
      calc D * D = D ^ 2 := (sq D).symm
        _ ≤ _ := m
        _ = _ := by ring
  show ∑ j, ‖d j‖ ^ 2 ≤ _
  rw [← DD]
  exact pow_le_pow_left₀ D0 this 2

end law

section matter
variable {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {b v : ι → V →L[ℂ] V} {ω : ι → ℝ} {s : Finset ι} {L : ℕ} {Φ : V} {Y : V →L[ℂ] V}

/-- **The energy with which matter and waves act on each other.** With the wave `i`, the matter takes up a quantum and does `v i`, or it gives a quantum and does the reverse of `v i`. -/
noncomputable def push (b v : ι → V →L[ℂ] V) (s : Finset ι) : V →L[ℂ] V := ∑ i ∈ s, (v i * b i + adjoint (v i * b i))

/-- **The same with a classical wave.** The hand of the wave `i` is replaced by the number at which it points at the time `t`. Only the matter is left as an operator, and the energy depends on time. -/
noncomputable def drive (v : ι → V →L[ℂ] V) (ω : ι → ℝ) (s : Finset ι) (w : ι → ℂ) (t : ℝ) : V →L[ℂ] V := ∑ i ∈ s, ((w i * turn (ω i * t)) • v i + adjoint ((w i * turn (ω i * t)) • v i))

/-- **Matter and waves that act on each other.** The hands `b i` belong to the waves and the operators `v i` to the matter. Without the interaction the law is `U₀`, and it turns the hands evenly. The law of the whole is `U`, and its additional energy `push b v s` does not depend on time. -/
structure Coupled (U₀ U : ℝ → V ≃ₗᵢ[ℂ] V) (b v : ι → V →L[ℂ] V) (ω : ι → ℝ) (s : Finset ι) : Prop where
  full : ∀ i, b i * adjoint (b i) = 1
  small : ∀ i, ‖b i‖ ≤ 1
  others : ∀ i j, b i * b j = b j * b i
  free : ∀ i j, i ≠ j → b i * adjoint (b j) = adjoint (b j) * b i
  apart : ∀ i j, v i * b j = b j * v i
  aside : ∀ i j, v i * adjoint (b j) = adjoint (b j) * v i
  ticks : ∀ i t x, b i (U₀ t x) = turn (ω i * t) • U₀ t (b i x)
  whole : Evolves U₀ U fun _ => push b v s

theorem star_mul' (A B : V →L[ℂ] V) : adjoint (A * B) = adjoint B * adjoint A := star_mul A B

theorem twice (A : V →L[ℂ] V) : adjoint (adjoint A) = A := adjoint_adjoint A

theorem sum_sym (f : ι → V →L[ℂ] V) (s : Finset ι) : adjoint (∑ i ∈ s, (f i + adjoint (f i))) = ∑ i ∈ s, (f i + adjoint (f i)) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, twice, add_comm]

theorem push_sym (b v : ι → V →L[ℂ] V) (s : Finset ι) : adjoint (push b v s) = push b v s := sum_sym _ _

theorem drive_sym (v : ι → V →L[ℂ] V) (ω : ι → ℝ) (s : Finset ι) (w : ι → ℂ) (t : ℝ) : adjoint (drive v ω s w t) = drive v ω s w t := sum_sym _ _

/-- What a law turns evenly, it turns evenly backwards for the reverse. -/
theorem turned_star {R : V ≃ₗᵢ[ℂ] V} {A : V →L[ℂ] V} {c : ℂ} (hc : ‖c‖ = 1) (h : ∀ x, A (R x) = c • R (A x)) (x : V) : adjoint A (R x) = conj c • R (adjoint A x) := by
  have cc : conj c * c = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]; simp
  refine ext_inner_left ℂ fun y => ?_
  obtain ⟨z, rfl⟩ := R.surjective y
  rw [adjoint_inner_right, h, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, adjoint_inner_right]

omit [CompleteSpace V] in
theorem word_more [DecidableEq ι] {D : ι → V →L[ℂ] V} {s' : Finset ι} (hY : Word D L s' Y) : Word D (L + 1) s' Y := by
  induction hY with
  | none => exact Word.none
  | more hk hl _ ih => exact Word.more hk (hl.trans (Nat.lt_succ_self L)) ih

omit [CompleteSpace V] in
/-- One more step of one hand. -/
theorem word_step [DecidableEq ι] {D : ι → V →L[ℂ] V} (com : ∀ i j, D i * D j = D j * D i) {s' : Finset ι} (hY : Word D L s' Y) {i : ι} (hi : i ∈ s') : Word D (L + 1) s' (D i * Y) := by
  induction hY with
  | none => exact absurd hi (Finset.notMem_empty i)
  | @more s' k l Y hk hl hY ih =>
    by_cases e : i = k
    · subst e
      rw [← mul_assoc, ← pow_succ']
      exact Word.more hk (Nat.succ_lt_succ hl) (word_more hY)
    · have c : D i * D k ^ l = D k ^ l * D i := (Commute.pow_right (show Commute (D i) (D k) from com i k) l).eq
      rw [← mul_assoc, c, mul_assoc]
      exact Word.more hk (hl.trans (Nat.lt_succ_self L)) (ih ((Finset.mem_insert.mp hi).resolve_left e))

section words
variable (h : Coupled U₀ U b v ω s)
include h

/-- The reverse of a hand puts a quantum into the wave. It keeps every length. -/
theorem Coupled.keeps (i : ι) (x : V) : ‖adjoint (b i) x‖ = ‖x‖ := by
  have e : ⟪adjoint (b i) x, adjoint (b i) x⟫_ℂ = ⟪x, x⟫_ℂ := by rw [adjoint_inner_left, ← ContinuousLinearMap.mul_apply, h.full, ContinuousLinearMap.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖adjoint (b i) x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e'

theorem Coupled.puts (i j : ι) : adjoint (b i) * adjoint (b j) = adjoint (b j) * adjoint (b i) := by rw [← star_mul', ← star_mul', h.others]

theorem Coupled.back_ticks (i : ι) (t : ℝ) (x : V) : adjoint (b i) (U₀ t x) = turn (-ω i * t) • U₀ t (adjoint (b i) x) := by
  rw [turned_star (turn_norm _) (h.ticks i t), turn_conj, neg_mul]

variable [DecidableEq ι]

theorem Coupled.length {s' : Finset ι} (hY : Word (fun i => adjoint (b i)) L s' Y) (x : V) : ‖Y x‖ = ‖x‖ := by
  induction hY with
  | none => rfl
  | @more s' k l Y _ _ _ ih =>
    have p : ∀ (l : ℕ) x, ‖(adjoint (b k) ^ l) x‖ = ‖x‖ := fun l => by
      induction l with
      | zero => intro x; rfl
      | succ l il => intro x; rw [pow_succ', ContinuousLinearMap.mul_apply, h.keeps, il]
    rw [ContinuousLinearMap.mul_apply, p, ih]

theorem Coupled.outside {s' : Finset ι} {i : ι} (hY : Word (fun i => adjoint (b i)) L s' Y) (hi : i ∉ s') : Commute (b i) Y := by
  induction hY with
  | none => exact Commute.one_right _
  | @more s' k l Y _ _ _ ih =>
    rw [Finset.mem_insert] at hi
    push_neg at hi
    exact (Commute.pow_right (show Commute (b i) (adjoint (b k)) from h.free i k hi.1) l).mul_right (ih hi.2)

/-- Some quanta are put in, in the order `Y`. Then a hand either does not notice it, or it takes out one of them. -/
theorem Coupled.lifts {s' : Finset ι} (hY : Word (fun i => adjoint (b i)) L s' Y) (i : ι) : Commute (b i) Y ∨ ∃ Z, Y = adjoint (b i) * Z ∧ Y = Z * adjoint (b i) ∧ ∀ x, ‖Z x‖ = ‖x‖ := by
  induction hY with
  | none => exact Or.inl (Commute.one_right _)
  | @more s' k l Y hk hl hY ih =>
    have p : ∀ (l : ℕ) x, ‖(adjoint (b k) ^ l) x‖ = ‖x‖ := fun l => by
      induction l with
      | zero => intro x; rfl
      | succ l il => intro x; rw [pow_succ', ContinuousLinearMap.mul_apply, h.keeps, il]
    by_cases e : i = k
    · subst e
      cases l with
      | zero => left; rw [pow_zero, one_mul]; exact h.outside hY hk
      | succ l =>
        have c := (Anyclocks.word_com (B := adjoint (b i)) (fun j _ => h.puts i j) hY).eq
        refine Or.inr ⟨adjoint (b i) ^ l * Y, by rw [pow_succ', mul_assoc], by rw [mul_assoc, ← c, ← mul_assoc, pow_succ], fun x => ?_⟩
        rw [ContinuousLinearMap.mul_apply, p, h.length hY]
    · have ck : Commute (b i) (adjoint (b k) ^ l) := Commute.pow_right (h.free i k e) l
      rcases ih with c | ⟨Z, h1, h2, h3⟩
      · exact Or.inl (ck.mul_right c)
      · refine Or.inr ⟨adjoint (b k) ^ l * Z, ?_, by rw [mul_assoc, ← h2], fun x => by rw [ContinuousLinearMap.mul_apply, p, h3]⟩
        have cc : adjoint (b k) ^ l * adjoint (b i) = adjoint (b i) * adjoint (b k) ^ l := (Commute.pow_left (show Commute (adjoint (b k)) (adjoint (b i)) from h.puts k i) l).eq
        rw [← mul_assoc, ← cc, mul_assoc, ← h1]

/-- **An interaction disturbs a hand only if its wave is empty.** The vector `x - (b i)† (b i) x` is the part of `x` in which the wave `i` has no quantum. -/
theorem Coupled.missed {s' : Finset ι} (hY : Word (fun i => adjoint (b i)) L s' Y) (i : ι) (x : V) : ‖(Y * b i - b i * Y) x‖ ≤ ‖x - adjoint (b i) (b i x)‖ := by
  rcases h.lifts hY i with c | ⟨Z, h1, h2, h3⟩
  · rw [c.eq, sub_self, ContinuousLinearMap.zero_apply, norm_zero]; exact norm_nonneg _
  · have a : (Y * b i) x = Z (adjoint (b i) (b i x)) := by rw [ContinuousLinearMap.mul_apply, h2]; rfl
    have c : (b i * Y) x = Z x := by rw [h1, ← mul_assoc, h.full, one_mul]
    rw [ContinuousLinearMap.sub_apply, a, c, ← map_sub, h3, norm_sub_rev]

theorem Coupled.commutes {s' : Finset ι} (hY : Word (fun i => adjoint (b i)) L s' Y) (x : V) : (Y * push b v s - push b v s * Y) x = ∑ i ∈ s, v i ((Y * b i - b i * Y) x) := by
  have c1 : ∀ i, v i * Y = Y * v i := fun i => (Anyclocks.word_com (fun k _ => h.aside i k) hY).eq
  have c2 : ∀ i, adjoint (b i) * Y = Y * adjoint (b i) := fun i => (Anyclocks.word_com (fun k _ => h.puts i k) hY).eq
  have c3 : ∀ i, adjoint (v i) * Y = Y * adjoint (v i) := fun i => (Anyclocks.word_com (fun k _ => by
    show adjoint (v i) * adjoint (b k) = adjoint (b k) * adjoint (v i)
    rw [← star_mul', ← star_mul', h.apart]) hY).eq
  have e : Y * push b v s - push b v s * Y = ∑ i ∈ s, v i * (Y * b i - b i * Y) := by
    rw [push, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have a : Y * (v i * b i) = v i * (Y * b i) := by rw [← mul_assoc, ← c1, mul_assoc]
    have b' : Y * adjoint (v i * b i) = adjoint (v i * b i) * Y := by rw [star_mul', ← mul_assoc, ← c2, mul_assoc, ← c3, mul_assoc]
    rw [mul_add, add_mul, a, b', mul_sub, mul_assoc (v i)]
    abel
  rw [e, ContinuousLinearMap.sum_apply]
  rfl

/-- Without the interaction the law turns any steps of the hands evenly. -/
theorem Coupled.rate {s' : Finset ι} (hY : Word (fun i => adjoint (b i)) L s' Y) : ∃ r : ℝ, ∀ t x, Y (U₀ t x) = turn (r * t) • U₀ t (Y x) := by
  induction hY with
  | none => exact ⟨0, fun t x => by simp [turn]⟩
  | @more s' k l Y _ _ _ ih =>
    obtain ⟨r, hr⟩ := ih
    have p : ∀ (l : ℕ) t x, (adjoint (b k) ^ l) (U₀ t x) = turn (l * -ω k * t) • U₀ t ((adjoint (b k) ^ l) x) := fun l t x => turn_steps (h.back_ticks k) l t x
    refine ⟨r + l * -ω k, fun t x => ?_⟩
    rw [ContinuousLinearMap.mul_apply, hr, map_smul, p, smul_smul, ← turn_add, ContinuousLinearMap.mul_apply]
    congr 2
    ring

/-- **The waves go on evenly, although matter acts on them**, as long as they are hardly ever empty. -/
theorem Coupled.steady (hY : Word (fun i => adjoint (b i)) L s Y) {ε T : ℝ} (e0 : 0 ≤ ε) (seldom : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ‖U t Φ - adjoint (b i) (b i (U t Φ))‖ ≤ ε) {r : ℝ} (hr : ∀ t x, Y (U₀ t x) = turn (r * t) • U₀ t (Y x)) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : ‖Y (U t Φ) - turn (r * t) • U t (Y Φ)‖ ≤ t * ((∑ i ∈ s, ‖v i‖) * ε) := by
  have G0 : 0 ≤ (∑ i ∈ s, ‖v i‖) * ε := mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) e0
  have d := drift (J := Unit) (M := fun _ => U) (K := fun _ _ => push b v s) h.whole (fun _ => h.whole) hr (fun _ => Φ) G0 t0 fun t' a c => by
    rw [Fintype.sum_unique]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [h.commutes hY, Finset.sum_mul]
    exact norm_sum_le_of_le _ fun i hi => ((v i).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((h.missed hY i _).trans (seldom t' a (c.trans tT) i hi)) (norm_nonneg _))
  rw [Fintype.sum_unique] at d
  exact le_of_sq_le_sq d (mul_nonneg t0 G0)

omit [DecidableEq ι] in
/-- If the reverse of a hand points nearly at the mirror image of `w`, the hand points nearly at `w`. -/
theorem Coupled.takes (i : ι) (u : V) {w : ℂ} (hw : ‖w‖ = 1) : ‖b i u - w • u‖ ≤ ‖adjoint (b i) u - conj w • u‖ := by
  have ww : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; simp
  have e : b i u - w • u = -(w • b i (adjoint (b i) u - conj w • u)) := by
    rw [map_sub, map_smul, ← ContinuousLinearMap.mul_apply (b i), h.full, ContinuousLinearMap.one_apply, smul_sub, smul_smul, ww, one_smul, neg_sub]
  rw [e, norm_neg, norm_smul, hw, one_mul]
  exact Anyclocks.below (h.small i) _

omit [DecidableEq ι] in
/-- What the matter feels if the hands point nearly at the numbers `w i * turn (ω i * t)`. -/
theorem Coupled.felt (w : ι → ℂ) (w1 : ∀ i, ‖w i‖ = 1) (t : ℝ) (u : V) : ‖(push b v s - drive v ω s w t) u‖ ≤ ∑ i ∈ s, 2 * ‖v i‖ * ‖adjoint (b i) u - conj (w i * turn (ω i * t)) • u‖ := by
  have e : (push b v s - drive v ω s w t) u = ∑ i ∈ s, (v i (b i u - (w i * turn (ω i * t)) • u) + adjoint (v i) (adjoint (b i) u - conj (w i * turn (ω i * t)) • u)) := by
    rw [push, drive, ← Finset.sum_sub_distrib, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have c : adjoint (v i * b i) = adjoint (v i) * adjoint (b i) := by rw [h.apart, star_mul']
    rw [c, map_smulₛₗ]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_sub, map_smul]
    abel
  rw [e]
  refine norm_sum_le_of_le _ fun i _ => (norm_add_le _ _).trans ?_
  have z1 : ‖w i * turn (ω i * t)‖ = 1 := by rw [norm_mul, w1, turn_norm, one_mul]
  have a := ((v i).le_opNorm (b i u - (w i * turn (ω i * t)) • u)).trans (mul_le_mul_of_nonneg_left (h.takes i u z1) (norm_nonneg _))
  have c := (adjoint (v i)).le_opNorm (adjoint (b i) u - conj (w i * turn (ω i * t)) • u)
  rw [LinearIsometryEquiv.norm_map] at c
  linarith

/-- **Matter in light, for any state.** Matter and waves act on each other. The law of the whole is `U`, and the energy between them does not depend on time. During the time `T` the waves are hardly ever empty: for each wave the chance for this is at most `ε ^ 2`. Then for every small number `x` the state is a mixture of finitely many histories `χ j`, all moved by the law of the whole.

* In the history `j` the hand of the wave `i` points at `w j i` at the time `0`, and it goes on at its own rate as if there were no matter.
* At every time the mixture shows what the state shows at this time, for everything that leaves the reversed hands alone. This includes everything about the matter.
* In the history `j` the matter follows a law that depends on time: the one with the energy `drive v ω s (w j)`, in which each hand is replaced by the moving number at which it points.

The errors of the hands and of the law are in the mean square over the histories. The number `G` is the strength of the interaction, the sum of all `‖v i‖`. If the waves are never empty, then all errors are as small as one likes. -/
theorem Coupled.mixed (one : ‖Φ‖ = 1) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T) (seldom : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ‖U t Φ - adjoint (b i) (b i (U t Φ))‖ ≤ ε) {x : ℝ} (x0 : 0 < x) {G y : ℝ} (hG : G = ∑ i ∈ s, ‖v i‖) (hy : y = x + 2 * (T * (G * ε))) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ j, ‖adjoint (b i) (U t (χ j)) - conj (w j i * turn (ω i * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ i ∈ s, ∑ j, ‖b i (U t (χ j)) - (w j i * turn (ω i * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → ‖∑ j, ⟪U t (χ j), B (U t (χ j))⟫_ℂ - ⟪U t Φ, B (U t Φ)⟫_ℂ‖ ≤ 2 * (T * (G * ε)) * ‖B‖) ∧
      (∑ j, ‖(push b v s - drive v ω s (w j) t) (U t (χ j))‖ ^ 2 ≤ (2 * G * y) ^ 2) ∧
      ∀ M : J → ℝ → V ≃ₗᵢ[ℂ] V, (∀ j, Evolves U₀ (M j) (drive v ω s (w j))) → ∑ j, ‖U t (χ j) - M j t (χ j)‖ ^ 2 ≤ (t * (2 * G * y)) ^ 2 := by
  -- the number of steps
  obtain ⟨L, hL⟩ := exists_nat_gt ((2 / x) ^ 2)
  have L0 : (0 : ℝ) < L := lt_of_le_of_lt (sq_nonneg _) hL
  have L1 : L ≠ 0 := by rintro rfl; simp at L0
  have few : 2 / √(L : ℝ) ≤ x := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr L0), mul_comm, ← div_le_iff₀ x0]
    exact Real.le_sqrt_of_sq_le hL.le
  have G0 : 0 ≤ G := by rw [hG]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ν0 : 0 ≤ T * (G * ε) := by positivity
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have small : ∀ i, ‖adjoint (b i)‖ ≤ 1 := fun i => by rw [LinearIsometryEquiv.norm_map]; exact h.small i
  obtain ⟨J, _, χ, z, z1, -, chance, near, seen⟩ := compared (p := fun _ => (1 : V →L[ℂ] V)) (q := fun i => adjoint (b i)) (fun i => Anyclocks.single (small i)) (fun i j => by rw [Anyclocks.alone, Anyclocks.alone]; exact h.puts i j) L1 Φ s
  simp only [Anyclocks.alone] at near seen
  rw [one, one_pow] at chance
  simp only [one, one_pow, mul_one] at near
  -- steps of the hands and the law
  have keep : ∀ Y, Word (fun i => adjoint (b i)) L s Y → ∀ t, 0 ≤ t → t ≤ T → ∃ q : ℂ, ‖q‖ = 1 ∧ ‖U t (Y Φ) - q • Y (U t Φ)‖ ≤ T * (G * ε) := fun Y hY t t0 tT => by
    obtain ⟨r, hr⟩ := h.rate hY
    have st := h.steady hY e0 seldom hr t0 tT
    rw [← hG] at st
    have q0 : turn (r * t) ≠ 0 := norm_ne_zero_iff.mp (by rw [turn_norm]; exact one_ne_zero)
    refine ⟨(turn (r * t))⁻¹, by rw [norm_inv, turn_norm, inv_one], ?_⟩
    have e : U t (Y Φ) - (turn (r * t))⁻¹ • Y (U t Φ) = -((turn (r * t))⁻¹ • (Y (U t Φ) - turn (r * t) • U t (Y Φ))) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ q0, one_smul, neg_sub]
    rw [e, norm_neg, norm_smul, norm_inv, turn_norm, inv_one, one_mul]
    exact st.trans (mul_le_mul_of_nonneg_right tT (mul_nonneg G0 e0))
  have go : ∀ Y, Word (fun i => adjoint (b i)) L s Y → ∀ i ∈ s, ∀ t, 0 ≤ t → t ≤ T → ‖adjoint (b i) (U t (Y Φ)) - turn (-ω i * t) • U t (adjoint (b i) (Y Φ))‖ ≤ 2 * (T * (G * ε)) := fun Y hY i hi t t0 tT => by
    obtain ⟨r, hr⟩ := h.rate hY
    have hr' : ∀ t x, (adjoint (b i) * Y) (U₀ t x) = turn ((r + -ω i) * t) • U₀ t ((adjoint (b i) * Y) x) := fun t x => by
      rw [ContinuousLinearMap.mul_apply, hr, map_smul, h.back_ticks, smul_smul, ← turn_add, ContinuousLinearMap.mul_apply]
      congr 2
      ring
    have a := h.steady hY e0 seldom hr t0 tT
    have c := h.steady (word_step (D := fun i => adjoint (b i)) h.puts hY hi) e0 seldom hr' t0 tT
    rw [← hG] at a c
    have tT' := mul_le_mul_of_nonneg_right tT (mul_nonneg G0 e0)
    have q0 : turn (r * t) ≠ 0 := norm_ne_zero_iff.mp (by rw [turn_norm]; exact one_ne_zero)
    have e : adjoint (b i) (U t (Y Φ)) - turn (-ω i * t) • U t (adjoint (b i) (Y Φ)) = (turn (r * t))⁻¹ • (((adjoint (b i) * Y) (U t Φ) - turn ((r + -ω i) * t) • U t ((adjoint (b i) * Y) Φ)) - adjoint (b i) (Y (U t Φ) - turn (r * t) • U t (Y Φ))) := by
      rw [add_mul, turn_add, map_sub, map_smul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, sub_sub_sub_cancel_left, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ q0, one_smul, mul_comm (turn (-ω i * t)), ← mul_assoc, inv_mul_cancel₀ q0, one_mul]
    rw [e, norm_smul, norm_inv, turn_norm, inv_one, one_mul]
    refine (norm_sub_le _ _).trans ?_
    have := (Anyclocks.below (small i) (Y (U t Φ) - turn (r * t) • U t (Y Φ))).trans a
    linarith
  -- the positions
  set w : J → ι → ℂ := fun j i => conj (z j i) with hw
  have w1 : ∀ j i, ‖w j i‖ = 1 := fun j i => by rw [hw]; simp only [RCLike.norm_conj, z1]
  have cw : ∀ j i t, conj (w j i * turn (ω i * t)) = z j i * turn (-ω i * t) := fun j i t => by
    rw [hw, map_mul, Complex.conj_conj, turn_conj, neg_mul]
  have hands : ∀ t, 0 ≤ t → t ≤ T → ∀ i ∈ s, ∑ j, ‖adjoint (b i) (U t (χ j)) - conj (w j i * turn (ω i * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2 := fun t t0 tT i hi => by
    let X : V →L[ℂ] V := adjoint (b i) * ((U t).toContinuousLinearEquiv : V →L[ℂ] V) - turn (-ω i * t) • (((U t).toContinuousLinearEquiv : V →L[ℂ] V) * adjoint (b i))
    have sq : ∀ u : V, ⟪X u, X u⟫_ℂ = ((‖X u‖ ^ 2 : ℝ) : ℂ) := fun u => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have a := seen X X 0 ((2 * (T * (G * ε))) ^ 2) fun Y hY => by
      rw [sub_zero, sq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (go Y hY i hi t t0 tT) 2
    simp only [sq] at a
    rw [sub_zero, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at a
    have c : ∑ j, ‖adjoint (b i) (χ j) - z j i • χ j‖ ^ 2 ≤ x ^ 2 := by
      refine (near i hi).trans ((le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity) few 2))
      rw [div_pow, Real.sq_sqrt L0.le]
      norm_num
    rw [hy]
    refine mink x0.le (by positivity) (fun _ => norm_nonneg _) (fun j => ?_) c a
    have e : adjoint (b i) (U t (χ j)) - conj (w j i * turn (ω i * t)) • U t (χ j) = turn (-ω i * t) • U t (adjoint (b i) (χ j) - z j i • χ j) + X (χ j) := by
      show _ = _ + (adjoint (b i) (U t (χ j)) - turn (-ω i * t) • U t (adjoint (b i) (χ j)))
      rw [cw, map_sub, map_smul, smul_sub, smul_smul, mul_comm (z j i)]
      abel
    rw [e]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, turn_norm, one_mul, LinearIsometryEquiv.norm_map]
  have unit : ∀ j i t, ‖w j i * turn (ω i * t)‖ = 1 := fun j i t => by rw [norm_mul, w1, turn_norm, one_mul]
  have force : ∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖(push b v s - drive v ω s (w j) t) (U t (χ j))‖ ^ 2 ≤ (2 * G * y) ^ 2 := fun t t0 tT => by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h.felt (w j) (w1 j) t (U t (χ j))) 2).trans ?_
    rw [hG, Finset.mul_sum]
    exact minks (a := fun i j => ‖adjoint (b i) (U t (χ j)) - conj (w j i * turn (ω i * t)) • U t (χ j)‖) y0 (fun i => by positivity) (fun i j => norm_nonneg _) s (hands t t0 tT)
  refine ⟨J, inferInstance, χ, w, w1, ?_, fun t t0 tT => ⟨hands t t0 tT, fun i hi => ?_, fun B hB => ?_, force t t0 tT, fun M hM => ?_⟩⟩
  · have a := seen 1 1 1 0 fun Y hY => by
      rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, h.length hY, one]
      simp
    have e : ∑ j, ⟪(1 : V →L[ℂ] V) (χ j), (1 : V →L[ℂ] V) (χ j)⟫_ℂ = ((∑ j, ‖χ j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]
      rfl
    rw [e] at a
    exact_mod_cast sub_eq_zero.mp (norm_le_zero_iff.mp a)
  · exact (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h.takes i _ (unit j i t)) 2).trans (hands t t0 tT i hi)
  · refine seen ((U t).toContinuousLinearEquiv : V →L[ℂ] V) (B * ((U t).toContinuousLinearEquiv : V →L[ℂ] V)) ⟪U t Φ, B (U t Φ)⟫_ℂ _ fun Y hY => ?_
    show ‖⟪U t (Y Φ), B (U t (Y Φ))⟫_ℂ - ⟪U t Φ, B (U t Φ)⟫_ℂ‖ ≤ _
    obtain ⟨q, q1, hq⟩ := keep Y hY t t0 tT
    have n1 : ‖U t (Y Φ)‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map, h.length hY, one]
    have n2 : ‖Y (U t Φ)‖ ≤ 1 := by rw [h.length hY, LinearIsometryEquiv.norm_map, one]
    have a := Anyclocks.near_same (X := 1) (X' := B) q1 n1 n2 hq
    have c := Anyclocks.same_after (X := 1) (X' := B) (Φ := U t Φ) (η := 0) (fun v => (h.length hY v).le) (by rw [one_mul, mul_one]) (Anyclocks.word_com hB hY).eq (by rw [LinearIsometryEquiv.norm_map, one]) le_rfl (by
      rw [ContinuousLinearMap.one_apply, h.length hY]
      simp)
    rw [zero_mul] at c
    have c' := sub_eq_zero.mp (norm_le_zero_iff.mp c)
    simp only [ContinuousLinearMap.one_apply] at a c'
    rw [c'] at a
    have n3 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact a.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) n3) (norm_nonneg _))
  · have d := drift (C := 1) (r := 0) h.whole hM (fun t x => by rw [zero_mul]; simp [turn]) χ (k := 2 * G * y) (by positivity) t0 fun t' a c => by
      simp only [one_mul, mul_one]
      exact force t' a (c.trans tT)
    simpa [turn] using d

/-- **Matter in light, for a state that never changes.** This is `mixed` for a state `Φ` that the law of the whole only multiplies by a number. It is enough that the waves are hardly ever empty in `Φ`. At every time the mixture shows what `Φ` shows, so nothing changes in the mean. But in each history the waves move, and the matter obeys a law that depends on time. -/
theorem Coupled.matter (one : ‖Φ‖ = 1) (rest : ∀ t, ∃ p : ℂ, U t Φ = p • Φ) {ε T : ℝ} (e0 : 0 ≤ ε) (T0 : 0 ≤ T) (seldom : ∀ i ∈ s, ‖Φ - adjoint (b i) (b i Φ)‖ ≤ ε) {x : ℝ} (x0 : 0 < x) {G y : ℝ} (hG : G = ∑ i ∈ s, ‖v i‖) (hy : y = x + 2 * (T * (G * ε))) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → V) (w : J → ι → ℂ), (∀ j i, ‖w j i‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ ∀ t, 0 ≤ t → t ≤ T →
      (∀ i ∈ s, ∑ j, ‖b i (U t (χ j)) - (w j i * turn (ω i * t)) • U t (χ j)‖ ^ 2 ≤ y ^ 2) ∧
      (∀ B : V →L[ℂ] V, (∀ i ∈ s, B * adjoint (b i) = adjoint (b i) * B) → ‖∑ j, ⟪U t (χ j), B (U t (χ j))⟫_ℂ - ⟪Φ, B Φ⟫_ℂ‖ ≤ 2 * (T * (G * ε)) * ‖B‖) ∧
      ∀ M : J → ℝ → V ≃ₗᵢ[ℂ] V, (∀ j, Evolves U₀ (M j) (drive v ω s (w j))) → ∑ j, ‖U t (χ j) - M j t (χ j)‖ ^ 2 ≤ (t * (2 * G * y)) ^ 2 := by
  have p1 : ∀ (t : ℝ) (p : ℂ), U t Φ = p • Φ → ‖p‖ = 1 := fun t p hp => by
    have := congrArg norm hp
    rwa [LinearIsometryEquiv.norm_map, norm_smul, one, mul_one, eq_comm] at this
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := h.mixed one e0 T0 (fun t _ _ i hi => by
    obtain ⟨p, hp⟩ := rest t
    rw [hp, map_smul, map_smul, ← smul_sub, norm_smul, p1 t p hp, one_mul]
    exact seldom i hi) x0 hG hy
  refine ⟨J, i, χ, w, w1, sum, fun t t0 tT => ?_⟩
  obtain ⟨-, a, c, -, d⟩ := all t t0 tT
  refine ⟨a, fun B hB => ?_, d⟩
  obtain ⟨p, hp⟩ := rest t
  have e : ⟪U t Φ, B (U t Φ)⟫_ℂ = ⟪Φ, B Φ⟫_ℂ := by
    rw [hp, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, p1 t p hp]
    simp
  rw [← e]
  exact c B hB

end words

end matter

#print axioms paced_back
#print axioms drift
#print axioms star_mul'
#print axioms twice
#print axioms sum_sym
#print axioms push_sym
#print axioms drive_sym
#print axioms turned_star
#print axioms word_more
#print axioms word_step
#print axioms Coupled.keeps
#print axioms Coupled.puts
#print axioms Coupled.back_ticks
#print axioms Coupled.length
#print axioms Coupled.outside
#print axioms Coupled.lifts
#print axioms Coupled.missed
#print axioms Coupled.commutes
#print axioms Coupled.rate
#print axioms Coupled.steady
#print axioms Coupled.takes
#print axioms Coupled.felt
#print axioms Coupled.mixed
#print axioms Coupled.matter
end Inlight
