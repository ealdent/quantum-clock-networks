import Ladder
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- Many waves that share one clock. The size of the universe ties waves to each other that do not act on each other directly. How
   many waves can a term of a given order tie together? -/
namespace Ties
open Set Filter Topology MvPolynomial Finset

/-- **Any start.** H is the energy of one wave, X belongs to this wave, and R is the energy of all others. Compared with the
    wave alone, the first-order change of X gets the mean of R, as in `Between.through_mean`, and one more term. It is the amount by which the
    change of X under H and the energy of the others vary together at the start. -/
theorem any_start {A : Type*} [Ring A] [Algebra ℂ A] (ω : A →ₗ[ℂ] ℂ) {H X R : A} (h : Commute H R) (x : Commute X R) :
    ω ((H + R) ^ 2 * X - X * (H + R) ^ 2) = ω (H ^ 2 * X - X * H ^ 2) + 2 * ω R * ω (H * X - X * H) + 2 * (ω ((H * X - X * H) * R) - ω (H * X - X * H) * ω R) := by
  have e : (H + R) ^ 2 * X - X * (H + R) ^ 2 = (H ^ 2 * X - X * H ^ 2) + ((H * X - X * H) * R + (H * X - X * H) * R) := by
    have r1 : R * X = X * R := x.eq.symm
    have r2 : R * H = H * R := h.eq.symm
    have a1 : R * H * X = H * X * R := by rw [r2, mul_assoc, r1, mul_assoc]
    have a2 : R * (R * X) = X * R * R := by rw [r1, ← mul_assoc, r1]
    have a3 : H * (R * X) = H * X * R := by rw [r1, mul_assoc]
    have e1 : (H + R) ^ 2 * X = H ^ 2 * X + H * X * R + H * X * R + X * R * R := by
      calc (H + R) ^ 2 * X = H ^ 2 * X + H * (R * X) + R * H * X + R * (R * X) := by noncomm_ring
        _ = _ := by rw [a1, a2, a3]
    have e2 : X * (H + R) ^ 2 = X * H ^ 2 + X * H * R + X * H * R + X * R * R := by
      calc X * (H + R) ^ 2 = X * H ^ 2 + X * H * R + X * (R * H) + X * R * R := by noncomm_ring
        _ = _ := by rw [r2]; noncomm_ring
    rw [e1, e2]; noncomm_ring
  rw [e, map_add, map_add]; ring

variable {ι : Type*} [DecidableEq ι]

/-- **Functions that tie at most m waves.** Each of their terms has the amplitudes of at most m different waves. A sum of functions of m
    waves each is of this kind, however many waves occur in the sum. -/
def upTo (ι : Type*) (m : ℕ) : Submodule ℂ (MvPolynomial ι ℂ) where
  carrier := {p | ∀ d : ι →₀ ℕ, m < d.support.card → coeff d p = 0}
  add_mem' hp hq d h := by rw [coeff_add, hp d h, hq d h, add_zero]
  zero_mem' d _ := coeff_zero d
  smul_mem' c p hp d h := by rw [coeff_smul, hp d h, smul_zero]

omit [DecidableEq ι] in
theorem upTo_le {a b : ℕ} (h : a ≤ b) : upTo ι a ≤ upTo ι b := fun _ hp d hd => hp d (h.trans_lt hd)

theorem term {m : ℕ} {d : ι →₀ ℕ} (h : d.support.card ≤ m) (c : ℂ) : monomial d c ∈ upTo ι m := fun e he => by
  rw [coeff_monomial, if_neg]; rintro rfl; omega

theorem number (c : ℂ) (m : ℕ) : C c ∈ upTo ι m := term (d := 0) (by simp) c

omit [DecidableEq ι] in
/-- It is enough to check single terms. -/
theorem by_terms {m k : ℕ} (L : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ) (h : ∀ d : ι →₀ ℕ, d.support.card ≤ m → L (monomial d 1) ∈ upTo ι k) {p : MvPolynomial ι ℂ} (hp : p ∈ upTo ι m) : L p ∈ upTo ι k := by
  rw [← support_sum_monomial_coeff p, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : d.support.card ≤ m := by
    by_contra no; exact (mem_support_iff.mp hd) (hp d (not_le.mp no))
  rw [show monomial d (coeff d p) = coeff d p • monomial d (1 : ℂ) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  exact Submodule.smul_mem _ _ (h d hc)

omit [DecidableEq ι] in
theorem product {a b : ℕ} {p q : MvPolynomial ι ℂ} (hp : p ∈ upTo ι a) (hq : q ∈ upTo ι b) : p * q ∈ upTo ι (a + b) := fun d hd => by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : a < x.1.support.card
  · rw [hp _ h1, zero_mul]
  · rw [hq _ ?_, mul_zero]
    have := Finset.card_le_card (hx ▸ Finsupp.support_add : d.support ⊆ x.1.support ∪ x.2.support)
    have := Finset.card_union_le x.1.support x.2.support
    omega

variable [Fintype ι]

/-- The derivative by the amplitude of the wave j. -/
noncomputable def slope (j : ι) : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ := (pderiv (R := ℂ) j).toLinearMap

/-- The kinetic term of all waves, and the form that belongs to it. Each wave acts by itself. -/
noncomputable def kin : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ := ∑ j, slope j ∘ₗ slope j
noncomputable def form : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ := ∑ j, (LinearMap.mul ℂ (MvPolynomial ι ℂ)).compl₁₂ (slope j) (slope j)

omit [DecidableEq ι] in
theorem form_is (p q : MvPolynomial ι ℂ) : form p q = ∑ j, pderiv j p * pderiv j q := by simp [form, slope]

theorem kin_ties {m : ℕ} {p : MvPolynomial ι ℂ} (hp : p ∈ upTo ι m) : kin p ∈ upTo ι m := by
  refine by_terms kin (fun d hd => ?_) hp
  simp only [kin, slope, LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe, pderiv_monomial]
  refine Submodule.sum_mem _ fun j _ => term ((Finset.card_le_card ?_).trans hd) _
  exact (Finsupp.support_tsub).trans Finsupp.support_tsub

/-- **The kinetic term joins two groups of waves only at a common wave.** So the groups together have one wave less than the two separately. -/
theorem form_ties {a b : ℕ} {p q : MvPolynomial ι ℂ} (hp : p ∈ upTo ι (a + 1)) (hq : q ∈ upTo ι (b + 1)) : form p q ∈ upTo ι (a + b + 1) := by
  refine by_terms (form.flip q) (fun d hd => ?_) hp
  refine by_terms (form (monomial d 1)) (fun e he => ?_) hq
  rw [form_is]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [pderiv_monomial, pderiv_monomial, monomial_mul]
  by_cases h1 : d j = 0
  · simp [h1]
  by_cases h2 : e j = 0
  · simp [h2]
  refine term ?_ _
  have s : (d - Finsupp.single j 1 + (e - Finsupp.single j 1)).support ⊆ d.support ∪ e.support := Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_tsub Finsupp.support_tsub)
  have i : 0 < (d.support ∩ e.support).card := Finset.card_pos.mpr ⟨j, by simp [h1, h2]⟩
  have := Finset.card_le_card s
  have := Finset.card_union_add_card_inter d.support e.support
  omega

/-- What satisfies a linear equation without a source, and is zero at one time, is zero before and after. -/
theorem gone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} {t : ℝ} (d : ∀ z ∈ Ioc 0 t, HasDerivWithinAt f (f' z) (Ioc 0 t) z) (start : f t = 0)
    (r : ∀ s ∈ Ioc 0 t, ∃ K, 0 ≤ K ∧ ∀ z ∈ Icc s t, ‖f' z‖ ≤ K * ‖f z‖) : ∀ z ∈ Ioc 0 t, f z = 0 := by
  intro z hz
  obtain ⟨K, K0, hK⟩ := r (z / 2) ⟨by linarith [hz.1], by linarith [hz.1, hz.2]⟩
  have key : ∀ c : ℝ, 0 ≤ c → c * ‖f z‖ ≤ Real.exp ((K + 0 + 1) * (t - z / 2)) := fun c c0 => by
    have m : MapsTo (fun x => x + z / 2) (Ioc 0 (t - z / 2)) (Ioc 0 t) := fun x hx => ⟨by linarith [hx.1, hz.1], by linarith [hx.2]⟩
    have b := Ladder.stays_bounded (f := fun x => c • f (x + z / 2)) (f' := fun x => c • f' (x + z / 2)) (t := t - z / 2) (K := K) (M := 0) K0 le_rfl
      (fun x hx => by
        have h1 : HasDerivWithinAt (fun x : ℝ => x + z / 2) 1 (Ioc 0 (t - z / 2)) x := ((hasDerivAt_id x).add_const _).hasDerivWithinAt
        have h2 := (d _ (m hx)).scomp x h1 m
        rw [one_smul] at h2
        exact h2.const_smul c)
      (fun x hx => by
        have := hK (x + z / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [norm_smul, norm_smul, add_zero, Real.norm_of_nonneg c0]; nlinarith)
      (z / 2) ⟨by linarith [hz.1], by linarith [hz.2]⟩
    simp only [sub_add_cancel, add_halves, start, smul_zero, norm_zero, zero_add, one_mul, norm_smul, Real.norm_of_nonneg c0] at b
    exact b
  by_contra no
  have p : 0 < ‖f z‖ := norm_pos_iff.mpr no
  have := key ((Real.exp ((K + 0 + 1) * (t - z / 2)) + 1) / ‖f z‖) (by positivity)
  rw [div_mul_cancel₀ _ p.ne'] at this
  linarith

theorem entries {κ : Type*} [Fintype κ] {f : ℝ → κ → ℂ} {f' : κ → ℂ} {s : Set ℝ} {z : ℝ} (h : ∀ i, HasDerivWithinAt (fun z => f z i) (f' i) s z) : HasDerivWithinAt f f' s z :=
  hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (hasFDerivWithinAt_pi'.mpr fun i => (h i).hasFDerivWithinAt.congr_fderiv (by ext; simp))

omit [Fintype ι] in
/-- **A linear equation that respects the groups keeps them.** y is a polynomial at each time, with terms from a fixed finite list D. -/
theorem kept {L : ℝ → MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ} {B y : ℝ → MvPolynomial ι ℂ} {m : ℕ} {t : ℝ} {D : Finset (ι →₀ ℕ)} (hD : ∀ z ∈ Ioc 0 t, (y z).support ⊆ D)
    (cont : ∀ d e, ContinuousOn (fun z => coeff d (L z (monomial e 1))) (Ioc 0 t)) (hL : ∀ z ∈ Ioc 0 t, ∀ p ∈ upTo ι m, L z p ∈ upTo ι m) (hB : ∀ z ∈ Ioc 0 t, B z ∈ upTo ι m)
    (ode : ∀ z ∈ Ioc 0 t, ∀ d, HasDerivWithinAt (fun z => coeff d (y z)) (coeff d (L z (y z) + B z)) (Ioc 0 t) z) (start : y t ∈ upTo ι m) : ∀ z ∈ Ioc 0 t, y z ∈ upTo ι m := by
  -- the coefficients of the terms with more than m waves
  let f : ℝ → D → ℂ := fun z d => if m < (d : ι →₀ ℕ).support.card then coeff d (y z) else 0
  let f' : ℝ → D → ℂ := fun z d => if m < (d : ι →₀ ℕ).support.card then coeff d (L z (y z) + B z) else 0
  have hd : ∀ z ∈ Ioc 0 t, HasDerivWithinAt f (f' z) (Ioc 0 t) z := fun z hz => by
    refine entries fun d => ?_
    by_cases h : m < (d : ι →₀ ℕ).support.card
    · simpa only [f, f', h, if_true] using ode z hz d
    · simpa only [f, f', h, if_false] using hasDerivWithinAt_const z _ (0 : ℂ)
  have split : ∀ z ∈ Ioc 0 t, ∀ d : ι →₀ ℕ, m < d.support.card → coeff d (L z (y z) + B z) = ∑ e : D, f z e * coeff d (L z (monomial e 1)) := fun z hz d h => by
    have s : y z = ∑ e : D, monomial (e : ι →₀ ℕ) (coeff e (y z)) := by
      rw [Finset.sum_coe_sort D (fun e => monomial e (coeff e (y z)))]
      conv_lhs => rw [← support_sum_monomial_coeff (y z)]
      exact Finset.sum_subset (hD z hz) fun e _ he => by rw [notMem_support_iff.mp he, map_zero]
    rw [coeff_add, hB z hz d h, add_zero]
    conv_lhs => rw [s, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show monomial (e : ι →₀ ℕ) (coeff e (y z)) = coeff e (y z) • monomial (e : ι →₀ ℕ) (1 : ℂ) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul, smul_eq_mul]
    by_cases k : m < (e : ι →₀ ℕ).support.card
    · simp only [f, k, if_true]
    · rw [hL z hz _ (term (not_lt.mp k) 1) d h, mul_zero, mul_zero]
  have zero := gone hd (by funext d; by_cases h : m < (d : ι →₀ ℕ).support.card
                           · simp only [f, h, if_true, Pi.zero_apply]; exact start d h
                           · simp only [f, h, if_false, Pi.zero_apply]) fun s hs => by
    have cs : ContinuousOn (fun z => ∑ d : D, ∑ e : D, ‖coeff (d : ι →₀ ℕ) (L z (monomial (e : ι →₀ ℕ) 1))‖) (Icc s t) :=
      continuousOn_finset_sum _ fun d _ => continuousOn_finset_sum _ fun e _ => ((cont d e).mono fun x hx => ⟨hs.1.trans_le hx.1, hx.2⟩).norm
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn cs
    refine ⟨K, (norm_nonneg _).trans (hK s ⟨le_rfl, hs.2⟩), fun z hz => ?_⟩
    have z0 : z ∈ Ioc 0 t := ⟨hs.1.trans_le hz.1, hz.2⟩
    have K0 : 0 ≤ K := (norm_nonneg _).trans (hK z hz)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun d => ?_
    by_cases h : m < (d : ι →₀ ℕ).support.card
    · simp only [f', h, if_true]
      rw [split z z0 d h]
      calc ‖∑ e : D, f z e * coeff (d : ι →₀ ℕ) (L z (monomial (e : ι →₀ ℕ) 1))‖ ≤ ∑ e : D, ‖f z‖ * ‖coeff (d : ι →₀ ℕ) (L z (monomial (e : ι →₀ ℕ) 1))‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => by rw [norm_mul]; gcongr; exact norm_le_pi_norm (f z) e)
        _ = ‖f z‖ * ∑ e : D, ‖coeff (d : ι →₀ ℕ) (L z (monomial (e : ι →₀ ℕ) 1))‖ := by rw [Finset.mul_sum]
        _ ≤ ‖f z‖ * K := by
            gcongr
            refine le_trans ?_ ((le_abs_self _).trans (hK z hz))
            exact Finset.single_le_sum (f := fun d : D => ∑ e : D, ‖coeff (d : ι →₀ ℕ) (L z (monomial (e : ι →₀ ℕ) 1))‖) (fun d _ => Finset.sum_nonneg fun e _ => norm_nonneg _) (Finset.mem_univ d)
        _ = K * ‖f z‖ := mul_comm _ _
    · simp only [f', h, if_false, norm_zero]; positivity
  intro z hz d h
  by_cases k : d ∈ D
  · have := congrFun (zero z hz) ⟨d, k⟩
    simpa only [f, h, if_true, Pi.zero_apply] using this
  · exact notMem_support_iff.mp fun q => k (hD z hz q)

/-- The terms of the order n that come from lower orders. They are there because the size is a quantum variable. -/
noncomputable def older (p c : ℂ) (v w : ℕ → ℝ → MvPolynomial ι ℂ) (K : ℕ → ℝ → ℂ) : ℕ → ℝ → MvPolynomial ι ℂ
  | 0, z => C (K 0 z)
  | n + 1, z => Complex.I • w n z + (Complex.I * p - 2 * c) • v n z - ∑ x ∈ antidiagonal n, v x.1 z * v x.2 z + C (K (n + 1) z)

/-- **The whole constraint for waves that share the size, order by order.** z is one over the size. The logarithm of the state is i times the
    sum of κⁿ τ n, with the time of the matter taken out. v and w are the first and the second derivative by the logarithm of the size. U n is what the waves do to
    themselves. Each order is a polynomial in the amplitudes. -/
structure Shared (β p c : ℂ) (U : ℕ → MvPolynomial ι ℂ) (K : ℕ → ℝ → ℂ) (τ v w : ℕ → ℝ → MvPolynomial ι ℂ) (t : ℝ) : Prop where
  polynomial : ∀ n, ∃ D : Finset (ι →₀ ℕ), ∀ z ∈ Ioc 0 t, (τ n z).support ⊆ D
  first : ∀ n, ∀ z ∈ Ioc 0 t, ∀ d, HasDerivWithinAt (fun z => coeff d (τ n z)) (-(z : ℂ)⁻¹ * coeff d (v n z)) (Ioc 0 t) z
  second : ∀ n, ∀ z ∈ Ioc 0 t, ∀ d, HasDerivWithinAt (fun z => coeff d (v n z)) (-(z : ℂ)⁻¹ * coeff d (w n z)) (Ioc 0 t) z
  constraint : ∀ n, ∀ z ∈ Ioc 0 t, (β * (z : ℂ)⁻¹ ^ 3) • v n z = -Complex.I • kin (τ n z) + ∑ x ∈ antidiagonal n, form (τ x.1 z) (τ x.2 z) + (z : ℂ)⁻¹ ^ 4 • U n + older p c v w K n z

omit [DecidableEq ι] [Fintype ι] in
/-- If a curve stays in a group, so does its rate. -/
theorem rate_in {y v : ℝ → MvPolynomial ι ℂ} {m : ℕ} {t : ℝ} (d1 : ∀ z ∈ Ioc 0 t, ∀ d, HasDerivWithinAt (fun z => coeff d (y z)) (-(z : ℂ)⁻¹ * coeff d (v z)) (Ioc 0 t) z)
    (h : ∀ z ∈ Ioc 0 t, y z ∈ upTo ι m) : ∀ z ∈ Ioc 0 t, v z ∈ upTo ι m := by
  intro z hz d hd
  have h0 : HasDerivWithinAt (fun z => coeff d (y z)) 0 (Ioc 0 t) z := (hasDerivWithinAt_const z _ (0 : ℂ)).congr (fun x hx => h x hx d hd) (h z hz d hd)
  have e := (uniqueDiffOn_Ioc 0 t z hz).eq_deriv _ (d1 z hz d) h0
  have z0 : -(z : ℂ)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by exact_mod_cast hz.1.ne'))
  exact (mul_eq_zero.mp e).resolve_left z0

omit [DecidableEq ι] in
theorem form_symm (p q : MvPolynomial ι ℂ) : form p q = form q p := by rw [form_is, form_is]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **At the order n the size ties at most n + 1 waves.** The waves do not act on each other directly, and they start in this way, for example without ties. This holds for
    the whole constraint, at all orders, at every later size and for any number of waves. So ties of three waves are absent in the first correction, and they are
    of the second order in the strength of gravity. -/
theorem at_most {β p c : ℂ} {U : ℕ → MvPolynomial ι ℂ} {K : ℕ → ℝ → ℂ} {τ v w : ℕ → ℝ → MvPolynomial ι ℂ} {t : ℝ} (hβ : β ≠ 0) (s : Shared β p c U K τ v w t) (hU : ∀ n, U n ∈ upTo ι (n + 1))
    (free : ∀ z ∈ Ioc 0 t, τ 0 z ∈ upTo ι 1) (start : ∀ n, τ n t ∈ upTo ι (n + 1)) (n : ℕ) : ∀ z ∈ Ioc 0 t, τ n z ∈ upTo ι (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact free
    have hv : ∀ k, k ≤ n → ∀ z ∈ Ioc 0 t, v k z ∈ upTo ι (k + 1) := fun k hk => rate_in (s.first k) (ih k (by omega))
    have hw : ∀ z ∈ Ioc 0 t, w n z ∈ upTo ι (n + 1) := rate_in (s.second n) (hv n le_rfl)
    have hold : ∀ z ∈ Ioc 0 t, older p c v w K (n + 1) z ∈ upTo ι (n + 1 + 1) := fun z hz => by
      refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (upTo_le (by omega) (hw z hz))) (Submodule.smul_mem _ _ (upTo_le (by omega) (hv n le_rfl z hz)))) ?_) (number _ _)
      refine Submodule.sum_mem _ fun x hx => ?_
      have hx' := Finset.mem_antidiagonal.mp hx
      have := product (hv x.1 (by omega) z hz) (hv x.2 (by omega) z hz)
      rwa [show x.1 + 1 + (x.2 + 1) = n + 1 + 1 by omega] at this
    -- the two terms with the order itself, and the others
    let mid : ℝ → MvPolynomial ι ℂ := fun z => ∑ x ∈ antidiagonal (n + 1), if x.1 = 0 ∨ x.2 = 0 then 0 else form (τ x.1 z) (τ x.2 z)
    have hmid : ∀ z ∈ Ioc 0 t, mid z ∈ upTo ι (n + 1 + 1) := fun z hz => by
      refine Submodule.sum_mem _ fun x hx => ?_
      have hx' := Finset.mem_antidiagonal.mp hx
      split_ifs with h
      · exact Submodule.zero_mem _
      · have := form_ties (ih x.1 (by omega) z hz) (ih x.2 (by omega) z hz)
        rwa [hx'] at this
    have cut : ∀ z, ∑ x ∈ antidiagonal (n + 1), form (τ x.1 z) (τ x.2 z) = mid z + (2 : ℂ) • form (τ 0 z) (τ (n + 1) z) := fun z => by
      have e : ∀ x ∈ antidiagonal (n + 1), form (τ x.1 z) (τ x.2 z) = (if x.1 = 0 ∨ x.2 = 0 then 0 else form (τ x.1 z) (τ x.2 z)) + ((if x = (0, n + 1) then form (τ 0 z) (τ (n + 1) z) else 0) + if x = (n + 1, 0) then form (τ 0 z) (τ (n + 1) z) else 0) := fun x hx => by
        have hx' := Finset.mem_antidiagonal.mp hx
        obtain ⟨a, b⟩ := x
        simp only at hx' ⊢
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · obtain rfl : b = n + 1 := by omega
          simp
        · rcases Nat.eq_zero_or_pos b with rfl | hb
          · obtain rfl : a = n + 1 := by omega
            simp [form_symm (τ (n + 1) z)]
          · simp [ha.ne', hb.ne']
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (by simp), if_pos (by simp), two_smul]
    let g : ℝ → ℂ := fun z => -((z : ℂ) ^ 2 / β)
    have cg : Continuous g := by simp only [g]; fun_prop
    let L : ℝ → MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ := fun z => g z • (-Complex.I • kin + (2 : ℂ) • form (τ 0 z))
    obtain ⟨D, hD⟩ := s.polynomial (n + 1)
    obtain ⟨D₀, hD₀⟩ := s.polynomial 0
    refine kept (L := L) (B := fun z => g z • (mid z + (z : ℂ)⁻¹ ^ 4 • U (n + 1) + older p c v w K (n + 1) z)) hD (fun d e => ?_) (fun z hz q hq => ?_) (fun z hz => ?_) (fun z hz d => ?_) (start (n + 1))
    · have c0 : ContinuousOn (fun z => coeff d (form (τ 0 z) (monomial e 1))) (Ioc 0 t) := by
        have c1 : ContinuousOn (fun z => ∑ p ∈ D₀, coeff p (τ 0 z) * coeff d (form (monomial p 1) (monomial e 1))) (Ioc 0 t) :=
          continuousOn_finset_sum _ fun p _ => (show ContinuousOn (fun z => coeff p (τ 0 z)) (Ioc 0 t) from fun z hz => (s.first 0 z hz p).continuousWithinAt).mul continuousOn_const
        refine c1.congr fun z hz => ?_
        have e1 : τ 0 z = ∑ p ∈ D₀, coeff p (τ 0 z) • monomial p (1 : ℂ) := by
          conv_lhs => rw [← support_sum_monomial_coeff (τ 0 z)]
          simp only [smul_monomial, smul_eq_mul, mul_one]
          exact Finset.sum_subset (hD₀ z hz) fun p _ hp => by rw [notMem_support_iff.mp hp, map_zero]
        conv_lhs => rw [e1]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, coeff_sum, coeff_smul, smul_eq_mul]
      have : ∀ z, coeff d (L z (monomial e 1)) = g z * (-Complex.I * coeff d (kin (monomial e 1)) + 2 * coeff d (form (τ 0 z) (monomial e 1))) := fun z => by
        simp only [L, LinearMap.smul_apply, LinearMap.add_apply, coeff_smul, coeff_add, smul_eq_mul]
      simp only [this]
      exact cg.continuousOn.mul (continuousOn_const.add (continuousOn_const.mul c0))
    · refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (kin_ties hq)) (Submodule.smul_mem _ _ ?_))
      have := form_ties (a := 0) (free z hz) hq
      rwa [zero_add] at this
    · exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ (hmid z hz) (Submodule.smul_mem _ _ (hU (n + 1)))) (hold z hz))
    · refine (s.first (n + 1) z hz d).congr_deriv ?_
      have z0 : (z : ℂ) ≠ 0 := by exact_mod_cast hz.1.ne'
      have q := s.constraint (n + 1) z hz
      rw [cut z] at q
      have q1 : v (n + 1) z = (β⁻¹ * (z : ℂ) ^ 3) • ((β * (z : ℂ)⁻¹ ^ 3) • v (n + 1) z) := by rw [smul_smul, show β⁻¹ * (z : ℂ) ^ 3 * (β * (z : ℂ)⁻¹ ^ 3) = 1 by field_simp, one_smul]
      rw [q1, q]
      simp only [L, g, LinearMap.smul_apply, LinearMap.add_apply, coeff_smul, coeff_add, smul_eq_mul]
      field_simp
      ring

/-- **How much all ties add up to.** The number for a pair is that of `Between.tie_ends`. For waves with the numbers a and r a, its square times the weights a² and (r a)² of the two is
    1/a² times the function below. The sum over all r is finite, 41/120, so the total grows like the logarithm of the range of a. -/
theorem total : Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, (1 + 3 * r + r ^ 2) ^ 2 / (4 * (1 + r) ^ 6)) atTop (𝓝 (41 / 120)) := by
  set F : ℝ → ℝ := fun r => 41 / 120 - (1 / (1 + r) + 1 / (1 + r) ^ 2 - 1 / (3 * (1 + r) ^ 3) - 1 / (2 * (1 + r) ^ 4) + 1 / (5 * (1 + r) ^ 5)) / 4 with hF
  have d : ∀ r : ℝ, 0 ≤ r → HasDerivAt F ((1 + 3 * r + r ^ 2) ^ 2 / (4 * (1 + r) ^ 6)) r := fun r hr => by
    have h : (1 + r) ≠ 0 := by positivity
    have i : HasDerivAt (fun r : ℝ => 1 + r) 1 r := (hasDerivAt_id r).const_add 1
    have p (n : ℕ) (k : ℝ) (hk : k ≠ 0) : HasDerivAt (fun r : ℝ => 1 / (k * (1 + r) ^ n)) (-(k * (n * (1 + r) ^ (n - 1) * 1)) / (k * (1 + r) ^ n) ^ 2) r := by
      simpa only [one_div] using ((i.fun_pow n).const_mul k).fun_inv (mul_ne_zero hk (pow_ne_zero n h))
    have q := (((((p 1 1 one_ne_zero).fun_add (p 2 1 one_ne_zero)).fun_sub (p 3 3 three_ne_zero)).fun_sub (p 4 2 two_ne_zero)).fun_add (p 5 5 (by norm_num))).div_const 4 |>.const_sub (41 / 120)
    simp only [one_mul, pow_one] at q
    refine q.congr_deriv ?_
    push_cast; field_simp; ring
  have l : Tendsto F atTop (𝓝 (41 / 120)) := by
    have i : Tendsto (fun r : ℝ => 1 + r) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have p (n : ℕ) (hn : n ≠ 0) (k : ℝ) (hk : 0 < k) : Tendsto (fun r : ℝ => 1 / (k * (1 + r) ^ n)) atTop (𝓝 0) := by
      simpa only [one_div] using (((tendsto_pow_atTop hn).comp i).const_mul_atTop hk).inv_tendsto_atTop
    have q := (((((p 1 one_ne_zero 1 one_pos).add (p 2 two_ne_zero 1 one_pos)).sub (p 3 three_ne_zero 3 three_pos)).sub (p 4 four_ne_zero 2 two_pos)).add (p 5 (by norm_num) 5 (by norm_num))).div_const 4 |>.const_sub (41 / 120)
    simpa only [one_mul, pow_one, add_zero, sub_zero, zero_div] using q
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have pos : ∀ r ∈ uIcc 0 R, 0 ≤ r := fun r hr => by rw [uIcc_of_le hR] at hr; exact hr.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => d r (pos r hr))]
  · simp only [hF]; norm_num
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => ?_)
    have := pos r hr; positivity

#print axioms any_start
#print axioms product
#print axioms kin_ties
#print axioms form_ties
#print axioms gone
#print axioms kept
#print axioms at_most
#print axioms total
end Ties
