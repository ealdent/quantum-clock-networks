import Count
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Module

/- Constraints that need not commute, for two finite parts. The only
   condition is that the commutator of two of the constraints is again one
   of them, which is what makes it possible to satisfy all of them. -/
namespace Noncommuting
open Matrix NormedSpace Topology Filter Set Emerge Law
open scoped Kronecker Matrix.Norms.Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : E →ₗ[ℝ] Matrix (m × n) (m × n) ℂ} (H : ∀ k, (X k).IsHermitian)

/-- The unitary of a reading. -/
noncomputable def state (k : E) : unitaryGroup (m × n) ℂ := Emerge.law (H k) 1

/-- What the constraints can tell about two readings. -/
noncomputable def dif (k l : E) : ℝ := gapOf (state H) k l

theorem dif_eq (k l : E) : dif H k l = content (turn (X k) 1 * turn (X l) (-1)) := by
  show content (turn (X k) 1 * star (turn (X l) 1)) = _
  rw [star_eq_conjTranspose, turn_star (H l)]

/-! ## Two interactions or more -/

omit [Fintype m] [Fintype n] in
/-- To first order, near the identity: the minors that are zero for an
    operator that acts separately. -/
theorem minors_deriv [Fintype m] [Fintype n] (o : m) (v : n) :
    ∃ D : Matrix (m × n) (m × n) ℂ →L[ℝ] (m × m × n × n → ℂ),
      HasStrictFDerivAt (fun (U : Matrix (m × n) (m × n) ℂ) (q : m × m × n × n) =>
        U (q.1, q.2.2.1) (q.2.1, q.2.2.2) * U (o, v) (o, v) -
          U (q.1, v) (q.2.1, v) * U (o, q.2.2.1) (o, q.2.2.2)) D 1 ∧
      ∀ Y, D ((-Complex.I) • Y) = 0 → NoInteraction Y := by
  let D : Matrix (m × n) (m × n) ℂ →L[ℝ] (m × m × n × n → ℂ) := ContinuousLinearMap.pi fun q =>
    ((1 : Matrix (m × n) (m × n) ℂ) (q.1, q.2.2.1) (q.2.1, q.2.2.2) • entry (o, v) (o, v) +
        (1 : Matrix (m × n) (m × n) ℂ) (o, v) (o, v) • entry (q.1, q.2.2.1) (q.2.1, q.2.2.2)) -
      ((1 : Matrix (m × n) (m × n) ℂ) (q.1, v) (q.2.1, v) • entry (o, q.2.2.1) (o, q.2.2.2) +
        (1 : Matrix (m × n) (m × n) ℂ) (o, q.2.2.1) (o, q.2.2.2) • entry (q.1, v) (q.2.1, v))
  have ent : ∀ x y, HasStrictFDerivAt (fun U : Matrix (m × n) (m × n) ℂ => U x y) (entry x y) 1 :=
    fun x y => (entry x y).hasStrictFDerivAt
  refine ⟨D, hasStrictFDerivAt_pi.mpr fun q =>
    ((ent _ _).mul (ent _ _)).sub ((ent _ _).mul (ent _ _)), fun Y hY => ?_⟩
  have kr : ∀ (i i' : m) (j j' : n), (1 : Matrix (m × n) (m × n) ℂ) (i, j) (i', j') =
      (1 : Matrix m m ℂ) i i' * (1 : Matrix n n ℂ) j j' := by
    intro i i' j j'
    rw [← one_kronecker_one]; rfl
  refine ⟨_, _, slices Y o v fun i i' j j' => ?_⟩
  have := congrFun hY (i, i', j, j')
  have e : ∀ x y, entry x y ((-Complex.I) • Y) = (-Complex.I) * Y x y := fun x y => rfl
  simp only [D, ContinuousLinearMap.coe_pi', ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, e, kr, Matrix.one_apply_eq, smul_eq_mul, Pi.zero_apply] at this
  linear_combination Complex.I * this + (Y (i, j) (i', j') - (Y (i, v) (i', v) *
    (1 : Matrix n n ℂ) j j' + (1 : Matrix m m ℂ) i i' * Y (o, j) (o, j') -
    (1 : Matrix m m ℂ) i i' * (1 : Matrix n n ℂ) j j' * Y (o, v) (o, v))) * Complex.I_sq

omit [Fintype m] [Fintype n] in
/-- **Nearby readings on a sheet all differ, commuting or not.** -/
theorem all_differ [Fintype m] [Fintype n] (Y : (ℝ × ℝ) →ₗ[ℝ] Matrix (m × n) (m × n) ℂ)
    (inter : ∀ t, NoInteraction (Y t) → t = 0) :
    ∃ ε > 0, ∀ s t : ℝ × ℝ, ‖s‖ < ε → ‖t‖ < ε → s ≠ t → 0 < content (turn (Y s) 1 * turn (Y t) (-1)) := by
  rcases isEmpty_or_nonempty m with em | ⟨⟨o⟩⟩
  · have := inter (1, 0) ⟨0, 0, by ext ⟨i, _⟩; exact em.elim i⟩
    simp at this
  rcases isEmpty_or_nonempty n with en | ⟨⟨v⟩⟩
  · have := inter (1, 0) ⟨0, 0, by ext ⟨_, j⟩; exact en.elim j⟩
    simp at this
  obtain ⟨D, dD, ker⟩ := minors_deriv (m := m) (n := n) o v
  let L : (ℝ × ℝ) →L[ℝ] Matrix (m × n) (m × n) ℂ := LinearMap.toContinuousLinearMap ((-Complex.I) • Y)
  have hL : ∀ t, turn (Y t) 1 = exp ℝ (L t) := fun t => by unfold turn; rw [one_smul]; rfl
  have hL' : ∀ t, turn (Y t) (-1) = exp ℝ (L (-t)) := fun t => by
    unfold turn; rw [neg_one_smul, map_neg]; rfl
  let G : Matrix (m × n) (m × n) ℂ → (m × m × n × n → ℂ) := fun U q =>
    U (q.1, q.2.2.1) (q.2.1, q.2.2.2) * U (o, v) (o, v) - U (q.1, v) (q.2.1, v) * U (o, q.2.2.1) (o, q.2.2.2)
  -- the change between the readings s and t, at s = t = 0
  have dU : HasStrictFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => exp ℝ (L p.1) * exp ℝ (L (-p.2)))
      (L.comp (ContinuousLinearMap.fst ℝ _ _) - L.comp (ContinuousLinearMap.snd ℝ _ _)) 0 := by
    have e : ∀ M : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ),
        HasStrictFDerivAt (fun p => exp ℝ (L (M p))) (L.comp M) 0 := fun M => by
      have h1 : HasStrictFDerivAt (exp ℝ) (1 : Matrix (m × n) (m × n) ℂ →L[ℝ] _) ((L.comp M) 0) := by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero
      exact h1.comp (0 : (ℝ × ℝ) × (ℝ × ℝ)) (L.comp M).hasStrictFDerivAt
    have h := (e (ContinuousLinearMap.fst ℝ _ _)).mul' (e (-ContinuousLinearMap.snd ℝ _ _))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    simp [sub_eq_add_neg, add_comm]
  have one : exp ℝ (L (0 : (ℝ × ℝ) × (ℝ × ℝ)).1) * exp ℝ (L (-(0 : (ℝ × ℝ) × (ℝ × ℝ)).2)) = 1 := by simp
  have dG : HasStrictFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => G (exp ℝ (L p.1) * exp ℝ (L (-p.2))))
      (D.comp (L.comp (ContinuousLinearMap.fst ℝ _ _) - L.comp (ContinuousLinearMap.snd ℝ _ _))) 0 :=
    HasStrictFDerivAt.comp (0 : (ℝ × ℝ) × (ℝ × ℝ)) (g := G) (by rw [one]; exact dD) dU
  have k0 : LinearMap.ker (D.comp L).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun t ht => inter t (ker _ ht)
  obtain ⟨c, cp, hc⟩ := (D.comp L).toLinearMap.exists_antilipschitzWith k0
  have lower : ∀ z : ℝ × ℝ, ‖z‖ ≤ c * ‖D (L z)‖ := fun z => by simpa [dist_eq_norm] using hc.le_mul_dist z 0
  have cp' : (0 : ℝ) < c := cp
  have small := dG.isLittleO.def (c := 1 / (2 * c)) (by positivity)
  have to0 : Tendsto (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p, (p.2, p.2))) (𝓝 0) (𝓝 (0, 0)) := by
    have : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p, (p.2, p.2)) := by fun_prop
    exact this.tendsto' _ _ rfl
  obtain ⟨ε, he, near⟩ := Metric.eventually_nhds_iff.mp (to0.eventually small)
  refine ⟨ε, he, fun s t hs ht st => ?_⟩
  have h := near (y := (s, t)) (by rw [dist_zero_right, Prod.norm_def]; exact max_lt hs ht)
  have same : G (exp ℝ (L t) * exp ℝ (L (-t))) = 0 := by
    have : exp ℝ (L t) * exp ℝ (L (-t)) = 1 := by
      rw [← hL, ← hL', ← turn_add, add_neg_cancel, turn_zero]
    rw [this]
    funext q
    have kr : ∀ (i i' : m) (j j' : n), (1 : Matrix (m × n) (m × n) ℂ) (i, j) (i', j') =
        (1 : Matrix m m ℂ) i i' * (1 : Matrix n n ℂ) j j' := by
      intro i i' j j'
      rw [← one_kronecker_one]; rfl
    simp only [G, kr, Matrix.one_apply_eq, Pi.zero_apply]; ring
  simp only [same, sub_zero] at h
  have ne : G (exp ℝ (L s) * exp ℝ (L (-t))) ≠ 0 := by
    intro z
    rw [z, zero_sub, norm_neg] at h
    have e1 : (D.comp (L.comp (ContinuousLinearMap.fst ℝ _ _) - L.comp (ContinuousLinearMap.snd ℝ _ _)))
        (((s, t) : (ℝ × ℝ) × (ℝ × ℝ)) - (t, t)) = D (L (s - t)) := by simp
    have e2 : ‖((s, t) : (ℝ × ℝ) × (ℝ × ℝ)) - (t, t)‖ = ‖s - t‖ := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    rw [e1, e2] at h
    have p : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr st)
    have := (lower (s - t)).trans (mul_le_mul_of_nonneg_left h cp'.le)
    have r : (c : ℝ) * (1 / (2 * c) * ‖s - t‖) = ‖s - t‖ / 2 := by field_simp
    rw [r] at this
    linarith
  rw [hL, hL']
  refine lt_of_le_of_ne (joint_nonneg _) fun z => ne ?_
  funext q
  exact (joint_eq_zero _).mp z.symm (q.1, q.2.1) (o, o) (q.2.2.1, q.2.2.2) (v, v)

/-- Two nearby readings differ as far as the constraints can tell. -/
def differ (ρ : ℝ) (x y : Count.Near E ρ) : Prop := 0 < dif H x.1 y.1

/-- **Two independent interactions: no order, by any rule**, whether the
    constraints commute or not. -/
theorem two (more : 2 ≤ Count.interactions X) {ρ : ℝ} (hρ : 0 < ρ)
    (M : Count.Near E ρ → Count.Near E ρ → Count.Near E ρ → Prop) : ¬ Line.Steady (differ H ρ) M := by
  obtain ⟨p, q, ind⟩ := Count.pair more
  obtain ⟨P, hP⟩ : ∃ P : (ℝ × ℝ) →ₗ[ℝ] E, ∀ t : ℝ × ℝ, P t = t.1 • p + t.2 • q :=
    ⟨(LinearMap.fst ℝ ℝ ℝ).smulRight p + (LinearMap.snd ℝ ℝ ℝ).smulRight q, fun t => rfl⟩
  obtain ⟨ε, he, sees⟩ := all_differ (X ∘ₗ P) (fun t h => by
    have h : P t ∈ Count.idle X := h
    rw [hP] at h
    have := ind t.1 t.2 h
    exact Prod.ext this.1 this.2)
  have Pc : Continuous P := P.continuous_of_finiteDimensional
  obtain ⟨η, hη, inside⟩ := Metric.continuousAt_iff.mp (Pc.continuousAt (x := 0)) ρ hρ
  obtain ⟨c, cp, ce, cη⟩ : ∃ c > 0, 4 * c ≤ ε ∧ 4 * c ≤ η :=
    ⟨min ε η / 4, by positivity, by linarith [min_le_left ε η], by linarith [min_le_right ε η]⟩
  have bound : ∀ s, |c * Real.arctan s| < 2 * c := fun s => by
    have : |Real.arctan s| < 2 := abs_lt.mpr
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan s, Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two s, Real.pi_le_four]⟩
    rw [abs_mul, abs_of_pos cp]; nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ × ℝ → ℝ × ℝ, ∀ t, a t = (c * Real.arctan t.1, c * Real.arctan t.2) :=
    ⟨_, fun t => rfl⟩
  have ac : Continuous a := by
    rw [funext ha]
    exact (continuous_const.mul (Real.continuous_arctan.comp continuous_fst)).prodMk
      (continuous_const.mul (Real.continuous_arctan.comp continuous_snd))
  have az : ∀ t, ‖a t‖ < 2 * c := fun t => by
    rw [ha, Prod.norm_def]; exact max_lt (bound _) (bound _)
  have small : ∀ t, ‖P (a t)‖ < ρ := fun t => by
    have := inside (by rw [dist_zero_right]; linarith [az t] : dist (a t) 0 < η)
    rwa [map_zero, dist_zero_right] at this
  refine Line.no_sheet (fun t => ⟨P (a t), small t⟩) ((Pc.comp ac).subtype_mk small) fun i j => ⟨?_, fun ij => ?_⟩
  · rintro h rfl
    unfold differ dif at h
    rw [gapOf_self] at h
    exact lt_irrefl _ h
  · show 0 < dif H _ _
    rw [dif_eq]
    refine sees (a i) (a j) (by linarith [az i]) (by linarith [az j]) fun z => ij ?_
    rw [ha, ha, Prod.mk.injEq] at z
    exact Prod.ext (Real.arctan_injective (mul_left_cancel₀ cp.ne' z.1))
      (Real.arctan_injective (mul_left_cancel₀ cp.ne' z.2))

/-! ## One interaction -/

omit [DecidableEq m] [DecidableEq n] in
theorem size {M : Matrix (m × n) (m × n) ℂ} (h : M.IsHermitian) : (trace (M * M)).re = 0 → M = 0 := by
  intro z
  have : (trace (M * M)).re = ∑ i, ∑ j, Complex.normSq (M i j) := by
    simp only [trace, diag_apply, mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← h.apply j i, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [this] at z
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).mp z i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h1 j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp h2

/-- The commutator of two operators without interaction has none. -/
theorem quiet_comm {M N : Matrix (m × n) (m × n) ℂ} (hM : NoInteraction M) (hN : NoInteraction N) :
    NoInteraction (Complex.I • (M * N - N * M)) := by
  obtain ⟨a, b, rfl⟩ := hM
  obtain ⟨c, d, rfl⟩ := hN
  refine ⟨Complex.I • (a * c - c * a), Complex.I • (b * d - d * b), ?_⟩
  have e1 : ∀ x y : Matrix m m ℂ, (x ⊗ₖ (1 : Matrix n n ℂ)) * (y ⊗ₖ 1) = (x * y) ⊗ₖ 1 := fun x y => by
    rw [← mul_kronecker_mul, one_mul]
  have e2 : ∀ x y : Matrix n n ℂ, ((1 : Matrix m m ℂ) ⊗ₖ x) * (1 ⊗ₖ y) = 1 ⊗ₖ (x * y) := fun x y => by
    rw [← mul_kronecker_mul, one_mul]
  have e3 : ∀ (x : Matrix m m ℂ) (y : Matrix n n ℂ), (x ⊗ₖ (1 : Matrix n n ℂ)) * (1 ⊗ₖ y) = x ⊗ₖ y :=
    fun x y => by rw [← mul_kronecker_mul, one_mul, mul_one]
  have e4 : ∀ (x : Matrix m m ℂ) (y : Matrix n n ℂ), ((1 : Matrix m m ℂ) ⊗ₖ y) * (x ⊗ₖ 1) = x ⊗ₖ y :=
    fun x y => by rw [← mul_kronecker_mul, one_mul, mul_one]
  have s1 : (a * c - c * a) ⊗ₖ (1 : Matrix n n ℂ) = (a * c) ⊗ₖ 1 - (c * a) ⊗ₖ 1 := by
    ext ⟨i, j⟩ ⟨i', j'⟩; simp [sub_mul]
  have s2 : (1 : Matrix m m ℂ) ⊗ₖ (b * d - d * b) = 1 ⊗ₖ (b * d) - 1 ⊗ₖ (d * b) := by
    ext ⟨i, j⟩ ⟨i', j'⟩; simp [mul_sub]
  rw [smul_kronecker, kronecker_smul, ← smul_add, s1, s2]
  congr 1
  simp only [add_mul, mul_add, e1, e2, e3, e4]
  abel

/-- The commutator of two constraints is a constraint. -/
def Closed (X : E →ₗ[ℝ] Matrix (m × n) (m × n) ℂ) : Prop :=
  ∀ k l, ∃ r, X r = Complex.I • (X k * X l - X l * X k)

include H in
/-- **With one interaction, the constraint that interacts can be chosen to
    commute with all the others.** -/
theorem central [FiniteDimensional ℝ E] (cl : Closed X) (one : Count.interactions X = 1) :
    ∃ y, y ∉ Count.idle X ∧ ∀ h ∈ Count.idle X, X h * X y = X y * X h := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ Count.idle X := by
    by_contra all
    push_neg at all
    have : Count.idle X = ⊤ := (Submodule.eq_top_iff').mpr all
    unfold Count.interactions at one
    rw [this, Module.finrank_zero_of_subsingleton] at one
    exact zero_ne_one one
  -- take away the part along the constraints without interaction
  let W := (Count.idle X).map X
  let form : Matrix (m × n) (m × n) ℂ →ₗ[ℝ] (Matrix (m × n) (m × n) ℂ →ₗ[ℝ] ℝ) :=
    LinearMap.mk₂ ℝ (fun M N => (trace (M * N)).re)
      (fun a b c => by simp [add_mul]) (fun c a b => by simp)
      (fun a b c => by simp [mul_add]) (fun c a b => by simp)
  have fform : ∀ M N, form M N = (trace (M * N)).re := fun _ _ => rfl
  let β : W →ₗ[ℝ] Module.Dual ℝ W := (LinearMap.lcomp ℝ ℝ W.subtype) ∘ₗ form ∘ₗ W.subtype
  have inj : Function.Injective β := by
    refine (injective_iff_map_eq_zero β).mpr fun w hw => ?_
    obtain ⟨h, _, e⟩ := w.2
    have : (trace (w.1 * w.1)).re = 0 := LinearMap.congr_fun hw w
    exact Subtype.ext (size (e ▸ H h) this)
  have sur : Function.Surjective β :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp inj
  obtain ⟨⟨_, h0, hh0, rfl⟩, hw⟩ := sur (form (X p) ∘ₗ W.subtype)
  have orth : ∀ h ∈ Count.idle X, (trace (X (p - h0) * X h)).re = 0 := fun h hh => by
    have : form (X h0) (X h) = form (X p) (X h) := LinearMap.congr_fun hw ⟨X h, h, hh, rfl⟩
    rw [← fform, map_sub, map_sub, LinearMap.sub_apply, this, sub_self]
  have ny : p - h0 ∉ Count.idle X := fun h => hp (by
    have := (Count.idle X).add_mem h hh0
    rwa [sub_add_cancel] at this)
  refine ⟨p - h0, ny, fun h hh => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = p - h0 := ⟨_, rfl⟩
  rw [← hy] at orth ny ⊢
  obtain ⟨r, hr⟩ := cl h y
  -- r is a multiple of y and something without interaction
  obtain ⟨c, hc⟩ : ∃ c : ℝ, r - c • y ∈ Count.idle X := by
    have y0 : (Count.idle X).mkQ y ≠ 0 := by
      rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]; exact ny
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ y0).mp one ((Count.idle X).mkQ r)
    refine ⟨c, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, hc, sub_self]
  have cyc : ∀ A B C : Matrix (m × n) (m × n) ℂ,
      trace (Complex.I • (A * B - B * A) * C) = trace (B * (Complex.I • (C * A - A * C))) := fun A B C => by
    rw [smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, sub_mul, mul_sub, trace_sub, trace_sub]
    congr 2
    · rw [mul_assoc, trace_mul_comm, mul_assoc]
    · rw [mul_assoc]
  have o1 : ∀ h' ∈ Count.idle X, (trace (X r * X h')).re = 0 := fun h' hh' => by
    obtain ⟨t, ht⟩ := cl h' h
    have it : t ∈ Count.idle X := by
      show NoInteraction (X t)
      rw [ht]; exact quiet_comm hh' hh
    rw [hr, cyc, ← ht]
    exact orth t it
  have z1 : X (r - c • y) = 0 := size (H _) (by
    have h1 := o1 _ hc
    have h2 := orth _ hc
    have : X (r - c • y) * X (r - c • y) = X r * X (r - c • y) - c • (X y * X (r - c • y)) := by
      rw [← smul_mul_assoc, ← sub_mul, ← map_smul, ← map_sub]
    rw [this, trace_sub, trace_smul, Complex.sub_re, h1, Complex.smul_re, h2, smul_zero, sub_zero])
  have rc : X r = c • X y := by rw [map_sub, map_smul, sub_eq_zero] at z1; exact z1
  have o2 : (trace (X r * X y)).re = 0 := by
    rw [hr, cyc, sub_eq_add_neg, mul_smul_comm, mul_add, trace_smul, trace_add, mul_neg, trace_neg,
      ← mul_assoc, ← mul_assoc, trace_mul_comm (X y * X h) (X y), ← mul_assoc, add_neg_cancel, smul_zero]
    rfl
  have c0 : c = 0 := by
    by_contra ne
    rw [rc, smul_mul_assoc, trace_smul, Complex.smul_re, smul_eq_mul] at o2
    have := size (H y) ((mul_eq_zero.mp o2).resolve_left ne)
    exact ny (show NoInteraction (X y) from this ▸ ⟨0, 0, by simp⟩)
  rw [rc, c0, zero_smul] at hr
  exact sub_eq_zero.mp ((smul_eq_zero.mp hr.symm).resolve_left Complex.I_ne_zero)

include H in
/-- **With one interaction, commutators do not interact.** -/
theorem commutators_idle [FiniteDimensional ℝ E] (cl : Closed X) (one : Count.interactions X = 1) (k l : E) :
    NoInteraction (Complex.I • (X k * X l - X l * X k)) := by
  obtain ⟨y, ny, com⟩ := central H cl one
  have parts : ∀ r, ∃ c : ℝ, ∃ h ∈ Count.idle X, r = c • y + h := fun r => by
    have y0 : (Count.idle X).mkQ y ≠ 0 := by
      rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]; exact ny
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ y0).mp one ((Count.idle X).mkQ r)
    refine ⟨c, r - c • y, ?_, by abel⟩
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul, hc, sub_self]
  obtain ⟨a, h, hh, rfl⟩ := parts k
  obtain ⟨b, h', hh', rfl⟩ := parts l
  have : X (a • y + h) * X (b • y + h') - X (b • y + h') * X (a • y + h) = X h * X h' - X h' * X h := by
    simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, com h hh, com h' hh']
    module
  rw [this]
  exact quiet_comm hh hh'

include H in
/-- **If every constraint is a sum of commutators, there is never exactly
    one interaction.** -/
theorem never_one [FiniteDimensional ℝ E] (cl : Closed X)
    (all : ∀ k, X k ∈ Submodule.span ℝ {M | ∃ a b, M = Complex.I • (X a * X b - X b * X a)}) :
    Count.interactions X ≠ 1 := by
  intro one
  obtain ⟨y, ny, _⟩ := central H cl one
  apply ny
  show NoInteraction (X y)
  have := all y
  generalize X y = M at this ⊢
  induction this using Submodule.span_induction with
  | mem M hM => obtain ⟨a, b, rfl⟩ := hM; exact commutators_idle H cl one a b
  | zero => exact ⟨0, 0, by simp⟩
  | add M N _ _ hM hN =>
    obtain ⟨a, b, rfl⟩ := hM
    obtain ⟨c, d, rfl⟩ := hN
    exact ⟨a + c, b + d, by rw [add_kronecker, kronecker_add]; abel⟩
  | smul c M _ hM =>
    obtain ⟨a, b, rfl⟩ := hM
    exact ⟨c • a, c • b, by rw [smul_kronecker, kronecker_smul, smul_add]⟩

/-- Readings differ by one number, whatever the other constraints are. -/
theorem coordinate [FiniteDimensional ℝ E] (cl : Closed X) (one : Count.interactions X = 1) :
    ∃ (u : E →ₗ[ℝ] ℝ) (y : E), u y = 1 ∧ ¬ NoInteraction (X y) ∧
      ∀ k l, dif H k l = gapOf (fun t : ℝ => Emerge.law (H y) t) (u k) (u l) := by
  obtain ⟨y, ny, com⟩ := central H cl one
  have y0 : (Count.idle X).mkQ y ≠ 0 := by
    rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]; exact ny
  -- the number of a reading is its multiple of y
  let e : ℝ →ₗ[ℝ] (E ⧸ Count.idle X) := LinearMap.toSpanSingleton ℝ _ ((Count.idle X).mkQ y)
  have be : Function.Bijective e := by
    refine ⟨fun a b h => smul_left_injective ℝ y0 h, fun w => ?_⟩
    exact (finrank_eq_one_iff_of_nonzero' _ y0).mp one w
  let e' := LinearEquiv.ofBijective e be
  let u : E →ₗ[ℝ] ℝ := e'.symm.toLinearMap ∘ₗ (Count.idle X).mkQ
  have hu : ∀ k, k - u k • y ∈ Count.idle X := fun k => by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_smul]
    have : e' (u k) = (Count.idle X).mkQ k := e'.apply_symm_apply _
    rw [← this]
    exact sub_self _
  refine ⟨u, y, ?_, ny, fun k l => ?_⟩
  · show e'.symm ((Count.idle X).mkQ y) = 1
    rw [LinearEquiv.symm_apply_eq]
    exact (one_smul ℝ _).symm
  · have split : ∀ k, state H k = Emerge.law (H (k - u k • y)) 1 * Emerge.law (H y) (u k) := fun k => by
      apply Subtype.ext
      show turn (X k) 1 = turn (X (k - u k • y)) 1 * turn (X y) (u k)
      rw [← Count.turn_smul (X y) (u k), ← Count.turn_sum, map_sub, map_smul, sub_add_cancel]
      show _ * _ = _ * _
      rw [mul_smul_comm, smul_mul_assoc, com _ (hu k)]
    unfold dif gapOf
    rw [split k, split l]
    have := gap_local _ (law_local (H (k - u k • y)) (hu k) 1) _
      ((locals m n).inv_mem (law_local (H (l - u l • y)) (hu l) 1))
      (Emerge.law (H y) (u k) * (Emerge.law (H y) (u l))⁻¹)
    rw [← this]
    congr 1; group

/-- A steady rule can be read along any continuous family of readings. -/
theorem pull {J K : Type*} [TopologicalSpace J] [TopologicalSpace K] {D : K → K → Prop}
    {M : K → K → K → Prop} (s : Line.Steady D M) (e : J → K) (cont : Continuous e) :
    Line.Steady (fun i j => D (e i) (e j)) (fun i j k => M (e i) (e j) (e k)) where
  symm := s.symm
  apart := s.apart
  some := s.some
  only := s.only
  yes := s.yes.preimage (f := fun p : J × J × J => (e p.1, e p.2.1, e p.2.2)) (by fun_prop)
  no := s.no.preimage (f := fun p : J × J × J => (e p.1, e p.2.1, e p.2.2)) (by fun_prop)

/-- With one interaction the readings are in a line near any reading, and
    the constraints show the order. -/
theorem steady [FiniteDimensional ℝ E] (cl : Closed X) (one : Count.interactions X = 1) : ∃ ρ > 0,
    Line.Steady (differ H ρ) (Line.nearer fun x y : Count.Near E ρ => dif H x.1 y.1) := by
  obtain ⟨u, y, _, inter, g⟩ := coordinate H cl one
  -- the single constraint X y
  let Y : ℝ →ₗ[ℝ] Matrix (m × n) (m × n) ℂ := LinearMap.toSpanSingleton ℝ _ (X y)
  have F : Count.Family Y :=
    ⟨fun t => by
      show (t • X y).IsHermitian
      rw [← map_smul]; exact H _,
     fun s t => ((Commute.refl (X y)).smul_left s).smul_right t⟩
  have w : ∀ t, Count.world F t = Emerge.law (H y) t := fun t => Subtype.ext (Count.turn_smul (X y) t)
  have idle0 : Count.idle Y = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun t ht => ?_
    by_contra t0
    apply inter
    obtain ⟨a, b, h⟩ := (Count.idle Y).smul_mem t⁻¹ ht
    refine ⟨a, b, h ▸ ?_⟩
    show X y = Y (t⁻¹ • t)
    rw [smul_eq_mul, inv_mul_cancel₀ t0]; exact (one_smul ℝ _).symm
  have oneY : Count.interactions Y = 1 := by
    unfold Count.interactions
    rw [idle0]
    have := Submodule.finrank_quotient_add_finrank (⊥ : Submodule ℝ ℝ)
    rwa [finrank_bot, Module.finrank_self, add_zero] at this
  obtain ⟨ρ', hρ', st⟩ := Count.steady F oneY
  have uc : Continuous u := u.continuous_of_finiteDimensional
  obtain ⟨ρ, hρ, b⟩ := Metric.continuousAt_iff.mp (uc.continuousAt (x := 0)) ρ' hρ'
  refine ⟨ρ, hρ, ?_⟩
  have size : ∀ x : Count.Near E ρ, ‖u x.1‖ < ρ' := fun x => by
    have := b (by rw [dist_zero_right]; exact x.2 : dist x.1 0 < ρ)
    rwa [map_zero, dist_zero_right] at this
  have := pull st (fun x : Count.Near E ρ => (⟨u x.1, size x⟩ : Count.Near ℝ ρ'))
    ((uc.comp continuous_subtype_val).subtype_mk size)
  have e : ∀ x y : Count.Near E ρ, gapOf (Count.world F) (u x.1) (u y.1) = dif H x.1 y.1 := fun x y => by
    rw [g, show Count.world F = fun t => Emerge.law (H _) t from funext w]
  unfold Count.differ Line.nearer at this
  simp only [e] at this
  exact this

/-- **The count decides, commuting or not.** Take any set of constraints on
    two finite parts that contains its commutators. Near a reading, some
    rule finds a middle one of every three readings that differ, is stable
    under small changes, and has readings that differ to work on, exactly
    when the constraints contain one independent interaction. -/
theorem line_iff [FiniteDimensional ℝ E] (cl : Closed X) : Count.interactions X = 1 ↔
    ∃ ρ > 0, (∃ M, Line.Steady (differ H ρ) M) ∧ ∃ x y, differ H ρ x y := by
  constructor
  · intro h
    obtain ⟨ρ, hρ, s⟩ := steady H cl h
    obtain ⟨u, y, uy, inter, g⟩ := coordinate H cl h
    refine ⟨ρ, hρ, ⟨_, s⟩, ?_⟩
    obtain ⟨T, pos, grow⟩ := gap_grows inter
    obtain ⟨t, t0, tT, small⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ ‖t • y‖ < ρ := by
      refine ⟨min T (ρ / (2 * (‖y‖ + 1))), by positivity, min_le_left _ _, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc min T (ρ / (2 * (‖y‖ + 1))) * ‖y‖ ≤ ρ / (2 * (‖y‖ + 1)) * (‖y‖ + 1) := by
            have := norm_nonneg y
            exact mul_le_mul (min_le_right _ _) (by linarith) this (by positivity)
        _ = ρ / 2 := by field_simp
        _ < ρ := by linarith
    refine ⟨⟨t • y, small⟩, ⟨0, by simpa using hρ⟩, ?_⟩
    show 0 < dif H (t • y) 0
    rw [g, map_smul, uy, map_zero, smul_eq_mul, mul_one]
    unfold gapOf
    rw [gap_law, sub_zero, abs_of_pos t0]
    exact lt_of_le_of_lt (joint_nonneg _) (grow ⟨le_refl _, pos.le⟩ ⟨t0.le, tT⟩ t0)
  · rintro ⟨ρ, hρ, ⟨M, s⟩, x, y, d⟩
    by_contra h
    rcases Nat.lt_or_ge (Count.interactions X) 1 with lt | ge
    · have zero : Module.finrank ℝ (E ⧸ Count.idle X) = 0 := by
        have : Count.interactions X = 0 := by omega
        exact this
      have sub := Module.finrank_zero_iff.mp zero
      have mem : ∀ k, k ∈ Count.idle X := fun k => by
        rw [← Submodule.Quotient.mk_eq_zero]; exact Subsingleton.elim _ _
      have l : state H x.1 * (state H y.1)⁻¹ ∈ locals m n :=
        (locals m n).mul_mem (law_local (H _) (mem _) 1) ((locals m n).inv_mem (law_local (H _) (mem _) 1))
      have := gap_local _ l 1 (one_mem _) 1
      rw [mul_one, mul_one, gap_one] at this
      exact absurd d (by unfold differ dif gapOf; rw [this]; exact lt_irrefl _)
    · exact two H (by omega) hρ M s

#print axioms minors_deriv
#print axioms all_differ
#print axioms two
#print axioms size
#print axioms quiet_comm
#print axioms central
#print axioms commutators_idle
#print axioms never_one
#print axioms coordinate
#print axioms pull
#print axioms steady
#print axioms line_iff
end Noncommuting
