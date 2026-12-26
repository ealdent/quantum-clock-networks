import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Law

/- Several timeless constraints at once. Each constraint a = 1, ..., r has a
   clock of its own and a Hermitian operator X_a on the two parts, and the
   operators commute. A reading is a list of r numbers k, and its state is
   exp(-i (k_1 X_1 + ... + k_r X_r)) applied to a fixed vector. This file
   counts the independent interactions among the constraints and shows that
   the readings are in a line exactly when there is one. -/
namespace Count
open Matrix NormedSpace Topology Filter Set Emerge Law
open scoped Kronecker Matrix.Norms.Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operators of a set of constraints: a linear family of commuting
    Hermitian operators, one for each combination k. -/
structure Family (X : E →ₗ[ℝ] Matrix (m × n) (m × n) ℂ) : Prop where
  herm : ∀ k, (X k).IsHermitian
  comm : ∀ k l, Commute (X k) (X l)

/-- The combinations of constraints in which the parts do not interact. -/
def idle (X : E →ₗ[ℝ] Matrix (m × n) (m × n) ℂ) : Submodule ℝ E where
  carrier := {k | NoInteraction (X k)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro k l ⟨a, b, h⟩ ⟨c, d, h'⟩
    refine ⟨a + c, b + d, ?_⟩
    rw [map_add, h, h', add_kronecker, kronecker_add]; abel
  smul_mem' := by
    rintro c k ⟨a, b, h⟩
    refine ⟨c • a, c • b, ?_⟩
    rw [map_smul, h, smul_kronecker, kronecker_smul, smul_add]

/-- The number of independent interactions: how many combinations are
    needed to give all of them, when those without interaction are free. -/
noncomputable def interactions (X : E →ₗ[ℝ] Matrix (m × n) (m × n) ℂ) : ℕ :=
  Module.finrank ℝ (E ⧸ idle X)

variable {X : E →ₗ[ℝ] Matrix (m × n) (m × n) ℂ} (F : Family X)
include F

/-- The unitary of a reading. -/
noncomputable def world (k : E) : unitaryGroup (m × n) ℂ := Emerge.law (F.herm k) 1

omit F in
theorem turn_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Matrix ι ι ℂ) (s : ℝ) :
    turn (s • Y) 1 = turn Y s := by
  unfold turn
  rw [one_smul, smul_comm]

omit F in
theorem turn_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {Y Z : Matrix ι ι ℂ} (c : Commute Y Z) :
    turn (Y + Z) 1 = turn Y 1 * turn Z 1 := by
  unfold turn
  rw [smul_add, smul_add]
  exact exp_add_of_commute (((c.smul_left _).smul_right _).smul_left _ |>.smul_right _)

/-- The constraint relates two readings by their difference. -/
theorem block (k l : E) : world F k * (world F l)⁻¹ = world F (k - l) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  show turn (X k) 1 = turn (X (k - l)) 1 * turn (X l) 1
  rw [← turn_sum (F.comm _ _), ← map_add, sub_add_cancel]

theorem gap_block (k l : E) : gapOf (world F) k l = content (turn (X (k - l)) 1) := by
  unfold gapOf
  rw [block]; rfl

/-- **No interaction in any combination: all readings are the same.** -/
theorem none (h : ∀ k, NoInteraction (X k)) (k l : E) :
    world F k * (world F l)⁻¹ ∈ locals m n := by
  rw [block]; exact law_local _ (h _) _

theorem gap_idle {k l : E} (h : k - l ∈ idle X) : gapOf (world F) k l = 0 := by
  unfold gapOf
  rw [block]
  have := gap_local _ (law_local (F.herm (k - l)) h 1) 1 (one_mem _) 1
  rwa [mul_one, mul_one, gap_one] at this

/-! ## One interaction -/

/-- If there is one independent interaction, one number says all that can
    be told about a reading. -/
theorem coordinate (one : interactions X = 1) : ∃ (u : E →ₗ[ℝ] ℝ) (p : E), u p = 1 ∧
    ¬ NoInteraction (X p) ∧ ∀ k l, gapOf (world F) k l = content (turn (X p) |u k - u l|) := by
  have fin : Module.Finite ℝ (E ⧸ idle X) := Module.finite_of_finrank_pos (by
    show 0 < interactions X; omega)
  let e : (E ⧸ idle X) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_self]; exact one)
  let u : E →ₗ[ℝ] ℝ := e.toLinearMap ∘ₗ (idle X).mkQ
  have ker : ∀ k, u k = 0 ↔ k ∈ idle X := fun k => by
    show e ((idle X).mkQ k) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨p, hp⟩ : ∃ p, u p = 1 := by
    obtain ⟨p, hp⟩ := (idle X).mkQ_surjective (e.symm 1)
    exact ⟨p, by show e ((idle X).mkQ p) = 1; rw [hp, LinearEquiv.apply_symm_apply]⟩
  refine ⟨u, p, hp, fun h => ?_, fun k l => ?_⟩
  · have := (ker p).mpr h
    rw [hp] at this; exact one_ne_zero this
  · rw [gap_block]
    set s := u k - u l with hs
    have rest : (k - l) - s • p ∈ idle X := (ker _).mp (by
      rw [map_sub, map_sub, map_smul, hp, smul_eq_mul, mul_one, sub_self])
    have split : turn (X (k - l)) 1 = turn (X ((k - l) - s • p)) 1 * turn (X p) s := by
      rw [← turn_smul (X p) s, ← map_smul, ← turn_sum (F.comm _ _), ← map_add, sub_add_cancel]
    have := content_local (law_local (F.herm _) rest 1) (one_mem _) (turn (X p) s)
    rw [OneMemClass.coe_one, mul_one] at this
    rw [split]
    refine this.trans ?_
    rcases abs_choice s with e | e
    · rw [e]
    · rw [e, ← turn_star (F.herm p), content_star]

/-- **One interaction: the readings are in a line.** However many
    constraints there are, one number u puts the readings in order over a
    short range, and the constraints themselves show the order. -/
theorem one (one : interactions X = 1) : ∃ (u : E →ₗ[ℝ] ℝ), u ≠ 0 ∧
    (∀ x y z : E, u x = u y → gapOf (world F) x z = gapOf (world F) y z) ∧ ∃ T > 0,
    ∀ x y z : E, |u x - u y| ≤ T → |u y - u z| ≤ T → |u x - u z| ≤ T →
      ((0 < gapOf (world F) x y ↔ u x ≠ u y) ∧
        (Line.nearer (gapOf (world F)) x y z ↔ Order.Btw u x y z)) := by
  obtain ⟨u, p, hp, inter, g⟩ := coordinate F one
  obtain ⟨T, pos, grow⟩ := gap_grows inter
  refine ⟨u, fun h => by rw [h] at hp; simp at hp, fun x y z e => by rw [g, g, e], T, pos, fun x y z a b c => ⟨?_, ?_⟩⟩
  · rw [g]
    have z : content (turn (X p) 0) = 0 := by
      have := g x x
      rw [sub_self, abs_zero, gapOf_self] at this
      exact this.symm
    have := grow.lt_iff_lt ⟨le_refl _, pos.le⟩ (⟨abs_nonneg _, a⟩ : |u x - u y| ∈ Icc 0 T)
    simp only [z] at this
    rw [this, abs_pos, sub_ne_zero]
  · unfold Line.nearer
    rw [g, g, g, Order.btw_iff]
    exact and_congr (grow.lt_iff_lt ⟨abs_nonneg _, a⟩ ⟨abs_nonneg _, c⟩)
      (grow.lt_iff_lt ⟨abs_nonneg _, b⟩ ⟨abs_nonneg _, c⟩)

/-! ## Two interactions -/

omit F in
/-- If every small enough combination of two operators is seen to interact
    to first order, it is seen to interact. -/
theorem seen (Y : (ℝ × ℝ) →ₗ[ℝ] Matrix (m × n) (m × n) ℂ)
    (inter : ∀ t, NoInteraction (Y t) → t = 0) :
    ∃ ε > 0, ∀ t : ℝ × ℝ, t ≠ 0 → ‖t‖ < ε → 0 < content (turn (Y t) 1) := by
  rcases isEmpty_or_nonempty m with em | ⟨⟨o⟩⟩
  · have := inter (1, 0) ⟨0, 0, by ext ⟨i, _⟩; exact em.elim i⟩
    simp at this
  rcases isEmpty_or_nonempty n with en | ⟨⟨v⟩⟩
  · have := inter (1, 0) ⟨0, 0, by ext ⟨_, j⟩; exact en.elim j⟩
    simp at this
  let L : (ℝ × ℝ) →L[ℝ] Matrix (m × n) (m × n) ℂ :=
    LinearMap.toContinuousLinearMap ((-Complex.I) • Y)
  have hL : ∀ t, turn (Y t) 1 = exp ℝ (L t) := fun t => by
    unfold turn; rw [one_smul]; rfl
  have dU : HasFDerivAt (fun t : ℝ × ℝ => exp ℝ (L t)) L 0 := by
    have h1 : HasFDerivAt (exp ℝ) (1 : Matrix (m × n) (m × n) ℂ →L[ℝ] _) (L 0) := by
      rw [map_zero]; exact hasFDerivAt_exp_zero
    simpa using h1.comp (0 : ℝ × ℝ) L.hasFDerivAt
  have dE : ∀ x y, HasFDerivAt (fun t : ℝ × ℝ => exp ℝ (L t) x y) ((entry x y).comp L) 0 :=
    fun x y => (entry x y).hasFDerivAt.comp (0 : ℝ × ℝ) dU
  let G : ℝ × ℝ → (m × m × n × n → ℂ) := fun t q =>
    exp ℝ (L t) (q.1, q.2.2.1) (q.2.1, q.2.2.2) * exp ℝ (L t) (o, v) (o, v) -
      exp ℝ (L t) (q.1, v) (q.2.1, v) * exp ℝ (L t) (o, q.2.2.1) (o, q.2.2.2)
  have dG : HasFDerivAt G (ContinuousLinearMap.pi fun q : m × m × n × n => _) 0 :=
    hasFDerivAt_pi.mpr fun q => ((dE _ _).mul (dE _ _)).sub ((dE _ _).mul (dE _ _))
  have kr : ∀ (i i' : m) (j j' : n), (1 : Matrix (m × n) (m × n) ℂ) (i, j) (i', j') =
      (1 : Matrix m m ℂ) i i' * (1 : Matrix n n ℂ) j j' := by
    intro i i' j j'
    rw [← one_kronecker_one]; rfl
  obtain ⟨C, hC⟩ : ∃ C, ∀ z : ℝ × ℝ, ‖z‖ ≤ C * ‖(ContinuousLinearMap.pi fun q : m × m × n × n =>
      (exp ℝ (L 0) (q.1, q.2.2.1) (q.2.1, q.2.2.2) • (entry (o, v) (o, v)).comp L +
        exp ℝ (L 0) (o, v) (o, v) • (entry (q.1, q.2.2.1) (q.2.1, q.2.2.2)).comp L) -
      (exp ℝ (L 0) (q.1, v) (q.2.1, v) • (entry (o, q.2.2.1) (o, q.2.2.2)).comp L +
        exp ℝ (L 0) (o, q.2.2.1) (o, q.2.2.2) • (entry (q.1, v) (q.2.1, v)).comp L) :
        (ℝ × ℝ) →L[ℝ] (m × m × n × n → ℂ)) z‖ := by
    set D := (ContinuousLinearMap.pi fun q : m × m × n × n =>
      (exp ℝ (L 0) (q.1, q.2.2.1) (q.2.1, q.2.2.2) • (entry (o, v) (o, v)).comp L +
        exp ℝ (L 0) (o, v) (o, v) • (entry (q.1, q.2.2.1) (q.2.1, q.2.2.2)).comp L) -
      (exp ℝ (L 0) (q.1, v) (q.2.1, v) • (entry (o, q.2.2.1) (o, q.2.2.2)).comp L +
        exp ℝ (L 0) (o, q.2.2.1) (o, q.2.2.2) • (entry (q.1, v) (q.2.1, v)).comp L) :
        (ℝ × ℝ) →L[ℝ] (m × m × n × n → ℂ)) with hD
    have ker : LinearMap.ker D.toLinearMap = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro t ht
      refine inter t ⟨_, _, slices (Y t) o v fun i i' j j' => ?_⟩
      have := congrFun ht (i, i', j, j')
      have ent : ∀ x y, entry x y (L t) = (-Complex.I) * Y t x y := fun x y => rfl
      simp only [hD, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_pi',
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, map_zero, exp_zero, ent, kr, Matrix.one_apply_eq,
        smul_eq_mul, Pi.zero_apply] at this
      linear_combination Complex.I * this + (Y t (i, j) (i', j') - (Y t (i, v) (i', v) *
        (1 : Matrix n n ℂ) j j' + (1 : Matrix m m ℂ) i i' * Y t (o, j) (o, j') -
        (1 : Matrix m m ℂ) i i' * (1 : Matrix n n ℂ) j j' * Y t (o, v) (o, v))) * Complex.I_sq
    obtain ⟨C, _, hC⟩ := D.toLinearMap.exists_antilipschitzWith ker
    exact ⟨C, fun z => by simpa [dist_eq_norm] using hC.le_mul_dist z 0⟩
  have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ × ℝ), G t ≠ 0 := dG.eventually_ne ⟨C, hC⟩
  obtain ⟨ε, he, b⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ev)
  refine ⟨ε, he, fun t t0 ht => ?_⟩
  refine lt_of_le_of_ne (joint_nonneg _) fun z => b (by rwa [dist_zero_right]) t0 ?_
  funext q
  have := (joint_eq_zero _).mp z.symm (q.1, q.2.1) (o, o) (q.2.2.1, q.2.2.2) (v, v)
  rw [hL] at this
  exact this

omit F [Fintype m] [Fintype n] in
/-- Two combinations that interact independently. -/
theorem pair (more : 2 ≤ interactions X) :
    ∃ p q : E, ∀ a b : ℝ, a • p + b • q ∈ idle X → a = 0 ∧ b = 0 := by
  have fin : Module.Finite ℝ (E ⧸ idle X) := Module.finite_of_finrank_pos (by
    show 0 < interactions X; omega)
  obtain ⟨p', hp'⟩ : ∃ p' : E ⧸ idle X, p' ≠ 0 := by
    have : Nontrivial (E ⧸ idle X) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
      show 0 < interactions X; omega)
    exact exists_ne 0
  obtain ⟨q', hq'⟩ : ∃ q' : E ⧸ idle X, q' ∉ Submodule.span ℝ {p'} := by
    by_contra all
    push_neg at all
    have : interactions X ≤ 1 := by
      refine finrank_le_one p' fun w => ?_
      exact Submodule.mem_span_singleton.mp (all w)
    omega
  obtain ⟨p, rfl⟩ := (idle X).mkQ_surjective p'
  obtain ⟨q, rfl⟩ := (idle X).mkQ_surjective q'
  refine ⟨p, q, fun a b h => ?_⟩
  have z : a • (idle X).mkQ p + b • (idle X).mkQ q = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h
  have b0 : b = 0 := by
    by_contra b0
    apply hq'
    rw [Submodule.mem_span_singleton]
    refine ⟨-(a / b), ?_⟩
    have : (idle X).mkQ q = b⁻¹ • (b • (idle X).mkQ q) := by
      rw [smul_smul, inv_mul_cancel₀ b0, one_smul]
    rw [this, eq_neg_of_add_eq_zero_right z, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  rw [b0, zero_smul, add_zero] at z
  exact ⟨(smul_eq_zero.mp z).resolve_right hp', b0⟩

/-- **Two independent interactions: near any reading there is a sheet.** Two
    numbers are needed to say which of the readings is meant, and all of
    them differ. -/
theorem sheet (more : 2 ≤ interactions X) {ρ : ℝ} (hρ : 0 < ρ) : ∃ e : ℝ × ℝ → E, Continuous e ∧
    (∀ t, ‖e t‖ < ρ) ∧ ∀ i j, 0 < gapOf (world F) (e i) (e j) ↔ i ≠ j := by
  obtain ⟨p, q, ind⟩ := pair more
  obtain ⟨P, hP⟩ : ∃ P : (ℝ × ℝ) →ₗ[ℝ] E, ∀ t : ℝ × ℝ, P t = t.1 • p + t.2 • q :=
    ⟨(LinearMap.fst ℝ ℝ ℝ).smulRight p + (LinearMap.snd ℝ ℝ ℝ).smulRight q, fun t => rfl⟩
  obtain ⟨ε, he, sees⟩ := seen (X ∘ₗ P) (fun t h => by
    have h : P t ∈ idle X := h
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
  refine ⟨fun t => P (a t), Pc.comp ac, fun t => ?_, fun i j => ⟨?_, fun ij => ?_⟩⟩
  · have := inside (by rw [dist_zero_right]; linarith [az t] : dist (a t) 0 < η)
    rwa [map_zero, dist_zero_right] at this
  · rintro h rfl
    rw [gapOf_self] at h
    exact lt_irrefl _ h
  · rw [gap_block, ← map_sub]
    refine sees (a i - a j) (fun z => ij ?_) ?_
    · have z := sub_eq_zero.mp z
      rw [ha, ha, Prod.mk.injEq] at z
      exact Prod.ext (Real.arctan_injective (mul_left_cancel₀ cp.ne' z.1))
        (Real.arctan_injective (mul_left_cancel₀ cp.ne' z.2))
    · calc ‖a i - a j‖ ≤ ‖a i‖ + ‖a j‖ := norm_sub_le _ _
        _ < ε := by linarith [az i, az j]

/-- The readings within ρ of a given one. -/
abbrev Near (E : Type*) [NormedAddCommGroup E] (ρ : ℝ) := {k : E // ‖k‖ < ρ}

/-- Two nearby readings differ as far as the constraints can tell. -/
def differ (ρ : ℝ) (x y : Near E ρ) : Prop := 0 < gapOf (world F) x.1 y.1

/-- **Two independent interactions: no order, by any rule.** Take any
    neighbourhood of a reading, however small, and any rule that finds a
    middle one of every three readings that differ. The rule changes its
    answer under arbitrarily small changes of the readings. -/
theorem two (more : 2 ≤ interactions X) {ρ : ℝ} (hρ : 0 < ρ) (M : Near E ρ → Near E ρ → Near E ρ → Prop) :
    ¬ Line.Steady (differ F ρ) M := by
  obtain ⟨e, ec, small, D⟩ := sheet F more hρ
  exact Line.no_sheet (fun t => ⟨e t, small t⟩) (ec.subtype_mk _) D

/-! ## The count decides -/

/-- With one interaction the rule read off the constraints is steady near
    any reading. -/
theorem steady [FiniteDimensional ℝ E] (h : interactions X = 1) : ∃ ρ > 0,
    Line.Steady (differ F ρ) (Line.nearer fun x y : Near E ρ => gapOf (world F) x.1 y.1) := by
  obtain ⟨u, _, same, T, pos, order⟩ := one F h
  have uc : Continuous u := u.continuous_of_finiteDimensional
  obtain ⟨ρ, hρ, b⟩ := Metric.continuousAt_iff.mp (uc.continuousAt (x := 0)) (T/2) (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  have size : ∀ x : Near E ρ, |u x.1| < T/2 := fun x => by
    have := b (by rw [dist_zero_right]; exact x.2 : dist x.1 0 < ρ)
    rwa [map_zero, dist_zero_right] at this
  have close : ∀ x y : Near E ρ, |u x.1 - u y.1| ≤ T := fun x y =>
    (abs_sub _ _).trans (by linarith [size x, size y])
  have dif : ∀ x y : Near E ρ, 0 < gapOf (world F) x.1 y.1 ↔ u x.1 ≠ u y.1 := fun x y =>
    (order x.1 y.1 y.1 (close x y) (close y y) (close x y)).1
  have wc : Continuous fun k : E => turn (X k) 1 := by
    unfold turn
    have Xc : Continuous X := X.continuous_of_finiteDimensional
    exact (exp_continuous (𝕂 := ℝ) (𝔸 := Matrix (m × n) (m × n) ℂ)).comp
      ((Xc.const_smul (-Complex.I)).const_smul (1:ℝ))
  refine Line.of_difference (fun x y : Near E ρ => gapOf (world F) x.1 y.1) ?_
    (fun x y => gapOf_symm _ _ _) (fun x y => joint_nonneg _) ?_ ?_
  · simp only [gap_block]
    exact content_continuous.comp (wc.comp
      ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)))
  · intro x y z e
    refine same _ _ _ ?_
    by_contra ne
    exact absurd e ((dif x y).mpr ne).ne'
  · intro x y z a b c
    have a := (dif x y).mp a
    have b := (dif y z).mp b
    have c := (dif x z).mp c
    have t : ∀ x y z : Near E ρ, Line.nearer (fun x y : Near E ρ => gapOf (world F) x.1 y.1) x y z ↔
        Order.Btw u x.1 y.1 z.1 := fun x y z =>
      (order x.1 y.1 z.1 (close x y) (close y z) (close x z)).2
    rw [t, t, t]
    unfold Order.Btw
    rcases lt_or_gt_of_ne a with a | a <;> rcases lt_or_gt_of_ne b with b | b <;>
      rcases lt_or_gt_of_ne c with c | c <;> simp [a, b, c]

/-- **Which constraints put their readings in a line: those with exactly
    one independent interaction.** The left side says that, near a reading,
    some rule finds a middle one of every three readings that differ, that
    it is stable under small changes, and that some readings do differ. -/
theorem line_iff [FiniteDimensional ℝ E] : interactions X = 1 ↔
    ∃ ρ > 0, (∃ M, Line.Steady (differ F ρ) M) ∧ ∃ x y, differ F ρ x y := by
  constructor
  · intro h
    obtain ⟨ρ, hρ, s⟩ := steady F h
    obtain ⟨u, u0, same, T, pos, order⟩ := one F h
    refine ⟨ρ, hρ, ⟨_, s⟩, ?_⟩
    by_contra all
    push_neg at all
    -- otherwise the coordinate would vanish on a neighbourhood
    apply u0
    ext k
    have uc : Continuous fun s : ℝ => (s • k, u (s • k)) :=
      (continuous_id.smul continuous_const).prodMk
        (u.continuous_of_finiteDimensional.comp (continuous_id.smul continuous_const))
    have ev : ∀ᶠ s in 𝓝 (0:ℝ), ‖s • k‖ < ρ ∧ |u (s • k)| < T := by
      have h1 : ∀ᶠ s in 𝓝 (0:ℝ), ‖s • k‖ < ρ := by
        refine (continuous_fst.comp uc).norm.continuousAt.eventually_lt continuousAt_const ?_
        simpa using hρ
      have h2 : ∀ᶠ s in 𝓝 (0:ℝ), |u (s • k)| < T := by
        refine (continuous_abs.comp (continuous_snd.comp uc)).continuousAt.eventually_lt
          continuousAt_const ?_
        simpa using pos
      exact h1.and h2
    obtain ⟨e, he, b⟩ := Metric.eventually_nhds_iff.mp ev
    obtain ⟨h1, h2⟩ := b (y := e/2) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
    have no := all ⟨(e/2) • k, h1⟩ ⟨0, by simpa using hρ⟩
    have := (order ((e/2) • k) 0 0 (by simpa using h2.le) (by simpa using pos.le)
      (by simpa using h2.le)).1
    have z : u ((e/2) • k) = u 0 := by
      by_contra ne
      exact no (this.mpr ne)
    rw [map_smul, map_zero, smul_eq_mul] at z
    exact (mul_eq_zero.mp z).resolve_left (by linarith)
  · rintro ⟨ρ, hρ, ⟨M, s⟩, x, y, d⟩
    by_contra h
    rcases Nat.lt_or_ge (interactions X) 1 with lt | ge
    · -- no interaction: nothing differs
      have zero : Module.finrank ℝ (E ⧸ idle X) = 0 := by
        have : interactions X = 0 := by omega
        exact this
      have sub := Module.finrank_zero_iff.mp zero
      have mem : x.1 - y.1 ∈ idle X := by
        rw [← Submodule.Quotient.mk_eq_zero]; exact Subsingleton.elim _ _
      have := gap_idle F mem
      exact absurd d (by unfold differ; rw [this]; exact lt_irrefl _)
    · exact two F (by omega) hρ M s

/-! ## An example with two -/

/-- The two operators XX and ZZ of a pair of two-level systems. -/
def XX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := !![0, 1; 1, 0] ⊗ₖ !![0, 1; 1, 0]
def ZZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := !![1, 0; 0, -1] ⊗ₖ !![1, 0; 0, -1]

omit F in
/-- They interact independently, so one constraint for each gives no order. -/
theorem example_two (a b : ℝ) (h : NoInteraction (a • XX + b • ZZ)) : a = 0 ∧ b = 0 := by
  obtain ⟨c, d, h⟩ := h
  have e := fun i j k l => congrFun (congrFun h (i, j)) (k, l)
  have h1 := e 0 0 1 1
  have d00 := e 0 0 0 0
  have d01 := e 0 1 0 1
  have d10 := e 1 0 1 0
  have d11 := e 1 1 1 1
  simp [XX, ZZ, Matrix.kroneckerMap_apply] at h1 d00 d01 d10 d11
  refine ⟨h1, ?_⟩
  have : (4 : ℂ) * b = 0 := by linear_combination d00 + d11 - d01 - d10
  have := (mul_eq_zero.mp this).resolve_left (by norm_num)
  exact_mod_cast this

/-- One constraint with XX and one with ZZ. -/
noncomputable def both : (ℝ × ℝ) →ₗ[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight XX + (LinearMap.snd ℝ ℝ ℝ).smulRight ZZ

omit F in
theorem both_apply (t : ℝ × ℝ) : both t = t.1 • XX + t.2 • ZZ := rfl

omit F in
theorem both_family : Family both := by
  have hX : XXᴴ = XX := by
    unfold XX; rw [conjTranspose_kronecker]
    congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply])
  have hZ : ZZᴴ = ZZ := by
    unfold ZZ; rw [conjTranspose_kronecker]
    congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply])
  have c : Commute XX ZZ := by
    show XX * ZZ = ZZ * XX
    unfold XX ZZ
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [Matrix.kroneckerMap_apply]
  constructor
  · intro k
    show (both k)ᴴ = both k
    rw [both_apply, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, hX, hZ,
      star_trivial, star_trivial]
  · intro k l
    rw [both_apply, both_apply]
    have a := ((Commute.refl XX).smul_left k.1).smul_right l.1
    have b := (c.smul_left k.1).smul_right l.2
    have d := (c.symm.smul_left k.2).smul_right l.1
    have e := ((Commute.refl ZZ).smul_left k.2).smul_right l.2
    exact (a.add_right b).add_left (d.add_right e)

omit F in
/-- **Two commuting constraints and no time order.** -/
theorem both_no_order {ρ : ℝ} (hρ : 0 < ρ) (M : Near (ℝ × ℝ) ρ → Near (ℝ × ℝ) ρ → Near (ℝ × ℝ) ρ → Prop) :
    ¬ Line.Steady (differ both_family ρ) M := by
  refine two both_family ?_ hρ M
  have bot : idle both = ⊥ := by
    rw [eq_bot_iff]
    intro t h
    have := example_two t.1 t.2 h
    exact Prod.ext this.1 this.2
  have := (Submodule.quotEquivOfEqBot _ bot).finrank_eq
  show 2 ≤ Module.finrank ℝ ((ℝ × ℝ) ⧸ idle both)
  rw [this, Module.finrank_prod, Module.finrank_self]

#print axioms block
#print axioms gap_block
#print axioms none
#print axioms coordinate
#print axioms one
#print axioms seen
#print axioms pair
#print axioms sheet
#print axioms two
#print axioms steady
#print axioms line_iff
#print axioms example_two
#print axioms both_family
#print axioms both_no_order
end Count
