import Everywhere
import Solved

/- A clock at every place. The clocks at the places `x` can be set forward by any amounts `a x`, each place by itself. The energy of every single place has to be zero, not only their sum. Is there a state that obeys all of these constraints? And do questions tell time in it, whatever the rates at which the clocks of the places run? -/
namespace Eachplace
open Typical Bare Beats Filter Generate Solved Stretched MeasureTheory
open scoped InnerProductSpace Topology

variable {X : Type*} [Fintype X] [DecidableEq X] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- **Clocks at all places.** `U a` sets the clock at each place `x` forward by `a x`. -/
structure Places (U : (X → ℝ) → J →ₗᵢ[ℂ] J) : Prop where
  none : ∀ y, U 0 y = y
  add : ∀ a b y, U (a + b) y = U a (U b y)
  cont : ∀ y, Continuous fun a => U a y

/-- The motion when the clock at `x` runs at the rate `N x`. -/
def along (U : (X → ℝ) → J →ₗᵢ[ℂ] J) (N : X → ℝ) (t : ℝ) : J →ₗᵢ[ℂ] J := U (t • N)

/-- Only the clock at `x` runs. -/
def only (x : X) : X → ℝ := Pi.single x 1

variable {U : (X → ℝ) → J →ₗᵢ[ℂ] J}

omit [Fintype X] [DecidableEq X] in
theorem Places.motion (p : Places U) (N : X → ℝ) : Motion (along U N) where
  none y := by show U ((0 : ℝ) • N) y = y; rw [zero_smul, p.none]
  add s t y := by show U ((s + t) • N) y = U (s • N) (U (t • N) y); rw [add_smul, p.add]
  cont y := (p.cont y).comp (continuous_id.smul continuous_const)

omit [Fintype X] [DecidableEq X] in
theorem Places.swap (p : Places U) (a b : X → ℝ) (y : J) : U a (U b y) = U b (U a y) := by rw [← p.add, add_comm, p.add]

omit [Fintype X] [DecidableEq X] in
/-- If two things change at the same time, the changes add up. -/
theorem together {A : ℝ → J →ₗᵢ[ℂ] J} (A0 : ∀ y, A 0 y = y) (Ac : ∀ y, Continuous fun t => A t y) {g : ℝ → J} {d a b : J} (hA : HasDerivAt (fun t => A t d) a 0) (hg : HasDerivAt g b 0) (g0 : g 0 = d) : HasDerivAt (fun t => A t (g t)) (a + b) 0 := by
  rw [hasDerivAt_iff_isLittleO] at hA hg ⊢
  simp only [sub_zero, A0, g0] at hA hg ⊢
  have h1 : (fun t => A t (g t - d - t • b)) =o[𝓝 0] fun t : ℝ => t := by
    refine Asymptotics.IsLittleO.of_norm_left ?_
    simp only [LinearIsometry.norm_map]
    exact hg.norm_left
  have h2 : (fun t : ℝ => t • (A t b - b)) =o[𝓝 0] fun t : ℝ => t := by
    have : Tendsto (fun t => A t b - b) (𝓝 0) (𝓝 0) := by
      have := ((Ac b).tendsto 0).sub_const b
      rwa [A0, sub_self] at this
    have := (Asymptotics.isBigO_refl (fun t : ℝ => t) (𝓝 0)).smul_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).mpr this)
    simpa using this
  refine ((h1.add h2).add hA).congr_left fun t => ?_
  have : A t (t • b) = t • A t b := ((A t).toLinearMap.restrictScalars ℝ).map_smul t b
  rw [map_sub, map_sub, this, smul_add, smul_sub]; abel

/-- **The states on which the energies of all places are defined.** -/
def Common (U : (X → ℝ) → J →ₗᵢ[ℂ] J) : Submodule ℂ J := ⨅ x, Dom (along U (only x))

omit [Fintype X] in
theorem mem_common {y : J} : y ∈ Common U ↔ ∀ x, y ∈ Dom (along U (only x)) := Submodule.mem_iInf _

/-- On these states the energy is defined for clocks that run at any rates. -/
theorem runs (p : Places U) (N : X → ℝ) {y : J} (h : y ∈ Common U) : y ∈ Dom (along U N) := by
  have part : ∀ F : Finset X, DifferentiableAt ℝ (fun t => along U (∑ x ∈ F, N x • only x) t y) 0 := fun F => by
    induction F using Finset.induction_on with
    | empty =>
      refine (differentiableAt_const y).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      show U (t • ∑ x ∈ ∅, N x • only x) y = y
      rw [Finset.sum_empty, smul_zero, p.none]
    | insert x F hx ih =>
      have d : HasDerivAt (fun t => along U (N x • only x) t y) (N x • deriv (fun t => along U (only x) t y) 0) 0 := by
        have h1 : HasDerivAt (fun t => along U (only x) t y) (deriv (fun t => along U (only x) t y) 0) (0 * N x) := by rw [zero_mul]; exact DifferentiableAt.hasDerivAt (mem_common.mp h x)
        have h2 : HasDerivAt (fun t : ℝ => t * N x) (N x) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (N x)
        refine (h1.scomp (0 : ℝ) h2).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        show U (t • N x • only x) y = U ((t * N x) • only x) y
        rw [smul_smul]
      have := together (p.motion (N x • only x)).none (p.motion (N x • only x)).cont d ih.hasDerivAt ((p.motion _).none y)
      refine this.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      show U (t • ∑ x ∈ insert x F, N x • only x) y = U (t • N x • only x) (U (t • ∑ x ∈ F, N x • only x) y)
      rw [Finset.sum_insert hx, smul_add, p.add]
  have := part Finset.univ
  rwa [show ∑ x, N x • only x = N from funext fun z => by simp [only, Pi.single_apply]] at this

omit [Fintype X] in
/-- A map that goes along with the clocks leaves the common states common. -/
theorem keeps (A : J →L[ℂ] J) {x : X} (h : ∀ t y, A (along U (only x) t y) = along U (only x) t (A y)) {y : J} (hy : y ∈ Dom (along U (only x))) : A y ∈ Dom (along U (only x)) := by
  have := (A.restrictScalars ℝ).differentiableAt.comp (0 : ℝ) (mem_dom.mp hy)
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => (h t y).symm)

/-- The common states after the clocks have been set forward. -/
def set (p : Places U) (a : X → ℝ) (d : Common U) : Common U := ⟨U a d, mem_common.mpr fun x => keeps (U a).toContinuousLinearMap (fun t y => p.swap a (t • only x) y) (mem_common.mp d.2 x)⟩

variable {G : Type*} [Group G] [MulAction G X]

/-- **The places can be renamed.** `P g` moves what is at the place `x` to the place `g • x`, and the clock with it. -/
structure Renames (U : (X → ℝ) → J →ₗᵢ[ℂ] J) (P : G → J →ₗᵢ[ℂ] J) : Prop where
  mul : ∀ g h y, P (g * h) y = P g (P h y)
  carry : ∀ g x t y, P g (along U (only x) t y) = along U (only (g • x)) t (P g y)

variable {P : G → J →ₗᵢ[ℂ] J}

omit [Fintype X] in
theorem Renames.keeps (r : Renames U P) (g : G) {y : J} (h : y ∈ Common U) : P g y ∈ Common U := mem_common.mpr fun x => by
  have := ((P g).toContinuousLinearMap.restrictScalars ℝ).differentiableAt.comp (0 : ℝ) (mem_dom.mp (mem_common.mp h (g⁻¹ • x)))
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show along U (only x) t (P g y) = P g (along U (only (g⁻¹ • x)) t y)
  rw [r.carry, smul_inv_smul]

/-- The common states with renamed places. -/
def rename (r : Renames U P) (g : G) (d : Common U) : Common U := ⟨P g d, r.keeps g d.2⟩

section mean
variable [CompleteSpace J] {V : ℝ → J →ₗᵢ[ℂ] J}

/-- The mean of a state over the times from `0` to `T`. -/
noncomputable def mean (m : Motion V) (T : ℝ) : J →L[ℂ] J := ((T⁻¹ : ℝ) : ℂ) • total V m.cont T

omit [CompleteSpace J] in
theorem mean_at (m : Motion V) (T : ℝ) (y : J) : mean m T y = T⁻¹ • total V m.cont T y := by
  show ((T⁻¹ : ℝ) : ℂ) • total V m.cont T y = _
  rw [Complex.coe_smul]

omit [CompleteSpace J] in
theorem mean_norm (m : Motion V) {T : ℝ} (T0 : 0 < T) (y : J) : ‖mean m T y‖ ≤ ‖y‖ := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T) (f := fun r => V r y) (C := ‖y‖) fun r _ => ((V r).norm_map y).le
  rw [sub_zero, abs_of_pos T0] at this
  rw [mean_at, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos T0, inv_mul_le_iff₀ T0, mul_comm]
  exact this

omit [CompleteSpace J] in
/-- What the motion changes has a small mean over a long time. -/
theorem mean_change (m : Motion V) {T : ℝ} (T0 : 0 < T) (t : ℝ) (y : J) : ‖mean m T (V t y - y)‖ ≤ 2 * |t| * ‖y‖ / T := by
  rw [mean_at, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos T0, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ T0.le
  rw [split m.cont m.add]
  have a := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + t) (f := fun r => V r y) (C := ‖y‖) fun r _ => ((V r).norm_map _).le
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t) (f := fun r => V r y) (C := ‖y‖) fun r _ => ((V r).norm_map _).le
  rw [add_sub_cancel_left] at a
  rw [sub_zero] at b
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem mean_slow (m : Motion V) (y : Dom V) {ε : ℝ} (ε0 : 0 ≤ ε) (h : ‖gen V y‖ ≤ ε) {T : ℝ} (T0 : 0 < T) : ‖mean m T (y : J) - y‖ ≤ ε * T := by
  have := near m.none m.add m.cont y ε0 h T0.le
  rw [mean_at, show T⁻¹ • total V m.cont T (y : J) - y = T⁻¹ • (total V m.cont T (y : J) - T • (y : J)) by rw [smul_sub, inv_smul_smul₀ T0.ne'], norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos T0, inv_mul_le_iff₀ T0]
  linarith

theorem mean_swap (m : Motion V) (T : ℝ) (A : J →L[ℂ] J) (h : ∀ t y, A (V t y) = V t (A y)) (y : J) : A (mean m T y) = mean m T (A y) := by
  rw [mean_at, mean_at, show A (T⁻¹ • total V m.cont T y) = T⁻¹ • A (total V m.cont T y) from (A.restrictScalars ℝ).map_smul _ _, total_at, total_at]
  congr 1
  rw [← A.intervalIntegral_comp_comm ((m.cont y).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun r _ => h r y

theorem mean_dom (m : Motion V) (T : ℝ) (y : J) : mean m T y ∈ Dom V := (Dom V).smul_mem _ (smooth m.add m.cont T y)

/-- The mean over a short time is close to the state. -/
theorem mean_close (m : Motion V) (y : J) {ε : ℝ} (ε0 : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ T, 0 < T → T ≤ δ → ‖mean m T y - y‖ ≤ ε := by
  obtain ⟨δ, δ0, h⟩ := Metric.continuous_iff.mp (m.cont y) 0 ε ε0
  refine ⟨δ / 2, half_pos δ0, fun T T0 hT => ?_⟩
  have e : total V m.cont T y - T • y = ∫ r in (0 : ℝ)..T, (V r y - y) := by
    rw [intervalIntegral.integral_sub ((m.cont _).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, total_at]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T) (f := fun r => V r y - y) (C := ε) fun r hr => by
    rw [Set.uIoc_of_le T0.le] at hr
    have := h r (by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; linarith [hr.2])
    rw [m.none, dist_eq_norm] at this
    exact this.le
  rw [← e, sub_zero, abs_of_pos T0] at b
  rw [mean_at, show T⁻¹ • total V m.cont T y - y = T⁻¹ • (total V m.cont T y - T • y) by rw [smul_sub, inv_smul_smul₀ T0.ne'], norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos T0, inv_mul_le_iff₀ T0]
  linarith

/-- The mean over the times of the places in a list, one after the other. -/
noncomputable def means (p : Places U) (T : ℝ) : List X → J →L[ℂ] J
  | [] => ContinuousLinearMap.id ℂ J
  | x :: l => (means p T l) ∘L mean (p.motion (only x)) T

omit [Fintype X] [CompleteSpace J] in
theorem means_norm (p : Places U) {T : ℝ} (T0 : 0 < T) : ∀ (l : List X) (y : J), ‖means p T l y‖ ≤ ‖y‖
  | [], _ => le_rfl
  | _ :: l, y => (means_norm p T0 l _).trans (mean_norm _ T0 y)

omit [Fintype X] in
theorem means_swap (p : Places U) (T : ℝ) (A : J →L[ℂ] J) (h : ∀ x t y, A (along U (only x) t y) = along U (only x) t (A y)) : ∀ (l : List X) (y : J), A (means p T l y) = means p T l (A y)
  | [], _ => rfl
  | x :: l, y => by
    show A (means p T l (mean _ T y)) = means p T l (mean _ T (A y))
    rw [means_swap p T A h l, mean_swap _ T A (h x)]

omit [Fintype X] in
theorem means_change (p : Places U) {T : ℝ} (T0 : 0 < T) {x : X} (t : ℝ) : ∀ (l : List X) (_ : x ∈ l) (y : J), ‖means p T l (along U (only x) t y - y)‖ ≤ 2 * |t| * ‖y‖ / T
  | z :: l, h, y => by
    show ‖means p T l (mean _ T _)‖ ≤ _
    by_cases e : x = z
    · subst e
      exact (means_norm p T0 l _).trans (mean_change _ T0 t y)
    · have hl : x ∈ l := (List.mem_cons.mp h).resolve_left e
      have q : mean (p.motion (only z)) T (along U (only x) t y) = along U (only x) t (mean (p.motion (only z)) T y) := (mean_swap (p.motion (only z)) T (along U (only x) t).toContinuousLinearMap (fun s y => p.swap _ _ y) y).symm
      rw [map_sub, q]
      refine (means_change p T0 t l hl _).trans (div_le_div_of_nonneg_right ?_ T0.le)
      exact mul_le_mul_of_nonneg_left (mean_norm _ T0 y) (by positivity)

omit [Fintype X] [CompleteSpace J] in
theorem means_near (p : Places U) {T : ℝ} (T0 : 0 < T) {δ : ℝ} {y : J} (h : ∀ x, ‖mean (p.motion (only x)) T y - y‖ ≤ δ) : ∀ l : List X, ‖means p T l y - y‖ ≤ l.length * δ
  | [] => by show ‖y - y‖ ≤ _; simp
  | x :: l => by
    show ‖means p T l (mean _ T y) - y‖ ≤ _
    rw [show means p T l (mean (p.motion (only x)) T y) - y = means p T l (mean (p.motion (only x)) T y - y) + (means p T l y - y) by rw [map_sub]; abel, List.length_cons, Nat.cast_succ]
    have := (norm_add_le _ _).trans (add_le_add ((means_norm p T0 l _).trans (h x)) (means_near p T0 h l))
    linarith

omit [Fintype X] in
theorem means_dom (p : Places U) (T : ℝ) {x : X} : ∀ (l : List X) (_ : x ∈ l) (y : J), means p T l y ∈ Dom (along U (only x))
  | z :: l, h, y => by
    show means p T l (mean _ T y) ∈ _
    by_cases e : x = z
    · subst e
      exact keeps _ (fun t y => (means_swap p T (along U (only x) t).toContinuousLinearMap (fun _ _ _ => p.swap _ _ _) l y).symm) (mean_dom _ T y)
    · exact means_dom p T l ((List.mem_cons.mp h).resolve_left e) _

theorem means_common (p : Places U) (T : ℝ) (y : J) : means p T Finset.univ.toList y ∈ Common U := mem_common.mpr fun x => means_dom p T _ (by simp) y

/-- **The common states come close to every state.** -/
theorem common_dense (p : Places U) : DenseRange (Common U).subtypeₗᵢ := fun y => by
  rw [Metric.mem_closure_iff]
  intro ε ε0
  have k0 : 0 < ((Finset.univ : Finset X).toList.length + 1 : ℝ) := by positivity
  choose δ δ0 h using fun x => mean_close (p.motion (only x)) y (div_pos ε0 k0)
  obtain ⟨T, T0, hT⟩ : ∃ T : ℝ, 0 < T ∧ ∀ x, T ≤ δ x := by
    rcases isEmpty_or_nonempty X with e | n
    · exact ⟨1, one_pos, fun x => (e.false x).elim⟩
    · obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
      exact ⟨δ x, δ0 x, fun z => hx z (Finset.mem_univ z)⟩
  refine ⟨_, ⟨⟨_, means_common p T y⟩, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine (means_near p T0 (fun x => h x T T0 (hT x)) _).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ k0]; nlinarith

end mean

section state
variable [CompleteSpace J] [Fintype G]

/-- The mean over all ways to rename the places. -/
noncomputable def even (P : G → J →ₗᵢ[ℂ] J) : J →L[ℂ] J := ((Fintype.card G : ℂ)⁻¹) • ∑ g, (P g).toContinuousLinearMap

omit [CompleteSpace J] [Group G] [MulAction G X] in
theorem even_at (P : G → J →ₗᵢ[ℂ] J) (y : J) : even P y = (Fintype.card G : ℂ)⁻¹ • ∑ g, P g y := by
  show (Fintype.card G : ℂ)⁻¹ • (∑ g, (P g).toContinuousLinearMap) y = _
  rw [ContinuousLinearMap.sum_apply]; rfl

omit [CompleteSpace J] in
/-- A mean of small things is small. -/
theorem even_le {f : G → J} {C : ℝ} (h : ∀ g, ‖f g‖ ≤ C) : ‖(Fintype.card G : ℂ)⁻¹ • ∑ g, f g‖ ≤ C := by
  have c0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ c0]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun g _ => h g).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [CompleteSpace J] [MulAction G X] in
theorem even_same {y : J} (h : ∀ g, P g y = y) : even P y = y := by
  have c0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [even_at, Finset.sum_congr rfl fun g _ => h g, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ c0]

/-- All that the clocks and the new names of the places change. -/
def changes (p : Places U) (r : Renames U P) : Submodule ℂ (Common U) := Submodule.span ℂ ({z | ∃ (x : X) (t : ℝ) (d : Common U), z = set p (t • only x) d - d} ∪ {z | ∃ (g : G) (d : Common U), z = rename r g d - d})

theorem bounded (p : Places U) (r : Renames U P) {z : Common U} (hz : z ∈ changes p r) : ∃ C, ∀ T : ℝ, 0 < T → ‖(T : ℂ) • means p T Finset.univ.toList (even P z)‖ ≤ C := by
  refine Submodule.span_induction (p := fun (z : Common U) _ => ∃ C, ∀ T : ℝ, 0 < T → ‖(T : ℂ) • means p T Finset.univ.toList (even P z)‖ ≤ C) ?_ ⟨0, fun T _ => by simp⟩ ?_ ?_ hz
  · rintro _ (⟨x, t, d, rfl⟩ | ⟨h, d, rfl⟩)
    · refine ⟨2 * |t| * ‖(d : J)‖, fun T T0 => ?_⟩
      have e : means p T Finset.univ.toList (even P (set p (t • only x) d - d : Common U)) = (Fintype.card G : ℂ)⁻¹ • ∑ g, means p T Finset.univ.toList (along U (only (g • x)) t (P g d) - P g d) := by
        rw [even_at, map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        show means p T _ (P g (along U (only x) t d - d)) = _
        rw [map_sub, r.carry]
      rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos T0, ← le_div_iff₀' T0]
      refine even_le fun g => ?_
      have := means_change p T0 (x := g • x) t Finset.univ.toList (by simp) (P g d)
      rwa [(P g).norm_map] at this
    · refine ⟨0, fun T _ => ?_⟩
      have e : even P (rename r h d - d : Common U) = 0 := by
        rw [even_at]
        have : ∑ g, P g (rename r h d - d : Common U) = 0 := by
          show ∑ g, P g (P h d - d) = 0
          simp only [map_sub, ← r.mul]
          rw [Finset.sum_sub_distrib, sub_eq_zero]
          exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl
        rw [this, smul_zero]
      rw [e, map_zero, smul_zero, norm_zero]
  · rintro y z - - ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun T T0 => ?_⟩
    rw [show ((y + z : Common U) : J) = y + z from rfl, map_add, map_add, smul_add]
    exact (norm_add_le _ _).trans (add_le_add (hC T T0) (hC' T T0))
  · rintro c z - ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun T T0 => ?_⟩
    rw [show ((c • z : Common U) : J) = c • (z : J) from rfl, map_smul, map_smul, smul_comm, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC T T0) (norm_nonneg _)

/-- States on which the energy of every single place is as small as one likes, and which do not depend on the names of the places. -/
def Null (U : (X → ℝ) → J →ₗᵢ[ℂ] J) (P : G → J →ₗᵢ[ℂ] J) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y : J, ‖y‖ = 1 ∧ (∀ g, P g y = y) ∧ ∀ x, ∃ h : y ∈ Dom (along U (only x)), ‖gen (along U (only x)) ⟨y, h⟩‖ ≤ ε

/-- **The clocks do not change everything**, if there are such states. -/
theorem few (p : Places U) (r : Renames U P) (null : Null U P) : changes p r ≠ ⊤ := fun all => by
  let l : List X := Finset.univ.toList
  let k : ℝ := l.length
  have k0 : 0 ≤ k := Nat.cast_nonneg _
  let S := means p 1 l
  -- Otherwise the means over long times would be small, and evenly so.
  obtain ⟨C, C0, hC⟩ := evenly (g := fun T : ℝ => ((max T 1 : ℝ) : ℂ) • (means p (max T 1) l ∘L (even P ∘L S))) fun y => by
    obtain ⟨C, hC⟩ := bounded p r (z := ⟨_, means_common p 1 y⟩) (by rw [all]; trivial)
    exact ⟨C, fun T => hC _ (lt_max_of_lt_right one_pos)⟩
  let T := 2 * C + 2
  have T1 : 1 ≤ T := by show 1 ≤ 2 * C + 2; linarith
  have T0 : 0 < T := by linarith
  -- But a state that hardly moves is close to its mean.
  let ε := 1 / (4 * (k + 1) * T)
  have ε0 : 0 < ε := by positivity
  have q : k * (ε * T) ≤ 1 / 4 := by
    show k * (1 / (4 * (k + 1) * T) * T) ≤ 1 / 4
    rw [show k * (1 / (4 * (k + 1) * T) * T) = k / (4 * (k + 1)) by field_simp, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have q1 : k * (ε * 1) ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left T1 ε0.le) k0).trans q
  obtain ⟨y, y1, same, small⟩ := null ε ε0
  have near : ∀ {s : ℝ}, 0 < s → ‖means p s l y - y‖ ≤ k * (ε * s) := fun {s} s0 => means_near p s0 (fun x => by
    obtain ⟨h, hs⟩ := small x
    exact mean_slow (p.motion (only x)) ⟨y, h⟩ ε0.le hs s0) l
  have a : ‖even P (S y) - y‖ ≤ 1 / 4 := by
    rw [show even P (S y) - y = even P (S y - y) by rw [map_sub, even_same same], even_at]
    refine even_le fun g => ?_
    rw [(P g).norm_map]; exact (near one_pos).trans q1
  have b : ‖means p T l (even P (S y)) - y‖ ≤ 1 / 2 := by
    rw [show means p T l (even P (S y)) - y = means p T l (even P (S y) - y) + (means p T l y - y) by rw [map_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    linarith [(means_norm p T0 l _).trans a, (near T0).trans q]
  have c := hC T y
  rw [y1, mul_one, max_eq_left T1] at c
  have d : ‖(T : ℂ) • means p T l (even P (S y))‖ ≤ C := c
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos T0] at d
  have e : 1 / 2 ≤ ‖means p T l (even P (S y))‖ := by
    have := norm_sub_norm_le y (means p T l (even P (S y)))
    rw [y1, norm_sub_rev] at this; linarith
  have : T * (1 / 2) ≤ C := (mul_le_mul_of_nonneg_left e T0.le).trans d
  have : T = 2 * C + 2 := rfl
  linarith

/-- **`ψ` obeys the constraint at every place**, and it does not depend on the names of the places. -/
structure Obeys (p : Places U) (r : Renames U P) (ψ : Common U →ₗ[ℂ] ℂ) : Prop where
  some : ψ ≠ 0
  still : ∀ a d, ψ (set p a d) = ψ d
  named : ∀ g d, ψ (rename r g d) = ψ d

/-- **One state obeys all constraints.** Let there be states on which the energy of every single place is as small as one likes. Then there is a state of the universe that no clock at any place changes. -/
theorem exists_state (p : Places U) (r : Renames U P) (null : Null U P) : ∃ ψ, Obeys p r ψ := by
  obtain ⟨ψ, ψ0, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr (few p r null))
  have one : ∀ (x : X) (t : ℝ) (d : Common U), ψ (set p (t • only x) d) = ψ d := fun x t d => by
    rw [← sub_eq_zero, ← map_sub]; exact le (Submodule.subset_span (Or.inl ⟨x, t, d, rfl⟩))
  refine ⟨ψ, ψ0, fun a d => ?_, fun g d => by rw [← sub_eq_zero, ← map_sub]; exact le (Submodule.subset_span (Or.inr ⟨g, d, rfl⟩))⟩
  have part : ∀ F : Finset X, ∀ d : Common U, ψ (set p (∑ x ∈ F, a x • only x) d) = ψ d := fun F => by
    induction F using Finset.induction_on with
    | empty => exact fun d => congrArg ψ (Subtype.ext (by show U (∑ x ∈ ∅, a x • only x) (d : J) = d; rw [Finset.sum_empty, p.none]))
    | insert x F hx ih =>
      intro d
      rw [← ih d, ← one x (a x) (set p (∑ x ∈ F, a x • only x) d)]
      refine congrArg ψ (Subtype.ext ?_)
      show U (∑ x ∈ insert x F, a x • only x) (d : J) = U (a x • only x) (U (∑ x ∈ F, a x • only x) (d : J))
      rw [Finset.sum_insert hx, p.add]
  have := part Finset.univ d
  rwa [show ∑ x, a x • only x = a from funext fun z => by simp [only, Pi.single_apply]] at this

/-- The energy for clocks that run at the rates `N`. -/
noncomputable def energy (p : Places U) (N : X → ℝ) : Common U →ₗ[ℂ] J := gen (along U N) ∘ₗ Submodule.inclusion fun _ h => runs p N h

omit [CompleteSpace J] [Fintype G] in
/-- **For clocks that run at any rates this is a universe.** -/
theorem world (p : Places U) {r : Renames U P} {ψ : Common U →ₗ[ℂ] ℂ} (o : Obeys p r ψ) (N : X → ℝ) : World (along U N) (Common U).subtypeₗᵢ (fun t => set p (t • N)) (energy p N) ψ where
  none := (p.motion N).none
  add := (p.motion N).add
  cont := (p.motion N).cont
  energy d := hasDerivAt_gen (⟨d, runs p N d.2⟩ : Dom (along U N))
  stays _ _ := rfl
  still _ d := o.still _ d

omit [Fintype G] in
/-- A state of finite length that obeys all constraints is one on which the energies of all places are defined. -/
theorem fine (p : Places U) {r : Renames U P} {ψ : Common U →ₗ[ℂ] ℂ} (o : Obeys p r ψ) : Decided.State ψ := by
  have dense := common_dense p
  by_cases c : Continuous ψ
  · right
    obtain ⟨Ψ, h⟩ := named (ι := (Common U).subtypeₗᵢ) dense c
    have fix : ∀ a, U a Ψ = Ψ := fun a => by
      refine ext_inner_right ℂ fun y => dense.induction_on (p := fun y => ⟪U a Ψ, y⟫_ℂ = ⟪Ψ, y⟫_ℂ) y (isClosed_eq (by fun_prop) (by fun_prop)) fun d => ?_
      have e : (d : J) = U a (set p (-a) d : Common U) := by
        show (d : J) = U a (U (-a) d)
        rw [← p.add, add_neg_cancel, p.none]
      show ⟪U a Ψ, (d : J)⟫_ℂ = _
      rw [e, (U a).inner_map_map]
      exact (h (set p (-a) d)).trans ((o.still _ d).trans (h d).symm)
    refine ⟨⟨Ψ, mem_common.mpr fun x => (differentiableAt_const Ψ).congr_of_eventuallyEq (Eventually.of_forall fun t => fix _)⟩, fun z => o.some (LinearMap.ext fun d => ?_), LinearMap.ext fun d => (h d).symm⟩
    have : Ψ = 0 := congrArg Subtype.val z
    rw [← h, this, inner_zero_left]; rfl
  · exact Or.inl c

omit [Fintype G] in
/-- **Time at every place.** Take any finite number of ways `N b` to let the clocks of the places run, for each of which some state never comes back. Let the state of the universe obey the constraints of all places. Then almost all questions tell time and law for ever in all of these ways at once, and any two of them share one time in each. -/
theorem time (p : Places U) {r : Renames U P} {ψ : Common U →ₗ[ℂ] ℂ} (o : Obeys p r ψ) {B : Type*} [Fintype B] {N : B → X → ℝ} (away : ∀ b, ∃ d : Common U, Away (along U (N b)) (Common U).subtypeₗᵢ d) {S : Type*} [Fintype S] (k : S → ℕ) :
    Chance.Sure {q : ∀ s, Fin (k s + 2) → Common U | ∀ b, (∀ s, Tells (along U (N b)) (Common U).subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime (along U (N b)) (Common U).subtypeₗᵢ (q s) (q s')} :=
  Chance.several (fun b => world p o (N b)) (common_dense p) (fun _ => fine p o) away k

end state

#print axioms runs
#print axioms common_dense
#print axioms few
#print axioms exists_state
#print axioms time
end Eachplace
