import Returns
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Inverse

/- A gauge orbit of projections does not by itself give a physical observable.
   Instead evaluate the transported tests against the map to physical states.
   All the maps below refer to a single clock question, with a fixed origin. -/
noncomputable section
namespace Relational
open Carried Lawful Typical Untold Filter
open scoped InnerProductSpace Topology

variable {J K S : Type*}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {V : ℝ → J →ₗᵢ[ℂ] J} {E : ℝ → J →ₗ[ℂ] J}
  {D : Submodule ℂ J} {η : D →ₗ[ℂ] K}

/-- A map to physical states identifies representatives related by the energy motion. -/
def Reduces (V : ℝ → J →ₗᵢ[ℂ] J) {D : Submodule ℂ J} (η : D →ₗ[ℂ] K) : Prop :=
  ∀ s (d : D), ∃ hd : V s (d : J) ∈ D, η ⟨_, hd⟩ = η d

/-- **No moving bare projection descends as a moving observable.**
    If the projections descend at all, their actions coincide on all represented states. -/
theorem frozen (m : Moves E V) (r : Reduces V η) (F : ℝ → K → K)
    (descends : ∀ t (d : D), ∃ hd : E t (d : J) ∈ D, η ⟨_, hd⟩ = F t (η d))
    (s t : ℝ) (d : D) : F s (η d) = F t (η d) := by
  obtain ⟨hd, ed⟩ := r (t - s) d
  obtain ⟨hs, es⟩ := descends s d
  obtain ⟨ht, et⟩ := descends t ⟨_, hd⟩
  obtain ⟨hz, ez⟩ := r (t - s) ⟨_, hs⟩
  rw [ed] at et
  rw [← es, ← et, ← ez]
  exact congrArg η (Subtype.ext (by
    show V (t - s) (E s (d : J)) = E t (V (t - s) (d : J))
    rw [m.shift, add_sub_cancel]))

/-- The horizontal rule, lifted to the domain where the physical states are defined. -/
structure Frame (E : ℝ → J →ₗ[ℂ] J) (D : Submodule ℂ J) (S : Type*)
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] where
  P : ℝ → S →ₗᵢ[ℂ] J
  rule : Rule E Set.univ P
  p : ℝ → S →ₗ[ℂ] D
  lift : ∀ t v, (p t v : J) = P t v

/-- A test compares the same direction of the rest at each reading. Two frames
    carrying the same test once carry it identically for the entire history. -/
theorem Frame.same {S' : Type*} [NormedAddCommGroup S'] [InnerProductSpace ℂ S']
    (f : Frame E D S) (g : Frame E D S') (q : Asks E)
    {u : S} {v : S'} {s : ℝ} (same : f.p s u = g.p s v) (t : ℝ) :
    f.p t u = g.p t v := by
  obtain ⟨_, a⟩ := f.rule.rate u (Set.mem_univ _)
  apply Subtype.ext
  rw [f.lift, g.lift]
  exact g.rule.meets q a (s := s) (u := v) (by
    rw [← f.lift, ← g.lift, same]) t

variable [FiniteDimensional ℂ S]

/-- The physical vector tested at a reading. The original map need not be bounded. -/
def amplitude (f : Frame E D S) (η : D →ₗ[ℂ] K) (t : ℝ) : S →L[ℂ] K :=
  (η ∘ₗ f.p t).toContinuousLinearMap

theorem amplitude_apply (f : Frame E D S) (η : D →ₗ[ℂ] K) (t : ℝ) (v : S) :
    amplitude f η t v = η (f.p t v) := rfl

/-- The motion seen after reduction is the inverse of the motion of the rest
    on test vectors. It need not act on the physical space as a symmetry. -/
theorem factor (f : Frame E D S) (q : Asks E) (m : Moves E V) (r : Reduces V η) :
    ∃ W : ℝ → S →ₗᵢ[ℂ] S, (∀ x, W 0 x = x) ∧ (∀ s t x, W (s + t) x = W s (W t x)) ∧
      ∀ t x, amplitude f η t x = amplitude f η 0 (W (-t) x) := by
  obtain ⟨W, hW, W0, Wa, -⟩ := Lawful.law q f.rule m
  refine ⟨W, W0, Wa, fun t v => ?_⟩
  obtain ⟨hd, e⟩ := r t (f.p 0 (W (-t) v))
  rw [amplitude_apply, amplitude_apply, ← e]
  exact congrArg η (Subtype.ext (by
    show (f.p t v : J) = V t (f.p 0 (W (-t) v))
    rw [f.lift, f.lift, hW, ← Wa, add_neg_cancel, W0]))

/-- A bounded set of finite-dimensional unitaries controls the entire family
    of physical amplitudes in operator norm, even for infinite-dimensional K. -/
theorem precompact (f : Frame E D S) (q : Asks E) (m : Moves E V) (r : Reduces V η) :
    Returns.Back (amplitude f η) := by
  obtain ⟨W, -, -, hw⟩ := factor f q m r
  letI := FiniteDimensional.proper ℂ (S →L[ℂ] S)
  have b := Returns.bounded (φ := fun t => (W (-t)).toContinuousLinearMap)
    (C := 1) (fun t => (W (-t)).norm_toContinuousLinearMap_le)
  refine Returns.both b (Returns.const (0 : ℝ)) (C := ‖amplitude f η 0‖) fun s t => ?_
  rw [sub_self, norm_zero, add_zero]
  have e : amplitude f η t - amplitude f η s = amplitude f η 0 ∘L
      ((W (-t)).toContinuousLinearMap - (W (-s)).toContinuousLinearMap) := by
    ext x
    rw [ContinuousLinearMap.sub_apply, hw t, hw s, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, map_sub]
    rfl
  rw [e]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- **The full reduced readout cannot recover a global real time by the
    original metric criterion.** This concerns the amplitudes after reduction,
    even if the kinematic projections do recover such a time. -/
theorem no_global_fit (f : Frame E D S) (q : Asks E) (m : Moves E V) (r : Reduces V η)
    {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) (κ : ℝ) (t' : R → ℝ) :
    ¬Pace.Fits (fun a b => ‖amplitude f η (t a) - amplitude f η (t b)‖) κ t' :=
  Returns.no_time (precompact f q m r) bij κ t'

/-- A genuine effect on physical states. The test direction is normalized,
    and the operator norm compensates for the non-isometric reduction.
    A vanishing test gives the zero effect. -/
def effect (A : S →L[ℂ] K) (v : S) : K →L[ℂ] K :=
  ((((‖A‖ * ‖v‖) ^ 2)⁻¹ : ℝ) : ℂ) • swap (A v) (A v)

omit [FiniteDimensional ℂ S] in
/-- On a state vector the effect has a real nonnegative expectation. -/
theorem effect_born (A : S →L[ℂ] K) (v : S) (x : K) :
    ⟪x, effect A v x⟫_ℂ = ((‖⟪x, A v⟫_ℂ‖ ^ 2 / (‖A‖ * ‖v‖) ^ 2 : ℝ) : ℂ) := by
  rw [effect, ContinuousLinearMap.smul_apply, swap_apply, inner_smul_right, inner_smul_right,
    ← inner_conj_symm x (A v), Complex.mul_conj, Complex.norm_conj,
    Complex.normSq_eq_norm_sq, div_eq_inv_mul, Complex.ofReal_mul]

omit [FiniteDimensional ℂ S] in
theorem effect_bound (A : S →L[ℂ] K) (v : S) (x : K) :
    0 ≤ (⟪x, effect A v x⟫_ℂ).re ∧ (⟪x, effect A v x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
  rw [effect_born, Complex.ofReal_re]
  refine ⟨by positivity, ?_⟩
  by_cases z : ‖A‖ * ‖v‖ = 0
  · simp [z]
  rw [div_le_iff₀ (sq_pos_of_ne_zero z), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _))) _

/-- The effect preserves the physical subspace before taking its closure. -/
theorem effect_range (f : Frame E D S) (η : D →ₗ[ℂ] K) (t : ℝ) (v : S) (x : K) :
    effect (amplitude f η t) v x ∈ LinearMap.range η := by
  rw [effect, ContinuousLinearMap.smul_apply, swap_apply]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨f.p t v, rfl⟩)

/-- The raw probability divides by the squared norm of the physical state. -/
def born (A : S →L[ℂ] K) (v : S) (x : K) : ℝ :=
  (⟪x, effect A v x⟫_ℂ).re / ‖x‖ ^ 2

omit [FiniteDimensional ℂ S] in
/-- Hence the physical prediction ignores all nonzero rescalings. In particular
    the modular multiplier does not affect a normalized prediction. -/
theorem born_scale (A : S →L[ℂ] K) (v : S) (x : K) {z : ℂ} (hz : z ≠ 0) :
    born A v (z • x) = born A v x := by
  simp only [born, effect_born, Complex.ofReal_re]
  simp only [inner_smul_left, norm_mul, Complex.norm_conj, norm_smul, mul_pow]
  rw [mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]

omit [FiniteDimensional ℂ S] in
theorem born_calibration (A : S →L[ℂ] K) (v : S) (x : K) {z : ℂ} (hz : z ≠ 0) :
    born (z • A) v x = born A v x := by
  simp only [born, effect_born, Complex.ofReal_re, ContinuousLinearMap.smul_apply,
    inner_smul_right, norm_mul, norm_smul, mul_pow]
  rw [mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]

/-- Born probability on the rest, conditional on a successful reduction.
    The zero input is assigned zero and is excluded when conditioning. -/
def ray (u v : S) : ℝ := ‖⟪u, v⟫_ℂ‖ ^ 2 / (‖u‖ * ‖v‖) ^ 2

omit [FiniteDimensional ℂ S] in
theorem ray_same {v : S} (hv : v ≠ 0) : ray v v = 1 := by
  have h : ‖⟪v, v⟫_ℂ‖ = ‖v‖ * ‖v‖ := (norm_inner_eq_norm_iff hv hv).mpr
    ⟨1, one_ne_zero, by rw [one_smul]⟩
  rw [ray, h, div_self (pow_ne_zero _ (mul_ne_zero (norm_ne_zero_iff.mpr hv)
    (norm_ne_zero_iff.mpr hv)))]

omit [FiniteDimensional ℂ S] in
theorem ray_lt {u v : S} (hu : u ≠ 0) (hv : v ≠ 0)
    (apart : ¬ ∃ z : ℂ, u = z • v) : ray u v < 1 := by
  have n : ‖⟪v, u⟫_ℂ‖ < ‖v‖ * ‖u‖ := lt_of_le_of_ne (norm_inner_le_norm v u) fun e => by
    obtain ⟨z, -, ez⟩ := (norm_inner_eq_norm_iff hv hu).mp e
    exact apart ⟨z, ez⟩
  rw [ray, norm_inner_symm, mul_comm, div_lt_one (by positivity)]
  exact pow_lt_pow_left₀ n (norm_nonneg _) (by decide)

variable [CompleteSpace K]
local instance : CompleteSpace S := FiniteDimensional.complete ℂ S

/-- The response on a physical state, before normalization. -/
def response (A : S →L[ℂ] K) : K →L[ℂ] S := ContinuousLinearMap.adjoint A

theorem response_eval (A : S →L[ℂ] K) (x : K) (v : S) :
    ⟪response A x, v⟫_ℂ = ⟪x, A v⟫_ℂ := ContinuousLinearMap.adjoint_inner_left A v x

def success (A : S →L[ℂ] K) (x : K) : ℝ :=
  (‖response A x‖ ^ 2 / ‖A‖ ^ 2) / ‖x‖ ^ 2

/-- The residual outcome is failure. It is independent of the chosen orthonormal basis. -/
theorem normalization {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ S)
    (A : S →L[ℂ] K) (x : K) :
    (∑ i, born A (b i) x) = success A x ∧ success A x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · simp only [born, effect_born, Complex.ofReal_re, b.orthonormal.1, mul_one, ← response_eval,
      ← Finset.sum_div, b.sum_sq_norm_inner_left, success]
  · refine ⟨by unfold success; positivity, ?_⟩
    rw [success, div_div, ← mul_pow]
    apply div_le_one_of_le₀ _ (sq_nonneg _)
    have h := (response A).le_opNorm x
    rw [show ‖response A‖ = ‖A‖ from ContinuousLinearMap.adjoint.norm_map _] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h _

/-- The conditional probabilities really are ratios of probabilities of physical effects. -/
theorem conditioning (A : S →L[ℂ] K) (v : S) (x : K) (hx : response A x ≠ 0) :
    born A v x = ray (response A x) v * success A x := by
  rw [born, effect_born, Complex.ofReal_re, ← response_eval, ray, success, mul_pow, mul_pow,
    ← mul_div_assoc, div_mul_div_comm]
  have p := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  congr 1
  rw [mul_assoc (‖response A x‖ ^ 2), mul_comm (‖v‖ ^ 2) (‖A‖ ^ 2),
    mul_comm (‖response A x‖ ^ 2), mul_div_mul_right _ _ p]

theorem response_motion (f : Frame E D S) (q : Asks E) (m : Moves E V) (r : Reduces V η) :
    ∃ W : ℝ → S →ₗᵢ[ℂ] S, (∀ x, W 0 x = x) ∧ (∀ s t x, W (s + t) x = W s (W t x)) ∧
      ∀ t x, response (amplitude f η t) x = W t (response (amplitude f η 0) x) := by
  obtain ⟨W, W0, Wa, hw⟩ := factor f q m r
  refine ⟨W, W0, Wa, fun t x => ext_inner_right ℂ fun v => ?_⟩
  rw [response_eval, hw, ← response_eval,
    ← (W t).inner_map_map (response (amplitude f η 0) x) (W (-t) v),
    ← Wa, add_neg_cancel, W0]

theorem amplitude_norm (f : Frame E D S) (q : Asks E) (m : Moves E V) (r : Reduces V η)
    (t : ℝ) : ‖amplitude f η t‖ = ‖amplitude f η 0‖ := by
    obtain ⟨W, -, -, hw⟩ := response_motion f q m r
    rw [← ContinuousLinearMap.adjoint.norm_map (amplitude f η t),
      ← ContinuousLinearMap.adjoint.norm_map (amplitude f η 0)]
    change ‖response (amplitude f η t)‖ = ‖response (amplitude f η 0)‖
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      rw [hw, LinearIsometry.norm_map]
      exact ContinuousLinearMap.le_opNorm _ _
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      rw [← (W t).norm_map, ← hw]
      exact ContinuousLinearMap.le_opNorm _ _

theorem success_constant (f : Frame E D S) (q : Asks E) (m : Moves E V) (r : Reduces V η)
    (t : ℝ) (x : K) : success (amplitude f η t) x = success (amplitude f η 0) x := by
  obtain ⟨W, -, -, hw⟩ := response_motion f q m r
  rw [success, success, hw, LinearIsometry.norm_map, amplitude_norm f q m r]

/-- A fixed rest test supplies an operator family on the physical space.
    It too has a totally bounded image. -/
theorem effect_back (f : Frame E D S) (q : Asks E) (m : Moves E V) (r : Reduces V η)
    (v : S) : Returns.Back (fun t => effect (amplitude f η t) v) := by
  let A := amplitude f η
  let c : ℂ := ((((‖A 0‖ * ‖v‖) ^ 2)⁻¹ : ℝ) : ℂ)
  have n : ∀ t, ‖A t‖ = ‖A 0‖ := amplitude_norm f q m r
  have b : ∀ t, ‖A t v‖ ≤ ‖A 0‖ * ‖v‖ := fun t => by
    simpa only [n t] using (A t).le_opNorm v
  have e : ∀ t, effect (A t) v = c • swap (A t v) (A t v) := fun t => by
    rw [effect, n]
  have bound (x y : K) : ‖swap x y‖ ≤ ‖x‖ * ‖y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [swap_apply, norm_smul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
  refine Returns.both (precompact f q m r) (Returns.const (0 : ℝ))
    (C := ‖c‖ * (2 * ‖A 0‖ * ‖v‖ ^ 2)) fun s t => ?_
  change ‖effect (A t) v - effect (A s) v‖ ≤ _ * (‖A t - A s‖ + ‖(0 : ℝ) - 0‖)
  rw [e, e, ← smul_sub, norm_smul, sub_self, norm_zero, add_zero, mul_assoc ‖c‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have z : swap (A t v) (A t v) - swap (A s v) (A s v) =
      swap ((A t - A s) v) (A t v) + swap (A s v) ((A t - A s) v) := by
    ext x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      swap_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [z]
  refine (norm_add_le _ _).trans ((add_le_add (bound _ _) (bound _ _)).trans ?_)
  refine (add_le_add (mul_le_mul ((A t - A s).le_opNorm v) (b t) (norm_nonneg _) (by positivity))
    (mul_le_mul (b s) ((A t - A s).le_opNorm v) (norm_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem effect_no_global_fit (f : Frame E D S) (q : Asks E) (m : Moves E V) (r : Reduces V η)
    (v : S) {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) (κ : ℝ) (t' : R → ℝ) :
    ¬Pace.Fits (fun a b =>
      ‖effect (amplitude f η (t a)) v - effect (amplitude f η (t b)) v‖) κ t' :=
  Returns.no_time (effect_back f q m r v) bij κ t'

section separation
omit [FiniteDimensional ℂ S]

/-- Projecting onto the instantaneous ray removes the arbitrary phase. -/
private theorem ray_moved (φ : ℝ → S) (W : ℝ → S →ₗᵢ[ℂ] S)
    (W0 : ∀ x, W 0 x = x) (Wa : ∀ s t x, W (s + t) x = W s (W t x))
    (h : ∀ t, φ t = W t (φ 0)) (x y : ℝ) :
    ‖swap (φ x) (φ x) - swap (φ y) (φ y)‖ =
      ‖swap (φ (x - y)) (φ (x - y)) - swap (φ 0) (φ 0)‖ := by
  let B := fun s => swap (φ s) (φ s)
  have e : ∀ s t u, B (s + t) (W s u) = W s (B t u) := fun s t u => by
    have adj : φ (s + t) = W s (φ t) := by rw [h (s+t), Wa, ← h t]
    rw [show B (s+t) = swap (φ (s+t)) (φ (s+t)) from rfl, adj, swap_apply,
      LinearIsometry.inner_map_map, show B t = swap (φ t) (φ t) from rfl, swap_apply, map_smul]
  have eq : ∀ u, (B x - B y) (W y u) = W y ((B (x - y) - B 0) u) := fun u => by
    simp only [ContinuousLinearMap.sub_apply, map_sub, ← e, add_sub_cancel, add_zero]
  change ‖B x - B y‖ = ‖B (x - y) - B 0‖
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    have := (B (x-y) - B 0).le_opNorm (W (-y) u)
    rw [← (W y).norm_map ((B (x-y) - B 0) _), ← eq, ← Wa, add_neg_cancel, W0,
      LinearIsometry.norm_map] at this
    exact this
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    simpa only [eq, LinearIsometry.norm_map] using (B x - B y).le_opNorm (W y u)

private theorem ray_eq_swap {u v : S} (hv : v ≠ 0) (n : ‖u‖ = ‖v‖)
    (e : ∃ z : ℂ, u = z • v) : swap u u = swap v v := by
  obtain ⟨z, rfl⟩ := e
  rw [norm_smul] at n
  have nz : ‖z‖ = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (n.trans (one_mul _).symm)
  ext x
  rw [swap_apply, swap_apply, inner_smul_left, smul_smul, mul_comm _ z,
    ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, nz]
  simp

/-- A nonconstant Schrödinger ray separates every sufficiently small nonzero
    displacement by one fixed test, the ray occupied at the origin. -/
theorem local_separation (φ : ℝ → S) (W : ℝ → S →ₗᵢ[ℂ] S)
    (W0 : ∀ x, W 0 x = x) (Wa : ∀ s t x, W (s + t) x = W s (W t x))
    (h : ∀ t, φ t = W t (φ 0)) {u : S} (d : HasDerivAt φ u 0)
    (change : ¬ ∃ z : ℝ → ℂ, ∀ t, φ t = z t • φ 0) :
    φ 0 ≠ 0 ∧ ray (φ 0) (φ 0) = 1 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ), ray (φ t) (φ 0) < 1 := by
  have pos : φ 0 ≠ 0 := fun zero => change ⟨fun _ => 0, fun t => by rw [h t, zero, map_zero, zero_smul]⟩
  have n : ∀ t, ‖φ t‖ = ‖φ 0‖ := fun t => by rw [h t, LinearIsometry.norm_map]
  have nz : ∀ t, φ t ≠ 0 := fun t => norm_ne_zero_iff.mp ((n t).trans_ne (norm_ne_zero_iff.mpr pos))
  have dd := Untold.swapped d
  have moving : swap (φ 0) u + swap u (φ 0) ≠ 0 := fun zero => by
    rw [zero] at dd
    have e := Untold.still (ray_moved φ W W0 Wa h) dd
    refine change ⟨fun t => (⟪φ t, φ t⟫_ℂ)⁻¹ * ⟪φ 0, φ t⟫_ℂ, fun t => ?_⟩
    have eq := congrArg (fun T : S →L[ℂ] S => T (φ t)) (e t)
    beta_reduce at eq ⊢
    rw [swap_apply, swap_apply] at eq
    rw [mul_smul, ← eq, inv_smul_smul₀ (inner_self_ne_zero.mpr (nz t))]
  refine ⟨pos, ray_same pos, ?_⟩
  filter_upwards [dd.eventually_ne (c := swap (φ 0) (φ 0)) moving] with t ht
  exact ray_lt (nz t) pos fun e => ht (ray_eq_swap pos (n t) e)

end separation

#print axioms frozen
#print axioms Frame.same
#print axioms factor
#print axioms no_global_fit
#print axioms effect_bound
#print axioms effect_range
#print axioms born_scale
#print axioms born_calibration
#print axioms normalization
#print axioms conditioning
#print axioms success_constant
#print axioms effect_no_global_fit
#print axioms local_separation

end Relational
