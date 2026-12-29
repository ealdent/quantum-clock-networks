import Relational
import Lengths

/- Consequences for the actual constraints and questions in the study. -/
noncomputable section
namespace Relational
open Carried Typical Stretched Bare Generate Lawful Filter
open scoped InnerProductSpace Topology

variable {J K S : Type*}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {U V : ℝ → J →ₗᵢ[ℂ] J} {E : ℝ → J →ₗ[ℂ] J}
  {D : Submodule ℂ J} {η : D →ₗ[ℂ] K} {l : ℝ}

private theorem ray_close {a b : S} {ε : ℝ} (hε : 0 < ε) (hn : ‖a‖ = ‖b‖)
    (h : ‖a - b‖ ≤ ε / 2 * ‖b‖) (v : S) : |ray a v - ray b v| ≤ ε := by
  rw [ray, ray, hn, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (‖b‖ * ‖v‖)), sq_sub_sq,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine div_le_of_le_mul₀ (sq_nonneg _) hε.le ?_
  have d : |‖⟪a, v⟫_ℂ‖ - ‖⟪b, v⟫_ℂ‖| ≤ ε / 2 * ‖b‖ * ‖v‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have s : ‖⟪a, v⟫_ℂ‖ + ‖⟪b, v⟫_ℂ‖ ≤ ‖b‖ * ‖v‖ + ‖b‖ * ‖v‖ := by
    simpa only [hn] using add_le_add (norm_inner_le_norm (𝕜 := ℂ) a v)
      (norm_inner_le_norm (𝕜 := ℂ) b v)
  exact (mul_le_mul s d (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

/-- **Uniform recurrence.** One arbitrarily late displacement fools all these
    conditional tests at once, at every starting reading and in every physical
    state. It does not require a lower bound on the success probability. -/
theorem uniform_recurrence [FiniteDimensional ℂ S] [CompleteSpace K]
    (f : Frame E D S) (q : Asks E) (m : Moves E V) (r : Reduces V η)
    {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ τ > T, ∀ (u : ℝ) (x : K) (v : S),
      |ray (response (amplitude f η (u + τ)) x) v -
        ray (response (amplitude f η u) x) v| ≤ ε := by
  letI := FiniteDimensional.proper ℂ (S →L[ℂ] S)
  obtain ⟨W, -, Wa, hw⟩ := response_motion f q m r
  obtain ⟨F, hF⟩ := Returns.bounded (φ := fun t => (W t).toContinuousLinearMap)
    (C := 1) (fun t => (W t).norm_toContinuousLinearMap_le) (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := F.bddAbove
  let t := T + M + 1
  obtain ⟨s, hs, e⟩ := hF t
  refine ⟨t - s, by dsimp [t]; linarith [show s ≤ M from hM hs], fun u x v => ?_⟩
  let y := W (u - s) (response (amplitude f η 0) x)
  have a : response (amplitude f η (u + (t - s))) x = W t y := by
    rw [hw, show u + (t - s) = t + (u - s) by ring, Wa]
  have b : response (amplitude f η u) x = W s y := by
    dsimp only [y]
    rw [hw u, ← Wa, add_sub_cancel]
  rw [a, b]
  refine ray_close hε (by rw [(W t).norm_map, (W s).norm_map]) ?_ v
  rw [LinearIsometry.norm_map]
  exact (((W t).toContinuousLinearMap - (W s).toContinuousLinearMap).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right e.le (norm_nonneg _))

/-- Turning the clock frame and lifting it to the dense test domain is unique
    on each vector. It requires no extension of the map η to the full space. -/
private def makeFrame (P : ℝ → S →ₗᵢ[ℂ] J) (rule : Rule E Set.univ P)
    (p : ℝ → S → D) (lp : ∀ t v, (p t v : J) = P t v) : Frame E D S where
  P := P
  rule := rule
  p t := { toFun := p t
           map_add' := fun u v => Subtype.ext (by
             change (p t (u + v) : J) = (p t u : J) + (p t v : J)
             rw [lp, lp, lp, map_add])
           map_smul' := fun z u => Subtype.ext (by
             change (p t (z • u) : J) = z • (p t u : J)
             rw [lp, lp, map_smul]) }
  lift := lp

private theorem success_pos [CompleteSpace K] [FiniteDimensional ℂ S] {A : S →L[ℂ] K}
    {x : K} (active : response A x ≠ 0) : 0 < success A x := by
  have nx : x ≠ 0 := fun z => active (by rw [z, map_zero])
  have nA : A ≠ 0 := fun z => active (by
    apply ext_inner_right ℂ
    intro v
    rw [response_eval, z, ContinuousLinearMap.zero_apply, inner_zero_right, inner_zero_left])
  unfold success
  positivity

section clocks
variable [CompleteSpace K] {k : ℕ}

def functional (η : D →ₗ[ℂ] K) (x : K) : D →ₗ[ℂ] ℂ := (innerSL ℂ x).toLinearMap ∘ₗ η

/-- What it means here for a physical observer to detect a change.
    The response succeeds with one positive probability at all readings,
    and one fixed test distinguishes the origin from every nearby reading.
    The input state x may have any nonzero norm. -/
def Detected (V : ℝ → J →ₗᵢ[ℂ] J) (η : D →ₗ[ℂ] K) (x : K) (c : Fin k → D) : Prop :=
  Tells V D.subtypeₗᵢ (functional η x) c ∧
  ∃ (f : Frame (ask V D.subtypeₗᵢ c) D (Yes c)) (v : Yes c),
    (∀ u, f.p 0 u = u) ∧ v ≠ 0 ∧
    0 < success (amplitude f η 0) x ∧
    (∀ t, success (amplitude f η t) x = success (amplitude f η 0) x) ∧
    born (amplitude f η 0) v x = success (amplitude f η 0) x ∧
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), born (amplitude f η t) v x < born (amplitude f η 0) v x) ∧
    (∀ ε > 0, ∀ T : ℝ, ∃ τ > T, ∀ (s : ℝ) (y : K) (w : Yes c),
      |ray (response (amplitude f η (s + τ)) y) w -
        ray (response (amplitude f η s) y) w| ≤ ε)

set_option maxHeartbeats 450000 in
/-- Every telling question for a represented physical state gives a
    conditional probability on physical states with strict local contrast. -/
theorem detect (m : Motion V) (dom : D ≤ Dom V) (r : Reduces V η)
    {x : K} {c : Fin k → D} (h : Tells V D.subtypeₗᵢ (functional η x) c) :
    Detected V η x c := by
  have w : World V D.subtypeₗᵢ (fun t d => ⟨V t (d : J), (r t d).choose⟩)
      (gen V ∘ₗ Submodule.inclusion dom) (functional η x) :=
    { none := m.none, add := m.add, cont := m.cont
      energy := fun d => hasDerivAt_gen (Submodule.inclusion dom d)
      stays := fun _ _ => rfl
      still := fun t d => by
        change ⟪x, η ⟨V t (d : J), (r t d).choose⟩⟫_ℂ = ⟪x, η d⟫_ℂ
        rw [(r t d).choose_spec] }
  have q := Bare.asks w c
  have mov := Bare.moves w c
  obtain ⟨-, P, H, φ, p, rule, start, -, rep, deriv, changes⟩ := h.1
  let f := makeFrame P rule p fun t v => (rep t v).1
  let A := amplitude f η
  have equal : ∀ t, response (A t) x = φ t := fun t =>
    ext_inner_right ℂ fun v => by rw [response_eval]; exact (rep t v).2.symm
  obtain ⟨W, W0, Wa, hw⟩ := response_motion f q mov r
  have rot : ∀ t, φ t = W t (φ 0) := fun t => by rw [← equal t, ← equal 0]; exact hw t x
  obtain ⟨ne, self, localTest⟩ := local_separation φ W W0 Wa rot (deriv 0) changes
  have active : ∀ t, response (A t) x ≠ 0 := fun t => by
    rw [equal, rot]
    exact (W t).injective.ne_iff' (map_zero _) |>.mpr ne
  have positive := success_pos (active 0)
  have law : ∀ t, born (A t) (φ 0) x = ray (φ t) (φ 0) * success (A 0) x := fun t => by
    rw [conditioning _ _ _ (active t), equal, show success (A t) x = success (A 0) x from
      success_constant f q mov r t x]
  refine ⟨h, f, φ 0, fun u => Subtype.ext ((rep 0 u).1.trans (start u)), ne, positive,
    fun t => success_constant f q mov r t x, by rw [law, self, one_mul],
    ?_, fun _ e T => uniform_recurrence f q mov r e T⟩
  filter_upwards [localTest] with t ht
  rw [law, law, self]
  exact mul_lt_mul_of_pos_right ht positive

end clocks

/-- A nontrivial modular multiplier admits arbitrarily small representatives
    of the same physical vector. No continuity of the reduction is presumed. -/
theorem small_representatives {η : D →ₗ[ℂ] J} (p : Lengths.Space U V l D η)
    (rate : l ≠ 0) (d : D) {ε : ℝ} (pos : 0 < ε) :
    ∃ e : D, η e = η d ∧ ‖e‖ < ε := by
  let t := (2 * (‖d‖ / ε)) / l
  let a := Real.exp (l * t / 2)
  have ha : 0 < a := Real.exp_pos _
  obtain ⟨hd, h⟩ := p.flow t d
  let u : D := ⟨U t (d : J), hd⟩
  refine ⟨(a : ℂ)⁻¹ • u, ?_, ?_⟩
  · rw [map_smul, show η u = (a : ℂ) • η d from h,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
  · have e : ‖u‖ = ‖d‖ := (U t).norm_map _
    rw [norm_smul, e, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      inv_mul_lt_iff₀ ha, mul_comm a, ← div_lt_iff₀' pos]
    have k : l * t / 2 = ‖d‖ / ε := by unfold t; rw [mul_div_cancel₀ _ rate]; ring
    unfold a
    rw [k]
    linarith [Real.add_one_le_exp (‖d‖ / ε)]

theorem dense_kernel {η : D →ₗ[ℂ] J} (p : Lengths.Space U V l D η)
    (rate : l ≠ 0) : Dense (LinearMap.ker η : Set D) := fun d => by
  rw [Metric.mem_closure_iff]
  intro ε h
  obtain ⟨e, he, small⟩ := small_representatives p rate d h
  exact ⟨d - e, LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self]),
    by rwa [dist_eq_norm, sub_sub_cancel]⟩

private theorem contraction (q : Asks E) (t : ℝ) (x : J) : ‖E t x‖ ≤ ‖x‖ := by
  by_cases hz : E t x = 0
  · rw [hz, norm_zero]; exact norm_nonneg _
  have b := norm_inner_le_norm (𝕜 := ℂ) (E t x) x
  have e : ⟪E t x, x⟫_ℂ = ⟪E t x, E t x⟫_ℂ := by rw [← q.both, q.twice]
  rw [e, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at b
  exact le_of_mul_le_mul_left b (norm_pos_iff.mpr hz)

/-- Descending even a single bare reading means that representatives of the
    same physical vector always give the same physical answer. -/
def Descends (E : ℝ → J →ₗ[ℂ] J) (η : D →ₗ[ℂ] K) (t : ℝ) : Prop :=
  ∀ d e d' e' : D, η d = η e → E t d = d' → E t e = e' → η d' = η e'

/-- **Sharp descent obstruction.** Under a nontrivial modular constraint,
    a finite-rank bare projection descends precisely when all its affirmative
    vectors reduce to zero. No linearity of a putative descended map is needed. -/
theorem descends_iff [FiniteDimensional ℂ S] {η : D →ₗ[ℂ] J} (p : Lengths.Space U V l D η)
    (rate : l ≠ 0) (f : Frame E D S) (q : Asks E) (t : ℝ) :
    Descends E η t ↔ amplitude f η t = 0 := by
  let A := amplitude f η t
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun v => ?_
    change A v = 0
    by_contra n
    have positive := norm_pos_iff.mpr n
    have a0 : 0 < ‖A‖ := norm_pos_iff.mpr (fun z => n (by rw [z]; rfl))
    obtain ⟨e, he, small⟩ := small_representatives p rate (f.p t v) (div_pos positive a0)
    obtain ⟨u, hu⟩ := f.rule.onto t (E t e) (q.twice t e)
    have same : A u = A v := h e (f.p t v) (f.p t u) (f.p t v) he
      (by rw [f.lift, hu]) (by rw [f.lift, f.rule.on])
    have b : ‖u‖ ≤ ‖e‖ := by rw [← (f.P t).norm_map, hu]; exact contraction q t e
    rw [lt_div_iff₀' a0] at small
    exact small.not_ge (by rw [← same]; exact (A.le_opNorm u).trans (mul_le_mul_of_nonneg_left b a0.le))
  · intro zero
    have vanishes : ∀ d e : D, E t d = e → η e = 0 := fun d e he => by
      obtain ⟨v, hv⟩ := f.rule.onto t e (by rw [← he, q.twice])
      have same : e = f.p t v := Subtype.ext (by rw [f.lift, hv])
      rw [same, ← amplitude_apply, zero]; rfl
    exact fun d e d' e' _ a b => (vanishes d d' a).trans (vanishes e e' b).symm

/-- The raw probabilities are independent of both changes of representative. -/
theorem gauge_invariant {η : D →ₗ[ℂ] J} (p : Lengths.Space U V l D η)
    (A : S →L[ℂ] J) (v : S) (d : D) (t : ℝ) :
    (∃ hd : V t (d : J) ∈ D, born A v (η ⟨_, hd⟩) = born A v (η d)) ∧
    (∃ hd : U t (d : J) ∈ D, born A v (η ⟨_, hd⟩) = born A v (η d)) := by
  obtain ⟨hd, ed⟩ := p.energy t d
  obtain ⟨hu, eu⟩ := p.flow t d
  refine ⟨⟨hd, by rw [ed]⟩, ⟨hu, ?_⟩⟩
  rw [eu, born_scale _ _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

private theorem no_success [FiniteDimensional ℂ S] [CompleteSpace K] (x : K) :
    success (0 : S →L[ℂ] K) x = 0 := by simp [success]

/-- **One and the same question has local contrast but no direct descent.**
    Each nonzero represented state gives almost surely such questions. This
    is the same one-dimensional prevalence as in the earlier theorem. -/
theorem physical_clocks [CompleteSpace J] (h : Stretches U V l) (moves : ∃ a z, V a z ≠ z) :
    ∃ (D : Submodule ℂ J) (η : D →ₗ[ℂ] J), Lengths.Space U V l D η ∧
      ∀ x : J, x ∈ LinearMap.range η → x ≠ 0 → ∀ (B : Type) [Fintype B] (k : B → ℕ),
        Chance.Sure {c : ∀ b, Fin (k b + 2) → D |
          (∀ b, Detected V η x (c b) ∧ ∀ t, ¬Descends (ask V D.subtypeₗᵢ (c b)) η t) ∧
          ∀ b b', b ≠ b' → Jointly.OneTime V D.subtypeₗᵢ (c b) (c b')} := by
  obtain ⟨D, η, p, all⟩ := Lengths.solutions h moves
  refine ⟨D, η, p, fun x hx x0 B _ k => ?_⟩
  have active : ∃ d, ⟪x, η d⟫_ℂ ≠ 0 := by
    obtain ⟨d, hd⟩ := hx
    exact ⟨d, by rw [hd]; exact inner_self_ne_zero.mpr x0⟩
  have phys := p.physical x active
  refine (all _ phys B k).mono fun c hc => ⟨fun b => ?_, hc.2⟩
  have det := detect h.second p.energies p.energy (η := η) (x := x) (hc.1 b)
  refine ⟨det, fun t desc => ?_⟩
  obtain ⟨-, f, -, -, -, pos, const, -⟩ := det
  have w : World V D.subtypeₗᵢ (fun t d => ⟨V t (d : J), (phys.energy t d).choose⟩)
      (gen V ∘ₗ Submodule.inclusion p.energies) (functional η x) :=
    { none := h.second.none, add := h.second.add, cont := h.second.cont
      energy := fun d => hasDerivAt_gen (Submodule.inclusion p.energies d)
      stays := fun _ _ => rfl
      still := fun t d => (phys.energy t d).choose_spec }
  have z := (descends_iff p h.rate f (Bare.asks w (c b)) t).mp desc
  rw [← const t, z, no_success] at pos
  exact lt_irrefl _ pos

#print axioms uniform_recurrence
#print axioms detect
#print axioms dense_kernel
#print axioms descends_iff
#print axioms gauge_invariant
#print axioms physical_clocks
end Relational
