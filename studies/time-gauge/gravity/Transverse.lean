import Lengths
import Duration

/-!
# One energy constraint and every translation of flat space

For lapse `N(p) = exp(-k p)`, shifting by `x` scales the energy motion by
`exp(k x)`. Only one direction needs to dilate it. The other translations
commute with the energy motion. Their joint fixed subspace is decisive for
solutions bounded in the physical norm of `Lengths`. A phase on one of these
directions shows why a solution for one axis need not extend to the whole group.
-/

namespace Transverse
open Typical Bare Beats Filter Generate Solved Stretched MeasureTheory Zoom Lengths
open scoped InnerProductSpace Topology

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {U V : ℝ → J →ₗᵢ[ℂ] J}

section Norm

variable {D : Submodule ℂ J} {η : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ}

/-- A bound in the solution norm, which can vanish on nonzero test vectors. -/
def BoundedBy (η : D →ₗ[ℂ] J) (ψ : D →ₗ[ℂ] ℂ) : Prop :=
  ∃ C : ℝ, ∀ d, ‖ψ d‖ ≤ C * ‖η d‖

/-- The representing vector can be chosen in the completed physical space. -/
theorem represented [CompleteSpace J] (b : BoundedBy η ψ) :
    ∃ c ∈ (LinearMap.range η).topologicalClosure, ∀ d, ⟪c, η d⟫_ℂ = ψ d := by
  obtain ⟨C, hC⟩ := b
  have desc : ∀ a b, η a = η b → ψ a = ψ b := fun a b e => by
    have := hC (a - b)
    rw [map_sub, map_sub, e, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  obtain ⟨s, hs⟩ := η.rangeRestrict.exists_rightInverse_of_surjective η.range_rangeRestrict
  have sec : ∀ x : LinearMap.range η, η (s x) = x := fun x =>
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  let f := ψ ∘ₗ s
  have bd : ∀ x, ‖f x‖ ≤ C * ‖x‖ := fun x => by
    have := hC (s x)
    rw [sec] at this
    exact this
  let K := (LinearMap.range η).topologicalClosure
  have cl : IsClosed (K : Set J) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := cl.completeSpace_coe
  let i : LinearMap.range η →ₗᵢ[ℂ] K :=
    ⟨Submodule.inclusion (Submodule.le_topologicalClosure _), fun _ => rfl⟩
  have dense : DenseRange i := by
    have le : (LinearMap.range η : Set J) ⊆ (K : Set J) := Submodule.le_topologicalClosure _
    exact (denseRange_inclusion_iff le).mpr (Submodule.topologicalClosure_coe _).subset
  obtain ⟨c, hc⟩ := Solved.named (ψ := f) dense (f.mkContinuous C bd).continuous
  exact ⟨c, c.2, fun d => (hc (η.rangeRestrict d)).trans (desc _ _ (sec _))⟩

/-- A symmetry preserving the functional fixes its representing vector.
Equality on the range extends to its closure. -/
theorem fixes {c : J} (hc : c ∈ (LinearMap.range η).topologicalClosure)
    (W : J →ₗᵢ[ℂ] J) (h : ∀ d, ⟪c, W (η d)⟫_ℂ = ⟪c, η d⟫_ℂ) : W c = c := by
  have e : ⟪c, W c⟫_ℂ = ⟪c, c⟫_ℂ := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hc
    exact closure_minimal (s := (LinearMap.range η : Set J))
      (t := {y | ⟪c, W y⟫_ℂ = ⟪c, y⟫_ℂ}) (by rintro _ ⟨d, rfl⟩; exact h d)
      (isClosed_eq (by fun_prop) (by fun_prop)) hc
  have z : ‖c - W c‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, e, inner_self_eq_norm_sq, W.norm_map]; ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp z))).symm

end Norm

/-- A bounded intertwiner of the two motions acts on their solution limits.
This lets us solve in a closed sector without changing the original domain. -/
theorem transfer [CompleteSpace J] {A : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [CompleteSpace A] {P Q : ℝ → A →ₗᵢ[ℂ] A}
    (m : Motion V) (n : Motion Q) (F : A →L[ℂ] J)
    (u : ∀ t x, F (P t x) = U t (F x)) (v : ∀ s x, F (Q s x) = V s (F x))
    (d : Clear P n) :
    ∃ hd : F d ∈ Clear U m, left U m ⟨_, hd⟩ = F (left P n d) := by
  have l : ∀ x, lens m (F x) = F (lens n x) := fun x => by
    rw [lens_at, lens_at, ← v, ← map_sub, total_at, total_at]
    refine Eq.trans ?_ (F.intervalIntegral_comp_comm ((n.cont _).intervalIntegrable _ _))
    exact intervalIntegral.integral_congr fun s _ => (v s _).symm
  have e : ∀ r, glimpse U m r (F d) = F (glimpse P n r d) := fun r => by
    unfold glimpse; rw [← u, l, map_smul]
  have t : Tendsto (fun r => glimpse U m r (F d)) atBot (𝓝 (F (left P n d))) := by
    simp only [e]
    exact (F.continuous.tendsto _).comp (left_lim d)
  have h : F d ∈ Dom V := by
    refine ((F.restrictScalars ℝ).differentiableAt.comp (0 : ℝ)
      (mem_dom.mp d.2.1)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact (v s _).symm
  exact ⟨⟨h, _, t⟩, left_eq t⟩

/-- The lens discards the energy-fixed sector, including in the limit. -/
theorem rejects [CompleteSpace J] (m : Motion V) {c : J} (hc : ∀ s, V s c = c)
    (d : Clear U m) : ⟪c, left U m d⟫_ℂ = 0 := by
  have e : lens m c = 0 := by rw [lens_at, hc, sub_self, map_zero]
  have z : ∀ r, ⟪c, glimpse U m r d⟫_ℂ = 0 := fun r => by
    have := lens_turn m c (U r d)
    rw [hc, e, inner_zero_left, neg_zero] at this
    unfold glimpse; rw [inner_smul_right, this, mul_zero]
  have lim := (tendsto_const_nhds (x := c)).inner (𝕜 := ℂ) (left_lim d)
  simp only [z] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : E → J →ₗᵢ[ℂ] J} {k : E →ₗ[ℝ] ℝ} {v : E}

/-- Translation by the distance parameter `t` along one chosen vector. -/
def along (T : E → J →ₗᵢ[ℂ] J) (v : E) (t : ℝ) := T (t • v)

/-- The affine covariance law for translations and a single energy motion. -/
structure Shifts (T : E → J →ₗᵢ[ℂ] J) (V : ℝ → J →ₗᵢ[ℂ] J) (k : E →ₗ[ℝ] ℝ) : Prop where
  add : ∀ x y z, T (x + y) z = T x (T y z)
  line : ∀ x, Motion (along T x)
  energy : Motion V
  scale : ∀ x s z, T x (V s z) = V (Real.exp (k x) * s) (T x z)

/-- For the exponential lapse, affine covariance follows from covariance of
the energy constraints under every translation and the additive shift law. -/
theorem from_lapse {L : Set (E → ℝ)} {C : (E → ℝ) → ℝ → J →ₗᵢ[ℂ] J}
    (c : Everywhere.Constraints L C) (n : (fun p => Real.exp (-k p)) ∈ L)
    (a : ∀ x y z, T (x + y) z = T x (T y z))
    (f : ∀ x, Everywhere.Flow L C (fun t p => p + t • x) (fun _ _ => 1) (along T x)) :
    Shifts T (C (fun p => Real.exp (-k p))) k where
  add := a
  line x := (f x).motion
  energy := c.motion _ n
  scale x s z := by
    have h := (f x).carry _ n 1 s z
    have e : (fun p => (1 : ℝ) * Real.exp (-k (p + (-1 : ℝ) • x))) =
        fun p => Real.exp (k x) * Real.exp (-k p) := by
      ext p
      rw [one_mul, map_add, map_smul, smul_eq_mul, ← Real.exp_add]; congr 1; ring
    simp only [along, one_smul, e, c.faster _ n _ (Real.exp_pos _)] at h
    exact h

theorem Shifts.axis (p : Shifts T V k) (hv : k v = 1) :
    Stretches (along T v) V 1 where
  first := p.line v
  second := p.energy
  rate := one_ne_zero
  stretch t s z := by
    unfold along; rw [p.scale, map_smul, hv, smul_eq_mul, mul_one, one_mul]

/-- Vectors with zero momentum in every direction preserving the lapse. -/
def neutral (T : E → J →ₗᵢ[ℂ] J) (k : E →ₗ[ℝ] ℝ) : Submodule ℂ J where
  carrier := {z | ∀ x, k x = 0 → T x z = z}
  zero_mem' x _ := map_zero _
  add_mem' a b x hx := by rw [map_add, a x hx, b x hx]
  smul_mem' c _ a x hx := by rw [map_smul, a x hx]

theorem closed (T : E → J →ₗᵢ[ℂ] J) (k : E →ₗ[ℝ] ℝ) :
    IsClosed (neutral T k : Set J) := by
  refine isClosed_of_closure_subset fun z hz x hx => ?_
  exact closure_minimal (s := (neutral T k : Set J)) (t := {y | T x y = y})
    (fun _ hy => hy x hx) (isClosed_eq (T x).continuous continuous_id) hz

theorem Shifts.swap (p : Shifts T V k) {x : E} (e : k x = 0) (s : ℝ) (z : J) :
    T x (V s z) = V s (T x z) := by rw [p.scale, e, Real.exp_zero, one_mul]

theorem Shifts.commute (p : Shifts T V k) (x y : E) (z : J) :
    T x (T y z) = T y (T x z) := by rw [← p.add, add_comm, p.add]

/-- The energy constraint and all the translations. The transverse shifts
have multiplier one and the remaining direction has the factor of `Zoom`. -/
structure Joint (T : E → J →ₗᵢ[ℂ] J) (V : ℝ → J →ₗᵢ[ℂ] J) (k : E →ₗ[ℝ] ℝ)
    (D : Submodule ℂ J) (ψ : D →ₗ[ℂ] ℂ) : Prop where
  energies : D ≤ Dom V
  dense : Dense (D : Set J)
  some : ψ ≠ 0
  energy : ∀ s (d : D), ∃ hd : V s (d : J) ∈ D, ψ ⟨_, hd⟩ = ψ d
  shift : ∀ x (d : D), ∃ hd : T x (d : J) ∈ D,
    ψ ⟨_, hd⟩ = (Real.exp (k x / 2) : ℝ) * ψ d

variable [CompleteSpace J]

/-- A moving vector in the neutral sector yields a nonzero solution vector
in that same sector. The lift is into the original `Clear` domain. -/
theorem survives (p : Shifts T V k) (hv : k v = 1)
    (moves : ∃ z ∈ neutral T k, ∃ s, V s z ≠ z) :
    ∃ d : Clear (along T v) p.energy, left (along T v) p.energy d ∈ neutral T k ∧
      left (along T v) p.energy d ≠ 0 := by
  let K := neutral T k
  have : CompleteSpace K := (closed T k).completeSpace_coe
  have u : ∀ t, ∀ z ∈ K, along T v t z ∈ K := fun t z hz x e => by
    unfold along; rw [p.commute, hz x e]
  have w : ∀ s, ∀ z ∈ K, V s z ∈ K := fun s z hz x e => by
    rw [p.swap e, hz x e]
  let P := Duration.part (along T v) K u
  let Q := Duration.part V K w
  have h : Stretches P Q 1 :=
    ⟨Duration.part_motion (p.line v) u, Duration.part_motion p.energy w, one_ne_zero,
      fun t s z => Subtype.ext ((p.axis hv).stretch t s z)⟩
  obtain ⟨z, hz, s, hs⟩ := moves
  have moving : ∃ a y, Q a y ≠ y := ⟨s, ⟨z, hz⟩, fun e => hs (congrArg Subtype.val e)⟩
  obtain ⟨d, hd⟩ : ∃ d, left P h.second d ≠ 0 := by
    by_contra! all
    exact left_some h moving (LinearMap.ext all)
  obtain ⟨hy, he⟩ := transfer (U := along T v) p.energy h.second K.subtypeL
    (fun _ _ => rfl) (fun _ _ => rfl) d
  refine ⟨⟨_, hy⟩, ?_⟩
  rw [he]
  exact ⟨(left P h.second d).2, fun e => hd (Subtype.ext e)⟩

/-- A neutral vector gives precisely the required multiplier for every
translation. Decompose `x = (x - (k x) • v) + (k x) • v`. -/
theorem shifts_of_neutral (p : Shifts T V k) (hv : k v = 1) {c : J}
    (hc : c ∈ neutral T k) (x : E) (d : Clear (along T v) p.energy) :
    ∃ hd : T x (d : J) ∈ Clear (along T v) p.energy,
      ⟪c, left (along T v) p.energy ⟨_, hd⟩⟫_ℂ =
      (Real.exp (k x / 2) : ℝ) * ⟪c, left (along T v) p.energy d⟫_ℂ := by
  let y := x - k x • v
  have hy : k y = 0 := by
    unfold y; rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
  obtain ⟨ha, ea⟩ := left_flow (p.axis hv) (k x) d
  obtain ⟨hb, eb⟩ := left_comm (p.axis hv) (T y) (p.swap hy)
    (fun t z => p.commute y (t • v) z) ⟨_, ha⟩
  have e : T y (along T v (k x) (d : J)) = T x (d : J) := by
    unfold y along; rw [← p.add, sub_add_cancel]
  simp only [e] at hb eb
  refine ⟨hb, ?_⟩
  have keep : ∀ z, ⟪c, T y z⟫_ℂ = ⟪c, z⟫_ℂ := fun z => by
    have := (T y).inner_map_map c z
    rwa [hc y hy] at this
  rw [eb, keep, ea, inner_smul_right]

/-- A joint solution bounded in the original physical norm is represented
by a neutral, moving vector, even if the tests have been restricted. -/
theorem neutral_on (p : Shifts T V k) (hv : k v = 1)
    {B : Submodule ℂ J} (i : B ≤ Clear (along T v) p.energy)
    {ψ : B →ₗ[ℂ] ℂ} (q : Joint T V k B ψ)
    (b : BoundedBy (left (along T v) p.energy ∘ₗ Submodule.inclusion i) ψ) :
    let F := left (along T v) p.energy ∘ₗ Submodule.inclusion i
    ∃ c ∈ (LinearMap.range F).topologicalClosure,
      c ∈ neutral T k ∧ (∃ s, V s c ≠ c) ∧ ∀ d, ⟪c, F d⟫_ℂ = ψ d := by
  let F := left (along T v) p.energy ∘ₗ Submodule.inclusion i
  obtain ⟨c, hc, rep⟩ := represented b
  refine ⟨c, hc, ?_, ?_, rep⟩
  · intro x e
    refine fixes hc (T x) fun d => ?_
    obtain ⟨hd, inv⟩ := q.shift x d
    obtain ⟨_, he⟩ := left_comm (p.axis hv) (T x) (p.swap e)
      (fun t z => p.commute x (t • v) z) (Submodule.inclusion i d)
    have eq : F ⟨_, hd⟩ = T x (F d) := he
    show ⟪c, T x (F d)⟫_ℂ = ⟪c, F d⟫_ℂ
    rw [← eq]
    refine (rep _).trans ?_
    rw [inv, e, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul]
    exact (rep d).symm
  · by_contra! st
    exact q.some (LinearMap.ext fun d => (rep d).symm.trans
      (rejects p.energy st (Submodule.inclusion i d)))

/-- Classification on the original domain. -/
theorem neutral_of_joint (p : Shifts T V k) (hv : k v = 1)
    {ψ : Clear (along T v) p.energy →ₗ[ℂ] ℂ}
    (q : Joint T V k _ ψ) (b : BoundedBy (left (along T v) p.energy) ψ) :
    ∃ c ∈ (LinearMap.range (left (along T v) p.energy)).topologicalClosure,
      c ∈ neutral T k ∧ (∃ s, V s c ≠ c) ∧ ∀ d, ⟪c, left (along T v) p.energy d⟫_ℂ = ψ d :=
  neutral_on p hv le_rfl q b

/-- **Exact existence test.** One joint solution bounded in the physical
norm exists iff the energy motion acts nontrivially on the fixed space of
all transverse translations. No compactness of the group is needed. -/
theorem joint_iff (p : Shifts T V k) (hv : k v = 1) :
    (∃ ψ : Clear (along T v) p.energy →ₗ[ℂ] ℂ,
      Joint T V k _ ψ ∧ BoundedBy (left (along T v) p.energy) ψ) ↔
    ∃ z ∈ neutral T k, ∃ s, V s z ≠ z := by
  constructor
  · rintro ⟨ψ, q, b⟩
    obtain ⟨c, _, hc, hm, _⟩ := neutral_of_joint p hv q b
    exact ⟨c, hc, hm⟩
  · intro moves
    obtain ⟨d, hd, dn⟩ := survives p hv moves
    let η := left (along T v) p.energy
    let ψ := (innerSL ℂ (η d)).toLinearMap ∘ₗ η
    have h := p.axis hv
    refine ⟨ψ, ⟨fun _ hx => hx.1, nearly p.energy (clear_still h) (clear_change h), ?_,
      fun s y => ?_, shifts_of_neutral p hv hd⟩, ‖η d‖, fun y => norm_inner_le_norm _ _⟩
    · intro e
      exact dn (inner_self_eq_zero.mp (show ⟪η d, η d⟫_ℂ = 0 from LinearMap.congr_fun e d))
    · obtain ⟨hy, ey⟩ := left_move h s y
      exact ⟨hy, congrArg (inner ℂ (η d)) ey⟩

/-- On the same dense domain, the clock theorem applies to every joint
solution, whether or not it is bounded in the physical norm. -/
theorem clocks (p : Shifts T V k) (hv : k v = 1) (moves : ∃ s z, V s z ≠ z)
    {ψ : Clear (along T v) p.energy →ₗ[ℂ] ℂ} (q : Joint T V k _ ψ)
    {S : Type} [Fintype S] (n : S → ℕ) :
    Chance.Sure {a : ∀ i, Fin (n i + 2) → Clear (along T v) p.energy |
      (∀ i, Tells V (Clear (along T v) p.energy).subtypeₗᵢ ψ (a i)) ∧
      ∀ i j, i ≠ j → Jointly.OneTime V (Clear (along T v) p.energy).subtypeₗᵢ (a i) (a j)} := by
  have h := p.axis hv
  obtain ⟨s, z, hz⟩ := p.energy.moved moves
  have ne : (⟨V s (z : J) - z, clear_change h s z⟩ : Clear (along T v) p.energy) ≠ 0 :=
    fun e => hz (Subtype.ext (congrArg (fun d : Clear (along T v) p.energy => (d : J)) e))
  exact Zoom.tells p.energy q.energies q.dense (clear_still h)
    (Stretched.away h ne (a := s) (z := (z : J)) rfl) q.some q.energy n

/-! ### Does a change of axis affect the strong limit? -/

omit [CompleteSpace J] in
/-- A convergent isometric orbit can only converge to its starting
vector. A perturbation which tends to zero does not change this test. -/
theorem orbit_limit (m : Motion U) {f : ℝ → J}
    {c L : J} (lim : Tendsto f atBot (𝓝 c)) :
    Tendsto (fun r => U r (f r)) atBot (𝓝 L) ↔
      L = c ∧ ∀ t, U t c = c := by
  have diff : Tendsto (fun r => dist (U r (f r)) (U r c)) atBot (𝓝 0) := by
    simp only [LinearIsometry.dist_map]
    exact tendsto_iff_dist_tendsto_zero.mp lim
  rw [tendsto_iff_of_dist (f₂ := fun r => U r c) diff]
  constructor
  · intro h
    have fixed : ∀ t, U t c = c := fun t => by
      have move : Tendsto (fun r => U (r + t) c) atBot (𝓝 L) :=
        h.comp (tendsto_atBot_add_const_right _ t tendsto_id)
      have eq : Tendsto (fun _ : ℝ => dist (U t c) c) atBot (𝓝 0) := by
        simpa only [m.add, LinearIsometry.dist_map, dist_self] using move.dist h
      exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds eq)
    exact ⟨tendsto_nhds_unique h (by simp only [fixed]; exact tendsto_const_nhds), fixed⟩
  · rintro ⟨rfl, fixed⟩
    simp only [fixed]
    exact tendsto_const_nhds

/-- Tilting the axis by a transverse vector preserves the strong limit
exactly when that vector generates a symmetry fixing the solution.
When both limits exist they are equal. -/
theorem tilt (p : Shifts T V k) {x : E} (hx : k x = 0)
    (d : Clear (along T v) p.energy) (L : J) :
    Tendsto (fun r => glimpse (along T (x + v)) p.energy r d) atBot (𝓝 L) ↔
      L = left (along T v) p.energy d ∧ ∀ t : ℝ, T (t • x) L = L := by
  have eq : ∀ r : ℝ, glimpse (along T (x + v)) p.energy r d =
      along T x r (glimpse (along T v) p.energy r d) := fun r => by
    have e : k (r • x) = 0 := by rw [map_smul, hx, smul_zero]
    unfold glimpse along
    rw [smul_add, p.add, lens_comm _ _ (p.swap e), map_smul]
  simp only [eq]
  rw [orbit_limit (p.line x) (left_lim d)]
  apply and_congr_right
  intro h
  rw [h]
  rfl

/-- The choice of the normalized axis can be removed from the strong-limit
domain precisely in the neutral sector. -/
theorem all_axes (p : Shifts T V k) (hv : k v = 1) (d : Clear (along T v) p.energy) :
    (∀ w, k w = 1 → (d : J) ∈ Clear (along T w) p.energy) ↔
    left (along T v) p.energy d ∈ neutral T k := by
  constructor
  · intro all x hx
    obtain ⟨L, lim⟩ := (all (x + v) (by rw [map_add, hx, hv, zero_add])).2
    obtain ⟨hL, fixed⟩ := (tilt p hx d L).mp lim
    simpa only [one_smul, hL] using fixed 1
  · intro fixed w hw
    have e : k (w - v) = 0 := by rw [map_sub, hw, hv, sub_self]
    have lim := (tilt p e d (left (along T v) p.energy d)).mpr
      ⟨rfl, fun t => fixed _ (by rw [map_smul, e, smul_zero])⟩
    rw [sub_add_cancel] at lim
    exact ⟨d.2.1, _, lim⟩

/-- A bounded joint functional exists exactly when there is a nonzero
single-axis solution obtained from one test that works on every axis. -/
theorem axis_criterion (p : Shifts T V k) (hv : k v = 1) :
    (∃ ψ : Clear (along T v) p.energy →ₗ[ℂ] ℂ,
      Joint T V k _ ψ ∧ BoundedBy (left (along T v) p.energy) ψ) ↔
    ∃ d : Clear (along T v) p.energy, left (along T v) p.energy d ≠ 0 ∧
      ∀ w, k w = 1 → (d : J) ∈ Clear (along T w) p.energy := by
  rw [joint_iff p hv]
  constructor
  · intro moves
    obtain ⟨d, hd, nz⟩ := survives p hv moves
    exact ⟨d, nz, (all_axes p hv d).mpr hd⟩
  · rintro ⟨d, nz, all⟩
    refine ⟨_, (all_axes p hv d).mp all, ?_⟩
    by_contra! fixed
    exact nz (inner_self_eq_zero.mp (rejects p.energy fixed d))

#print axioms from_lapse
#print axioms transfer
#print axioms survives
#print axioms neutral_on
#print axioms neutral_of_joint
#print axioms joint_iff
#print axioms clocks
#print axioms tilt
#print axioms all_axes
#print axioms axis_criterion

end Transverse

namespace Transverse

open Stretched Lengths

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {U V : ℝ → J →ₗᵢ[ℂ] J} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An arbitrary affine pair can carry a spatial momentum given by the
linear functional `m`. The character commutes with the energy motion. -/
noncomputable def twist (U : ℝ → J →ₗᵢ[ℂ] J) (k m : E →ₗ[ℝ] ℝ)
    (x : E) : J →ₗᵢ[ℂ] J where
  toFun z := Complex.exp ((m x : ℂ) * Complex.I) • U (k x) z
  map_add' z y := by rw [map_add, smul_add]
  map_smul' c z := by rw [map_smul, smul_comm]; rfl
  norm_map' z := by
    show ‖Complex.exp ((m x : ℂ) * Complex.I) • U (k x) z‖ = ‖z‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, LinearIsometry.norm_map]

theorem twist_law (h : Stretches U V 1) (k m : E →ₗ[ℝ] ℝ) : Shifts (twist U k m) V k := by
  have a : ∀ x y z, twist U k m (x + y) z = twist U k m x (twist U k m y z) := fun x y z => by
    show Complex.exp ((m (x + y) : ℂ) * Complex.I) • U (k (x + y)) z =
      Complex.exp ((m x : ℂ) * Complex.I) • U (k x) (Complex.exp ((m y : ℂ) * Complex.I) • U (k y) z)
    rw [map_add, map_add, Complex.ofReal_add, add_mul, Complex.exp_add, h.first.add,
      map_smul, smul_smul]
  refine ⟨a, fun x => ⟨fun z => ?_, fun s t z => ?_, fun z => ?_⟩, h.second, fun x s z => ?_⟩
  · show Complex.exp ((m ((0 : ℝ) • x) : ℂ) * Complex.I) • U (k ((0 : ℝ) • x)) z = z
    simp [h.first.none]
  · unfold along; rw [add_smul, a]
  · change Continuous fun t : ℝ => Complex.exp ((m (t • x) : ℂ) * Complex.I) • U (k (t • x)) z
    simp only [map_smul, smul_eq_mul]
    exact Continuous.smul (by fun_prop) ((h.first.cont z).comp (by fun_prop))
  · show Complex.exp ((m x : ℂ) * Complex.I) • U (k x) (V s z) =
      V (Real.exp (k x) * s) (Complex.exp ((m x : ℂ) * Complex.I) • U (k x) z)
    rw [h.stretch, one_mul, map_smul]

theorem twist_axis {k m : E →ₗ[ℝ] ℝ} {v : E} (hv : k v = 1) (hm : m v = 0) :
    along (twist U k m) v = U := by
  ext t z
  show Complex.exp ((m (t • v) : ℂ) * Complex.I) • U (k (t • v)) z = U t z
  simp [hv, hm]

/-- An obstruction independent of the choice of test space or norm. A shift
that preserves the lapse and acts by minus the identity kills every solution. -/
theorem minus_identity {T : E → J →ₗᵢ[ℂ] J} {k : E →ₗ[ℝ] ℝ}
    {x : E} (e : k x = 0) (minus : ∀ z, T x z = -z)
    {D : Submodule ℂ J} {ψ : D →ₗ[ℂ] ℂ} : ¬ Joint T V k D ψ := fun q => by
  refine q.some (LinearMap.ext fun d => ?_)
  obtain ⟨hd, he⟩ := q.shift x d
  have eq : (⟨_, hd⟩ : D) = -d := Subtype.ext (minus d)
  rw [eq, map_neg, e, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul] at he
  show ψ d = 0
  linear_combination -(1/2 : ℂ) * he

/-- **Same axis, opposite answers for the full group.** Every affine pair
with nontrivial energy motion gives two extensions to spatial translations.
They agree on the dilating axis. The first has a joint solution bounded in
the physical norm, the second has none on any invariant linear test space. -/
theorem contrast [CompleteSpace J] (h : Stretches U V 1) (moves : ∃ s z, V s z ≠ z)
    {k m : E →ₗ[ℝ] ℝ} {v w : E} (hv : k v = 1) (hm : m v = 0)
    (hw : k w = 0) (hn : m w = 1) :
    ∃ A B : E → J →ₗᵢ[ℂ] J, Shifts A V k ∧ Shifts B V k ∧ along A v = U ∧
      along B v = U ∧
      (∃ ψ : Clear U h.second →ₗ[ℂ] ℂ, Joint A V k _ ψ ∧ BoundedBy (left U h.second) ψ) ∧
      ∀ (D : Submodule ℂ J) (ψ : D →ₗ[ℂ] ℂ), ¬ Joint B V k D ψ := by
  have a := twist_law h k 0
  have eq := twist_axis (U := U) hv (show (0 : E →ₗ[ℝ] ℝ) v = 0 from rfl)
  refine ⟨_, _, a, twist_law h k m, eq, twist_axis hv hm, ?_, fun D ψ => ?_⟩
  · obtain ⟨s, z, hz⟩ := moves
    have neu : z ∈ neutral (twist U k 0) k := fun x hx => by
      show Complex.exp (((0 : E →ₗ[ℝ] ℝ) x : ℂ) * Complex.I) • U (k x) z = z
      simp [hx, h.first.none]
    have yes := (joint_iff a hv).mpr ⟨z, neu, s, hz⟩
    rwa [eq] at yes
  · refine minus_identity (x := Real.pi • w) ?_ ?_
    · rw [map_smul, hw, smul_zero]
    · intro z
      show Complex.exp ((m (Real.pi • w) : ℂ) * Complex.I) • U (k (Real.pi • w)) z = -z
      rw [map_smul, map_smul, hn, hw, smul_eq_mul, mul_one, smul_zero, h.first.none,
        Complex.exp_pi_mul_I, neg_one_smul]

#print axioms twist_law
#print axioms minus_identity
#print axioms contrast

end Transverse
