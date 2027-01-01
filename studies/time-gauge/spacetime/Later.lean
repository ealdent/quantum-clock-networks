import Invariant
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.FiniteDimension

/- An order on the differences of the readings, and the moves that keep it. -/
namespace Later
open Matrix Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A notion of later: a closed set of differences, closed under adding and
    under stretching, with some room in it, in which nothing but zero is both
    later and earlier. -/
structure Order (C : Set (ι → ℝ)) : Prop where
  closed : IsClosed C
  add : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
  scale : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ C, r • x ∈ C
  noloop : ∀ x ∈ C, -x ∈ C → x = 0
  room : (interior C).Nonempty

omit [DecidableEq ι] in
/-- A linear motion keeps C if no curve that follows it leaves C. -/
def Keeps (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (C : Set (ι → ℝ)) : Prop :=
  ∀ c : ℝ → ι → ℝ, (∀ s, HasDerivAt c (A (c s)) s) → c 0 ∈ C → ∀ s, c s ∈ C

omit [Fintype ι] [DecidableEq ι] in
theorem coord [Finite ι] {c : ℝ → ι → ℝ} {v : ι → ℝ} {s : ℝ} (h : HasDerivAt c v s) (i : ι) :
    HasDerivAt (fun s => c s i) (v i) s := by
  have := Fintype.ofFinite ι
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp_hasDerivAt s h

omit [DecidableEq ι] in
/-- Every linear motion can be followed from every start, forwards and back,
    and a point it does not move stays put. -/
theorem flow (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : ∃ T : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ), (∀ x, T 0 x = x) ∧
    (∀ x s, HasDerivAt (fun s => T s x) (A (T s x)) s) ∧ (∀ s x, T (-s) (T s x) = x) ∧
    ∀ x, A x = 0 → ∀ s, T s x = x := by
  let a : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap A
  have ha : ∀ x, a x = A x := fun _ => rfl
  have zero : ∀ x, NormedSpace.exp ℝ ((0 : ℝ) • a) x = x := fun x => by
    rw [zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply]
  refine ⟨fun s => NormedSpace.exp ℝ (s • a), zero, fun x s => ?_, fun s x => ?_, fun x hx s => ?_⟩
  · have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a s).clm_apply (hasDerivAt_const s x)
    simpa [ha] using h
  · have h : NormedSpace.exp ℝ (-s • a) * NormedSpace.exp ℝ (s • a) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (((Commute.refl a).smul_left _).smul_right _), ← add_smul,
        neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    exact congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) => L x) h
  · have d : ∀ t, HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • a) x) 0 t := fun t => by
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) a t).clm_apply (hasDerivAt_const t x)
      simpa [ha, hx] using h
    have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s 0
    exact this.trans (zero x)

omit [DecidableEq ι] in
/-- A curve that follows a linear motion and is ever at zero is always there. -/
theorem lasting (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) {c : ℝ → ι → ℝ} (hc : ∀ s, HasDerivAt c (A (c s)) s) {r : ℝ}
    (zero : c r = 0) (s : ℝ) : c s = 0 := by
  let a : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap A
  have ha : ∀ x, a x = A x := fun _ => rfl
  have d : ∀ t, HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t • -a) (c t)) 0 t := fun t => by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-a) t).clm_apply (hc t)
    simpa [ha] using h
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s r
  simp only [zero, map_zero] at e
  have h : NormedSpace.exp ℝ (s • a) * NormedSpace.exp ℝ (s • -a) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl a).neg_right.smul_left _).smul_right _), ← smul_add,
      add_neg_cancel, smul_zero, NormedSpace.exp_zero]
  have := congrArg (fun L : (ι → ℝ) →L[ℝ] (ι → ℝ) => L (c s)) h
  simp only [ContinuousLinearMap.mul_apply, e, map_zero, ContinuousLinearMap.one_apply] at this
  exact this.symm

omit [Fintype ι] [DecidableEq ι] in
theorem Order.zero {C : Set (ι → ℝ)} (O : Order C) : (0 : ι → ℝ) ∈ C := by
  obtain ⟨p, hp⟩ := O.room
  simpa using O.scale 0 le_rfl p (interior_subset hp)

omit [DecidableEq ι] in
/-- What lies between nothing and u is bounded. -/
theorem Order.between {C : Set (ι → ℝ)} (O : Order C) (u : ι → ℝ) :
    Bornology.IsBounded {x | x ∈ C ∧ u - x ∈ C} := by
  let K := C ∩ Metric.sphere (0 : ι → ℝ) 1
  have comp : IsCompact K := (isCompact_sphere (0 : ι → ℝ) 1).inter_left O.closed
  have ne : C.Nonempty := ⟨0, O.zero⟩
  have key : ∃ δ > 0, ∀ k ∈ K, δ ≤ Metric.infDist (-k) C := by
    rcases K.eq_empty_or_nonempty with e | h
    · exact ⟨1, one_pos, fun k hk => by simp [e] at hk⟩
    · obtain ⟨k, hk, low⟩ := comp.exists_isMinOn h
        ((Metric.continuous_infDist_pt C).comp continuous_neg).continuousOn
      refine ⟨Metric.infDist (-k) C, ?_, fun k' hk' => low hk'⟩
      refine (O.closed.notMem_iff_infDist_pos ne).mp fun bad => ?_
      have z := O.noloop k hk.1 bad
      have : ‖k‖ = 1 := by simpa using hk.2
      rw [z, norm_zero] at this
      exact zero_ne_one this
  obtain ⟨δ, δ0, hδ⟩ := key
  refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := ‖u‖ / δ)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  by_cases x0 : x = 0
  · rw [x0, norm_zero]; positivity
  have nx := norm_pos_iff.mpr x0
  have hk : ‖x‖⁻¹ • x ∈ K := ⟨O.scale _ (by positivity) x hx.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nx.ne']⟩
  have h1 := hδ _ hk
  have h2 := Metric.infDist_le_dist_of_mem (x := -(‖x‖⁻¹ • x)) (O.scale ‖x‖⁻¹ (by positivity) _ hx.2)
  have h3 : dist (-(‖x‖⁻¹ • x)) (‖x‖⁻¹ • (u - x)) = ‖u‖ / ‖x‖ := by
    rw [dist_eq_norm, smul_sub, show -(‖x‖⁻¹ • x) - (‖x‖⁻¹ • u - ‖x‖⁻¹ • x) = -(‖x‖⁻¹ • u) by abel, norm_neg,
      norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rw [h3] at h2
  have h4 : δ * ‖x‖ ≤ ‖u‖ := (le_div_iff₀ nx).mp (h1.trans h2)
  rw [le_div_iff₀ δ0]; linarith

omit [Fintype ι] [DecidableEq ι] in
/-- A later direction with room around it is in the middle of what lies
    between nothing and its double. -/
theorem Order.middle {C : Set (ι → ℝ)} {p : ι → ℝ} (hp : p ∈ interior C) :
    p ∈ interior {x | x ∈ C ∧ (2 : ℝ) • p - x ∈ C} := by
  have op : IsOpen (interior C ∩ (fun x => (2 : ℝ) • p - x) ⁻¹' interior C) :=
    isOpen_interior.inter (isOpen_interior.preimage (by fun_prop))
  refine mem_interior.mpr ⟨_, fun x hx => ⟨interior_subset hx.1, interior_subset hx.2⟩, op, hp, ?_⟩
  show (2 : ℝ) • p - p ∈ interior C
  rwa [two_smul, add_sub_cancel_right]

/-- Moves that keep the order and one later direction keep an inner product. -/
theorem Order.inner {C : Set (ι → ℝ)} (O : Order C) {p : ι → ℝ} (hp : p ∈ interior C) :
    ∃ g : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ, (∀ x y, g x y = g y x) ∧ (∀ x, x ≠ 0 → 0 < g x x) ∧
      ∀ T T' : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), (∀ x, T' (T x) = x) → (∀ x ∈ C, T x ∈ C) → (∀ x ∈ C, T' x ∈ C) →
        T p = p → ∀ x y, g (T x) (T y) = g x y := by
  obtain ⟨g, symm, pos, keep⟩ := Invariant.inner (O.between ((2 : ℝ) • p)) ⟨p, Order.middle hp⟩
  refine ⟨g, symm, pos, fun T T' inv k k' fix x y => ?_⟩
  have fix' : T' p = p := by conv_lhs => rw [← fix, inv]
  have e : ∀ x, LinearMap.toMatrix' T *ᵥ x = T x := fun x => LinearMap.toMatrix'_mulVec T x
  have det : (LinearMap.toMatrix' T).det ≠ 0 := by
    have : LinearMap.toMatrix' T' * LinearMap.toMatrix' T = 1 := by
      rw [← LinearMap.toMatrix'_comp, show T' ∘ₗ T = LinearMap.id from LinearMap.ext inv, LinearMap.toMatrix'_id]
    exact fun z => by simpa [z] using congrArg Matrix.det this
  have := keep _ det (fun x => by
    rw [e]
    constructor
    · rintro ⟨a, b⟩
      refine ⟨k x a, ?_⟩
      have := k _ b
      rwa [map_sub, map_smul, fix] at this
    · rintro ⟨a, b⟩
      have h1 := k' _ a
      have h2 := k' _ b
      rw [map_sub, map_smul, fix', inv] at h2
      rw [inv] at h1
      exact ⟨h1, h2⟩) x y
  rwa [e, e] at this

omit [DecidableEq ι] in
/-- The order in other coordinates. -/
theorem Order.recoord {C : Set (ι → ℝ)} (O : Order C) (Q : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : Order (Q ⁻¹' C) where
  closed := O.closed.preimage (LinearMap.continuous_of_finiteDimensional (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))
  add x hx y hy := by show Q (x + y) ∈ C; rw [map_add]; exact O.add _ hx _ hy
  scale r hr x hx := by show Q (r • x) ∈ C; rw [map_smul]; exact O.scale r hr _ hx
  noloop x hx hx' := by
    have h : Q (-x) ∈ C := hx'
    rw [map_neg] at h
    exact Q.map_eq_zero_iff.mp (O.noloop _ hx h)
  room := by
    obtain ⟨p, hp⟩ := O.room
    refine ⟨Q.symm p, preimage_interior_subset_interior_preimage
      (LinearMap.continuous_of_finiteDimensional (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))) ?_⟩
    show Q (Q.symm p) ∈ interior C
    rwa [Q.apply_symm_apply]

omit [DecidableEq ι] in
theorem Keeps.recoord {A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {C : Set (ι → ℝ)} (h : Keeps A C)
    (Q : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : Keeps (Q.symm.toLinearMap ∘ₗ A ∘ₗ Q.toLinearMap) (Q ⁻¹' C) := by
  intro c hc start s
  refine h (fun s => Q (c s)) (fun s => ?_) start s
  have := (LinearMap.toContinuousLinearMap (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))).hasFDerivAt.comp_hasDerivAt s (hc s)
  simpa [Function.comp_def] using this

omit [DecidableEq ι] in
theorem Keeps.flow {A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {C : Set (ι → ℝ)} (h : Keeps A C) :
    ∃ T : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ), (∀ x, T 0 x = x) ∧ (∀ x s, HasDerivAt (fun s => T s x) (A (T s x)) s) ∧
      (∀ s x, T (-s) (T s x) = x) ∧ (∀ x, A x = 0 → ∀ s, T s x = x) ∧ ∀ s, ∀ x ∈ C, T s x ∈ C := by
  obtain ⟨T, a, b, c, d⟩ := Later.flow A
  exact ⟨T, a, b, c, d, fun s x hx => h (fun s => T s x) (b x) (by show T 0 x ∈ C; rwa [a]) s⟩

omit [DecidableEq ι] in
/-- Adding a rescaling to a motion that keeps the order keeps the order. -/
theorem Keeps.rescale {A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {C : Set (ι → ℝ)} (O : Order C) (h : Keeps A C) (r : ℝ) :
    Keeps (A + r • LinearMap.id) C := by
  intro c hc start s
  have d : ∀ s, HasDerivAt (fun s => Real.exp (-(r * s)) • c s) (A (Real.exp (-(r * s)) • c s)) s := fun s => by
    have e : HasDerivAt (fun s => Real.exp (-(r * s))) (Real.exp (-(r * s)) * -r) s := by
      have h : HasDerivAt (fun s => -(r * s)) (-r) s := by
        have := ((hasDerivAt_id s).const_mul r).fun_neg
        simpa using this
      exact h.exp
    refine (e.smul (hc s)).congr_deriv ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    module
  have := h _ d (by simpa using start) s
  have := O.scale (Real.exp (r * s)) (Real.exp_pos _).le _ this
  rwa [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at this

/-- **Coordinates for the order.** There are coordinates in which every
    motion that keeps the order and the first axis is antisymmetric, and the
    first axis is later with room around it. -/
theorem Order.frame {m : ℕ} {C : Set (Fin (m + 1) → ℝ)} (O : Order C) :
    ∃ Q : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ), Pi.single 0 1 ∈ interior (Q ⁻¹' C) ∧
      ∀ A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ), Keeps A (Q ⁻¹' C) → A (Pi.single 0 1) = 0 →
        ∀ x y, A x ⬝ᵥ y + x ⬝ᵥ A y = 0 := by
  obtain ⟨p, hp⟩ := O.room
  have p0 : p ≠ 0 := by
    rintro rfl
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp isOpen_interior _ hp
    have small : ∀ t : ℝ, |t| < r → (Pi.single 0 t : Fin (m + 1) → ℝ) ∈ C := fun t ht =>
      interior_subset (hr (by rwa [mem_ball_zero_iff, Pi.norm_single, Real.norm_eq_abs]))
    have h1 := small (r / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 := small (-(r / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    rw [Pi.single_neg] at h2
    have := congrFun (O.noloop _ h1 h2) 0
    rw [Pi.single_eq_same, Pi.zero_apply] at this
    linarith
  obtain ⟨g, symm, pos, keep⟩ := O.inner hp
  obtain ⟨e, orth, r, r0, along⟩ := Invariant.axes (m := m) (by simp) g symm pos p p0
  let Q : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) := e.equivFun.symm
  have Qe : ∀ i, Q (Pi.single i 1) = e i := fun i => by
    show e.equivFun.symm (Pi.single i 1) = e i
    rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h])
      (by simp)]
    simp
  have contQ : Continuous Q :=
    LinearMap.continuous_of_finiteDimensional (Q : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))
  have gQ : ∀ x y, g (Q x) (Q y) = x ⬝ᵥ y := fun x y => by
    have hx : ∀ x, Q x = ∑ i, x i • e i := fun x => Module.Basis.equivFun_symm_apply e x
    rw [hx x, hx y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, orth, smul_eq_mul, dotProduct]
    simp [mul_comm]
  refine ⟨Q, preimage_interior_subset_interior_preimage contQ ?_, fun A hA fix x y => ?_⟩
  · show Q (Pi.single 0 1) ∈ interior C
    rw [Qe]
    have : e 0 = r⁻¹ • p := by rw [along, smul_smul, inv_mul_cancel₀ r0.ne', one_smul]
    rw [this]
    have sub : (fun x : Fin (m + 1) → ℝ => r • x) ⁻¹' interior C ⊆ C := fun x hx => by
      have := O.scale r⁻¹ (by positivity) _ (interior_subset hx)
      rwa [smul_smul, inv_mul_cancel₀ r0.ne', one_smul] at this
    refine interior_maximal sub (isOpen_interior.preimage (by fun_prop)) ?_
    show r • r⁻¹ • p ∈ interior C
    rwa [smul_smul, mul_inv_cancel₀ r0.ne', one_smul]
  · obtain ⟨T, t0, dT, inv, still, stay⟩ := hA.flow
    have same : ∀ s, T s x ⬝ᵥ T s y = x ⬝ᵥ y := fun s => by
      have := keep (Q.toLinearMap ∘ₗ (T s : (Fin (m + 1) → ℝ) →ₗ[ℝ] _) ∘ₗ Q.symm.toLinearMap)
        (Q.toLinearMap ∘ₗ (T (-s) : (Fin (m + 1) → ℝ) →ₗ[ℝ] _) ∘ₗ Q.symm.toLinearMap)
        (fun x => by simp [inv])
        (fun x hx => stay s _ (by show Q (Q.symm x) ∈ C; rwa [Q.apply_symm_apply]))
        (fun x hx => stay (-s) _ (by show Q (Q.symm x) ∈ C; rwa [Q.apply_symm_apply]))
        (by
          have : Q.symm p = r • (Pi.single 0 1 : Fin (m + 1) → ℝ) := by rw [along, ← Qe 0, map_smul, Q.symm_apply_apply]
          show Q (T s (Q.symm p)) = p
          rw [this, map_smul, still _ fix, ← this, Q.apply_symm_apply]) (Q x) (Q y)
      simpa [gQ] using this
    have d : HasDerivAt (fun s => T s x ⬝ᵥ T s y) (A x ⬝ᵥ y + x ⬝ᵥ A y) 0 := by
      have h : HasDerivAt (fun s => ∑ i, T s x i * T s y i)
          (∑ i, (A (T 0 x) i * T 0 y i + T 0 x i * A (T 0 y) i)) 0 :=
        HasDerivAt.fun_sum fun i _ => (coord (dT x 0) i).mul (coord (dT y 0) i)
      rw [t0, t0, Finset.sum_add_distrib] at h
      exact h
    simp only [same] at d
    exact d.unique (hasDerivAt_const 0 _)

#print axioms flow
#print axioms lasting
#print axioms Order.between
#print axioms Order.inner
#print axioms Keeps.rescale
#print axioms Order.frame
end Later
