import Origin
import Solved
import Byparts
import Chance
import Mathlib.MeasureTheory.Function.L2Space

/- What has to be shown of a constraint, so that time comes out of the questions. Nothing is assumed about the energy operator but what the constraint does to smooth states. -/
namespace Founded
open Kasner MeasureTheory Filter Metric Typical Bare Beats Flight Generate Solved Byparts
open scoped Topology InnerProductSpace ComplexConjugate

variable {I : Type*} [Fintype I] {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

/-- **An energy operator for the constraint `A`.** `V` is a group of symmetries of the space of states `J`, and the energy operator that generates it does to every smooth state what the constraint says. There may be more than one. -/
structure Energy (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) (A : ((I → ℝ) → ℂ) → (I → ℝ) → ℂ) (V : ℝ → J →ₗᵢ[ℂ] J) : Prop where
  none : ∀ x, V 0 x = x
  add : ∀ s t x, V (s + t) x = V s (V t x)
  cont : ∀ x, Continuous fun t => V t x
  acts : ∀ f g : State (volume : Measure (I → ℝ)), ContDiff ℝ 2 f → (∀ x, g x = A f x) → HasDerivAt (fun t => V t (j f)) (-Complex.I • j g) 0

/-- **Time emerges**, for the constraint `A`. There is an energy operator for it. Whichever one takes, there are states that never change. In each of them, take any finite number of questions, each with two or more "yes" states, and add any amount of some fixed questions to them. For all amounts but countably many each of the sums tells time and law, for ever, and any two of them tell the same time. So there are such questions as near as one likes, and if the amount is left to chance one finds them for sure. -/
def Emerges (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J) (A : ((I → ℝ) → ℂ) → (I → ℝ) → ℂ) : Prop :=
  (∃ V, Energy j A V) ∧ ∀ (V : ℝ → J →ₗᵢ[ℂ] J) (e : Energy j A V), (∃ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ ∀ t x, ψ (move V e.add t x) = ψ x) ∧
    ∀ ψ : Dom V →ₗ[ℂ] ℂ, ψ ≠ 0 → (∀ t x, ψ (move V e.add t x) = ψ x) → ∀ (S : Type) [Fintype S] (k : S → ℕ),
      Chance.Sure {q : ∀ s, Fin (k s + 2) → Dom V | (∀ s, Tells V (ins V) ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime V (ins V) (q s) (q s')}

/-- The smooth states. -/
def smooth (I : Type*) [Fintype I] : Submodule ℂ (State (volume : Measure (I → ℝ))) where
  carrier := {f | ContDiff ℝ 2 f}
  zero_mem' := (contDiff_const : ContDiff ℝ 2 fun _ : I → ℝ => (0 : ℂ))
  add_mem' a b := ContDiff.add (𝕜 := ℝ) (n := 2) a b
  smul_mem' z x h := (contDiff_const (c := z)).mul (show ContDiff ℝ 2 x from h)

variable {j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J} (dense : DenseRange j) {A : ((I → ℝ) → ℂ) → (I → ℝ) → ℂ}

include dense in
/-- The smooth states come close to every state of the universe. -/
theorem fill : DenseRange fun f : smooth I => j f.1 := fun x => by
  rw [Metric.mem_closure_iff]
  intro ε e
  obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp (dense x) (ε / 2) (half_pos e)
  obtain ⟨g, hg, h⟩ := close f (half_pos (half_pos e))
  refine ⟨_, ⟨⟨g, hg⟩, rfl⟩, ?_⟩
  have : dist (j f) (j g) ≤ ε / 2 / 2 := by rw [j.dist_map, dist_eq_norm]; exact h
  linarith [dist_triangle x (j f) (j g)]

/-- The mirror image as a map. -/
def mir (I : Type*) [Fintype I] : State (volume : Measure (I → ℝ)) →ₛₗ[starRingEnd ℂ] State (volume : Measure (I → ℝ)) where
  toFun := mirror
  map_add' _ _ := ext fun _ => map_add _ _ _
  map_smul' _ _ := ext fun _ => map_mul _ _ _

theorem mir_norm (f : State (volume : Measure (I → ℝ))) : ‖mir I f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Kasner.sq, Kasner.sq]
  exact integral_congr_ae (Eventually.of_forall fun x => congrArg (· ^ 2) (Complex.norm_conj (f x)))

/-- What the energy operator does to a smooth state. -/
theorem Energy.gen {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j A V) {f g : State (volume : Measure (I → ℝ))} (fs : ContDiff ℝ 2 f) (hg : ∀ x, g x = A f x) : ∃ d : Dom V, ins V d = j f ∧ gen V d = j g := by
  obtain ⟨h, q⟩ := gen_eq (e.acts f g fs hg)
  exact ⟨⟨j f, h⟩, rfl, q⟩

variable (B : smooth I →ₗ[ℂ] State (volume : Measure (I → ℝ))) (hB : ∀ f x, B f x = A f.1 x)

include dense hB in
theorem Energy.all {V : ℝ → J →ₗᵢ[ℂ] J} (e : Energy j A V) : DenseRange (ins V) := by
  refine (fill (I := I) dense).mono ?_
  rintro _ ⟨f, rfl⟩
  obtain ⟨d, hd, -⟩ := e.gen (g := B f) f.2 (hB f)
  exact ⟨d, hd⟩

variable [CompleteSpace J]

/-- **There is an energy operator** for every symmetric operator `B` on a part `C` of the states that is everywhere, when there is a mirror image `m` that goes along with it. The map `l` undoes the mirror image. Nothing is asked of the square of `m`. -/
theorem exists_motion {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] {j : P →ₗᵢ[ℂ] J} (dense : DenseRange j) {C : Submodule ℂ P} (fills : Dense (C : Set P)) (B : C →ₗ[ℂ] P) (sym : ∀ f g : C, ⟪B f, (g : P)⟫_ℂ = ⟪(f : P), B g⟫_ℂ)
    (m l : P →ₛₗ[starRingEnd ℂ] P) (mn : ∀ f, ‖m f‖ = ‖f‖) (ml : ∀ f, m (l f) = f) (lm : ∀ f, l (m f) = f) (mem : ∀ f : C, m f ∈ C) (mem' : ∀ f : C, l f ∈ C) (real : ∀ f : C, B ⟨m f, mem f⟩ = m (B f)) :
    ∃ V : ℝ → J →ₗᵢ[ℂ] J, (∀ x, V 0 x = x) ∧ (∀ s t x, V (s + t) x = V s (V t x)) ∧ (∀ x, Continuous fun t => V t x) ∧ ∀ f : C, HasDerivAt (fun t => V t (j f)) (-Complex.I • j (B f)) 0 := by
  -- The mirror image on all states of the universe.
  have ln : ∀ f, ‖l f‖ = ‖f‖ := fun f => by rw [← mn, ml]
  let M : P →SL[starRingEnd ℂ] J := (j.toLinearMap.comp m).mkContinuous 1 fun f => by
    show ‖j (m f)‖ ≤ _; rw [j.norm_map, mn, one_mul]
  let M' : P →SL[starRingEnd ℂ] J := (j.toLinearMap.comp l).mkContinuous 1 fun f => by
    show ‖j (l f)‖ ≤ _; rw [j.norm_map, ln, one_mul]
  let K : J →SL[starRingEnd ℂ] J := M.extend j.toContinuousLinearMap dense j.isometry.isUniformInducing
  let L : J →SL[starRingEnd ℂ] J := M'.extend j.toContinuousLinearMap dense j.isometry.isUniformInducing
  have Kj : ∀ f, K (j f) = j (m f) := fun f => ContinuousLinearMap.extend_eq _ _ dense j.isometry.isUniformInducing f
  have Lj : ∀ f, L (j f) = j (l f) := fun f => ContinuousLinearMap.extend_eq _ _ dense j.isometry.isUniformInducing f
  have Kn : ∀ x, ‖K x‖ = ‖x‖ := fun x => dense.induction_on (p := fun x => ‖K x‖ = ‖x‖) x (isClosed_eq K.continuous.norm continuous_norm) fun f => by show ‖K (j f)‖ = ‖j f‖; rw [Kj, j.norm_map, j.norm_map, mn]
  have KL : ∀ x, K (L x) = x := fun x => dense.induction_on (p := fun x => K (L x) = x) x (isClosed_eq (K.continuous.comp L.continuous) continuous_id) fun f => by show K (L (j f)) = j f; rw [Lj, Kj, ml]
  have LK : ∀ x, L (K x) = x := fun x => dense.induction_on (p := fun x => L (K x) = x) x (isClosed_eq (L.continuous.comp K.continuous) continuous_id) fun f => by show L (K (j f)) = j f; rw [Kj, Lj, lm]
  -- The operator on this part.
  let e : C →ₗ[ℂ] J := j.toLinearMap ∘ₗ C.subtype
  have ei : Function.Injective e := j.injective.comp Subtype.val_injective
  let E := LinearEquiv.ofInjective e ei
  let H₀ : LinearMap.range e →ₗ[ℂ] J := (j.toLinearMap ∘ₗ B) ∘ₗ E.symm.toLinearMap
  have hH : ∀ f : C, H₀ ⟨j f, f, rfl⟩ = j (B f) := fun f => by
    show j (B (E.symm ⟨e f, f, rfl⟩)) = _
    rw [show E.symm ⟨e f, f, rfl⟩ = f from E.symm_apply_apply f]
  have Kmem : ∀ x : LinearMap.range e, K x ∈ LinearMap.range e := by
    rintro ⟨_, f, rfl⟩
    exact ⟨⟨m f, mem f⟩, (Kj f).symm⟩
  have Lmem : ∀ x : LinearMap.range e, L x ∈ LinearMap.range e := by
    rintro ⟨_, f, rfl⟩
    exact ⟨⟨l f, mem' f⟩, (Lj f).symm⟩
  obtain ⟨V, V0, Va, Vc, d⟩ := exists_group (LinearMap.range e) (by
      have := dense.dense_image j.continuous fills
      exact this.mono (by rintro _ ⟨f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩)) H₀ (by
      rintro ⟨_, f, rfl⟩ ⟨_, g, rfl⟩
      show ⟪H₀ ⟨j f, f, rfl⟩, j g⟫_ℂ = ⟪j f, H₀ ⟨j g, g, rfl⟩⟫_ℂ
      rw [hH, hH, j.inner_map_map, j.inner_map_map, sym]) K L (map_add K) (fun z x => by rw [map_smulₛₗ]) Kn KL LK Kmem Lmem (by
      rintro ⟨_, f, rfl⟩
      have q : (⟨K (e f), Kmem ⟨e f, f, rfl⟩⟩ : LinearMap.range e) = ⟨j (m f), ⟨m f, mem f⟩, rfl⟩ := Subtype.ext (Kj f)
      show H₀ ⟨K (e f), _⟩ = K (H₀ ⟨j f, f, rfl⟩)
      rw [q, hH, hH ⟨m f, mem f⟩, Kj, real])
  refine ⟨V, V0, Va, Vc, fun f => ?_⟩
  have := d ⟨j f, ⟨f, rfl⟩⟩
  rwa [hH f] at this

/-- The smooth states are everywhere. -/
theorem smooth_dense : Dense (smooth I : Set (State (volume : Measure (I → ℝ)))) := by
  have := fill (I := I) (j := LinearIsometry.id (R := ℂ) (E := State (volume : Measure (I → ℝ)))) denseRange_id
  exact this.mono (by rintro _ ⟨f, rfl⟩; exact f.2)

include dense hB in
/-- For every constraint that is symmetric and real on smooth states there is an energy operator. -/
theorem exists_energy (sym : ∀ f g, ⟪B f, g.1⟫_ℂ = ⟪f.1, B g⟫_ℂ) (real : ∀ f x, A (fun x => conj (f x)) x = conj (A f x)) : ∃ V, Energy j A V := by
  obtain ⟨V, V0, Va, Vc, d⟩ := exists_motion dense smooth_dense B sym (mir I) (mir I) mir_norm (fun f => ext fun x => Complex.conj_conj _) (fun f => ext fun x => Complex.conj_conj _) (fun f => mirror_smooth f.2) (fun f => mirror_smooth f.2) fun f => ext fun x => by
    show B ⟨mirror f.1, _⟩ x = conj (B f x)
    rw [hB, hB]; exact real f.1 x
  refine ⟨V, V0, Va, Vc, fun f g fs hg => ?_⟩
  have := d ⟨f, fs⟩
  rwa [show B ⟨f, fs⟩ = g from ext fun x => (hB _ x).trans (hg x).symm] at this

include dense hB in
/-- **What has to be shown.** The constraint is symmetric and real on smooth states, whatever the energy operator some state never comes back, and there are states on which it is as small as one likes. -/
theorem emerges (sym : ∀ f g, ⟪B f, g.1⟫_ℂ = ⟪f.1, B g⟫_ℂ) (real : ∀ f x, A (fun x => conj (f x)) x = conj (A f x))
    (away : ∀ V, Energy j A V → ∃ x : Dom V, Away V (ins V) x) (null : ∀ V, Energy j A V → ∀ ε : ℝ, 0 < ε → ∃ x : Dom V, ‖x‖ = 1 ∧ ‖Generate.gen V x‖ ≤ ε) : Emerges j A :=
  ⟨exists_energy dense B hB sym real, fun V e => ⟨unchanging e.none e.add e.cont (null V e), fun _ ψ0 still S _ k => by
    obtain ⟨_, hx⟩ := away V e
    exact Chance.many (world e.none e.add e.cont still) (e.all dense B hB) (fine e.none e.add (e.all dense B hB) ψ0 still) hx k⟩⟩

/-- There is such a space of states: the functions with a square that has a finite integral, or the closure of the states in them. -/
theorem room (I : Type) [Fintype I] : ∃ (J : Submodule ℂ (Lp ℂ 2 (volume : Measure (I → ℝ)))) (j : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] J), IsClosed (J : Set (Lp ℂ 2 (volume : Measure (I → ℝ)))) ∧ DenseRange j := by
  have mem : ∀ f : State (volume : Measure (I → ℝ)), MemLp (fun x => f x) 2 (volume : Measure (I → ℝ)) := fun f => f.2.1.memLp_of_hasCompactSupport f.2.2
  let l : State (volume : Measure (I → ℝ)) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (I → ℝ)) := { toFun := fun f => (mem f).toLp _, map_add' := fun f g => MemLp.toLp_add (mem f) (mem g), map_smul' := fun z f => MemLp.toLp_const_smul z (mem f) }
  let i : State (volume : Measure (I → ℝ)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (I → ℝ)) := l.isometryOfInner fun f g => by
    rw [L2.inner_def, inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [(mem f).coeFn_toLp, (mem g).coeFn_toLp] with x a b
    show ⟪(l f) x, (l g) x⟫_ℂ = _
    rw [show (l f) x = f x from a, show (l g) x = g x from b, RCLike.inner_apply, mul_comm]
  let R := LinearMap.range i.toLinearMap
  refine ⟨R.topologicalClosure, ⟨i.toLinearMap.codRestrict _ fun f => R.le_topologicalClosure ⟨f, rfl⟩, fun f => i.norm_map f⟩, R.isClosed_topologicalClosure, fun y => ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε e
  obtain ⟨_, ⟨f, rfl⟩, h⟩ := Metric.mem_closure_iff.mp (show (y : Lp ℂ 2 (volume : Measure (I → ℝ))) ∈ closure (R : Set _) from y.2) ε e
  exact ⟨_, ⟨f, rfl⟩, h⟩

#print axioms fill
#print axioms exists_energy
#print axioms emerges
#print axioms room
end Founded
