import PeriodicSpace
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Finite rank and iterated commutators

The test uses one fixed pair of endomorphisms. On smooth periodic fields the
distinguished multiplier is the sine of coordinate zero. A nonzero evaluation
on an invariant finite-dimensional space would give an eigenvector of the
dual restriction. The possible eigenvalues form a finite set, whereas sine
takes infinitely many values on every neighborhood.
-/

noncomputable section

namespace Contact

variable {V P Q : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]

/-- Repeated commutation with the given input and output actions kills the map.
Order zero as a witness is permitted and means that the map itself vanishes. -/
def Local (u : Module.End ℝ V) (v : Module.End ℝ P) (T : V →ₗ[ℝ] P) : Prop :=
  ∃ n : ℕ, ((fun F : V →ₗ[ℝ] P => F.comp u - v.comp F)^[n]) T = 0

/-- Finiteness is required only of the image. -/
def FiniteRange (T : V →ₗ[ℝ] P) : Prop := Module.Finite ℝ (LinearMap.range T)

/-- The only invariant finite-dimensional subspace is zero. -/
def NoModes (v : Module.End ℝ P) : Prop :=
  ∀ S : Submodule ℝ P, Module.Finite ℝ S → (∀ y ∈ S, v y ∈ S) → S = ⊥

/-- The commutator as a real-linear operator on maps. -/
def delta (u : Module.End ℝ V) (v : Module.End ℝ P) :
    Module.End ℝ (V →ₗ[ℝ] P) where
  toFun F := F.comp u - v.comp F
  map_add' F G := by rw [LinearMap.add_comp, LinearMap.comp_add, add_sub_add_comm]
  map_smul' c F := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_sub, RingHom.id_apply]

variable {u : Module.End ℝ V} {v : Module.End ℝ P} {w : Module.End ℝ Q}
  {T U : V →ₗ[ℝ] P} {G : P →ₗ[ℝ] Q}

theorem delta_apply (u : Module.End ℝ V) (v : Module.End ℝ P) (T : V →ₗ[ℝ] P) :
    delta u v T = T.comp u - v.comp T := rfl

theorem delta_comp (v : Module.End ℝ P) (G : P →ₗ[ℝ] Q) (T : V →ₗ[ℝ] P) :
    delta u w (G.comp T) = (delta v w G).comp T + G.comp (delta u v T) := by
  rw [delta_apply, delta_apply, delta_apply, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc]
  abel

namespace Local

theorem zero (u : Module.End ℝ V) (v : Module.End ℝ P) :
    Local u v (0 : V →ₗ[ℝ] P) := ⟨0, rfl⟩

theorem commutes (h : T.comp u = v.comp T) : Local u v T :=
  ⟨1, sub_eq_zero.mpr h⟩

theorem of_delta (h : Local u v (delta u v T)) : Local u v T := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, hn⟩

private theorem iff_pow : Local u v T ↔ ∃ n : ℕ, (delta u v ^ n) T = 0 := by
  simp only [Module.End.pow_apply]
  rfl

theorem add (hT : Local u v T) (hU : Local u v U) : Local u v (T + U) := by
  obtain ⟨m, hm⟩ := iff_pow.mp hT
  obtain ⟨n, hn⟩ := iff_pow.mp hU
  refine iff_pow.mpr ⟨m + n, ?_⟩
  rw [map_add, pow_add, Module.End.mul_apply _ _ U, hn, map_zero, add_zero,
    ← pow_add, Nat.add_comm, pow_add, Module.End.mul_apply, hm, map_zero]

theorem smul (hT : Local u v T) (c : ℝ) : Local u v (c • T) := by
  obtain ⟨n, hn⟩ := iff_pow.mp hT
  refine iff_pow.mpr ⟨n, ?_⟩
  rw [map_smul, hn, smul_zero]

theorem sub (hT : Local u v T) (hU : Local u v U) : Local u v (T - U) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hT.add (hU.smul (-1))

theorem sum {ι : Type} (s : Finset ι) (F : ι → V →ₗ[ℝ] P)
    (h : ∀ i ∈ s, Local u v (F i)) : Local u v (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero u v
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The intermediate action must be the same in the two hypotheses. -/
theorem comp (hG : Local v w G) (hT : Local u v T) : Local u w (G.comp T) := by
  obtain ⟨m, hm⟩ := hG
  obtain ⟨n, hn⟩ := hT
  induction m generalizing G T n with
  | zero =>
    change G = 0 at hm
    rw [hm, LinearMap.zero_comp]
    exact zero u w
  | succ m ihm =>
    induction n generalizing T with
    | zero =>
      change T = 0 at hn
      rw [hn, LinearMap.comp_zero]
      exact zero u w
    | succ n ihn =>
      apply of_delta
      rw [delta_comp v]
      exact (ihm (G := delta v w G) (T := T) (n := n + 1) hm hn).add
        (ihn (T := delta u v T) hn)

/-- Locality can be checked after an injective intertwining map, for example
after writing a tensor field in components. -/
theorem of_injective (e : P →ₗ[ℝ] Q) (he : Function.Injective e)
    (hc : e.comp v = w.comp e) (h : Local u w (e.comp T)) : Local u v T := by
  obtain ⟨n, hn⟩ := h
  have hi (k : ℕ) : (delta u w)^[k] (e.comp T) = e.comp ((delta u v)^[k] T) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', delta_comp v,
        delta_apply v w, hc, sub_self, LinearMap.zero_comp, zero_add]
  change (delta u w)^[n] (e.comp T) = 0 at hn
  rw [hi] at hn
  refine ⟨n, LinearMap.ext fun x => he ?_⟩
  rw [LinearMap.zero_apply, map_zero]
  exact DFunLike.congr_fun hn x

end Local

/-- The commutator lands in the sum of the original range and its image under v. -/
theorem FiniteRange.delta (h : FiniteRange T) (u : Module.End ℝ V) (v : Module.End ℝ P) :
    FiniteRange (Contact.delta u v T) := by
  letI : Module.Finite ℝ (LinearMap.range T) := h
  apply Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.range T ⊔ (LinearMap.range T).map v)
  rintro _ ⟨x, rfl⟩
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self T (u x)))
    (Submodule.mem_sup_right ⟨T x, LinearMap.mem_range_self T x, rfl⟩)

theorem vanish_of_commutes (hv : NoModes v) (h : T.comp u = v.comp T)
    (hf : FiniteRange T) : T = 0 := by
  apply LinearMap.range_eq_bot.mp
  apply hv _ hf
  rintro _ ⟨x, rfl⟩
  exact ⟨u x, DFunLike.congr_fun h x⟩

/-- No finite-dimensionality or topology on the input space is needed. -/
theorem vanish (hv : NoModes v) (hl : Local u v T) (hf : FiniteRange T) : T = 0 := by
  obtain ⟨n, hn⟩ := hl
  induction n generalizing T with
  | zero => exact hn
  | succ n ih =>
    have h : delta u v T = 0 := ih (T := delta u v T) (hf.delta u v) hn
    exact vanish_of_commutes hv (sub_eq_zero.mp h) hf

open TorusSpace Filter Topology

/-- Includes neighborhoods of the stationary points of sine. -/
theorem sin_image_infinite {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t) :
    (Real.sin '' s).Infinite := by
  intro hfin
  have ho : (Real.sin '' s \ {Real.sin t})ᶜ ∈ 𝓝 (Real.sin t) :=
    (hfin.diff (t := {Real.sin t})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  have he : Real.sin =ᶠ[𝓝 t] (fun _ => Real.sin t) := by
    filter_upwards [hs, Real.continuous_sin.continuousAt.preimage_mem_nhds ho] with x hx hx'
    by_contra hne
    exact hx' ⟨⟨x, hx, rfl⟩, hne⟩
  have hc : Real.cos t = 0 := by
    simpa only [Real.deriv_sin, deriv_const'] using he.deriv_eq
  have hz : Real.sin t = 0 := by
    simpa only [Real.deriv_sin, Real.deriv_cos, deriv_const', neg_eq_zero] using he.deriv.deriv_eq
  simpa [hc, hz] using Real.sin_sq_add_cos_sq t

/-- Scalar pointwise multiplication. -/
def mult (a : R) : Module.End ℝ R where
  toFun f := a * f
  map_add' _ _ := mul_add ..
  map_smul' c f := by
    apply eval_ext
    intro x
    rw [map_mul, map_smul, RingHom.id_apply, map_smul, map_mul, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

@[simp] theorem mult_apply (a f : R) : mult a f = a * f := rfl

/-- A nonzero evaluation on a finite-dimensional invariant space is a dual
eigenvector. Its eigenvalue must be one of the finitely many roots of the
minimal polynomial of the dual restriction. -/
theorem finite_evaluation_values (v : Module.End ℝ P) (S : Submodule ℝ P)
    (hfin : Module.Finite ℝ S) (hS : ∀ y ∈ S, v y ∈ S) :
    Set.Finite {a : ℝ | ∃ (L : P →ₗ[ℝ] ℝ) (f : P), f ∈ S ∧ L f ≠ 0 ∧
      ∀ g, L (v g) = a * L g} := by
  let A : Module.End ℝ (Module.Dual ℝ S) := (v.restrict hS).dualMap
  apply A.finite_hasEigenvalue.subset
  rintro a ⟨L, f, hf, hne, hL⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := L.comp S.subtype)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · exact LinearMap.ext fun g => hL g.val
  · intro hz
    exact hne (DFunLike.congr_fun hz ⟨f, hf⟩)

/-- Even one sine multiplier has no nonzero finite-dimensional invariant space
of smooth periodic scalar fields. -/
theorem noModes_scalar : NoModes (mult (sn 0)) := by
  intro S hfin hS
  apply (Submodule.eq_bot_iff S).mpr
  intro f hf
  apply eval_ext
  intro x
  rw [map_zero]
  by_contra hx
  let line : ℝ → Point := fun t => Function.update x 0 t
  have hline : Continuous line :=
    (continuous_update (A := fun _ : Fin 3 => ℝ) 0).comp
      ((continuous_const (y := x)).prodMk continuous_id)
  have hx' : eval (line (x 0)) f ≠ 0 := by simpa [line] using hx
  have hs : {t | eval (line t) f ≠ 0} ∈ 𝓝 (x 0) :=
    ((smooth f).continuous.comp hline).continuousAt.eventually_ne hx'
  apply sin_image_infinite hs
  apply (finite_evaluation_values (mult (sn 0)) S hfin hS).subset
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(eval (line t)).toLinearMap, f, hf, ht, ?_⟩
  intro g
  change eval (line t) (sn 0 * g) = Real.sin t * eval (line t) g
  rw [map_mul, sn_eval, show line t 0 = t from Function.update_self ..]

/-- A separating family of equivariant linear maps into a space with no modes
transfers the property, even when the family is infinite. -/
theorem NoModes.of_separating {J : Type} (hw : NoModes w) (E : J → P →ₗ[ℝ] Q)
    (hsep : ∀ y, (∀ j, E j y = 0) → y = 0)
    (hact : ∀ y j, E j (v y) = w (E j y)) : NoModes v := by
  intro S hfin hS
  apply (Submodule.eq_bot_iff S).mpr
  intro y hy
  apply hsep y
  intro j
  have hmap : S.map (E j) = ⊥ := by
    apply hw _ (by infer_instance)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨v z, hS z hz, hact z j⟩
  exact (Submodule.eq_bot_iff _).mp hmap _ ⟨y, hy, rfl⟩

/-- No finiteness assumption on the index set or continuity of the embedding. -/
theorem noModes_of_embedding {J : Type} (e : P →ₗ[ℝ] (J → R)) (he : Function.Injective e)
    (h : ∀ y j, e (v y) j = sn 0 * e y j) : NoModes v := by
  refine noModes_scalar.of_separating (fun j : J => (LinearMap.proj j).comp e) ?_ h
  intro y hy
  apply he
  rw [map_zero]
  exact funext hy

/-- Multiplication by a common smooth coefficient in each field component. -/
def fieldMult (J : Type) (a : R) : Module.End ℝ (J → R) :=
  LinearMap.pi fun j => (mult a).comp (LinearMap.proj j)

@[simp] theorem fieldMult_apply {J : Type} (a : R) (f : J → R) (j : J) :
    fieldMult J a f j = a * f j := rfl

theorem noModes_fields (J : Type) : NoModes (fieldMult J (sn 0)) :=
  noModes_of_embedding (LinearMap.id : (J → R) →ₗ[ℝ] (J → R))
    Function.injective_id (fun _ _ => rfl)

theorem vanish_fields {J : Type} {F : V →ₗ[ℝ] (J → R)}
    (hl : Local u (fieldMult J (sn 0)) F) (hf : FiniteRange F) : F = 0 :=
  vanish (noModes_fields J) hl hf

/-! ## Differential operators

The following locality tests work for every smooth multiplier. The vanishing
criterion needs only the particular choice `sn 0`. -/

theorem Local.id (u : Module.End ℝ V) : Local u u LinearMap.id := commutes rfl

theorem Local.mulLeft (a b : R) : Local (mult a) (mult a) (mult b) := by
  apply commutes
  apply LinearMap.ext
  intro f
  exact mul_left_comm b a f

/-- The first commutator is precisely multiplication by the derivative of a. -/
theorem delta_d (a : R) (i : Fin 3) :
    delta (mult a) (mult a) (chart.d i).toLinearMap = mult (chart.d i a) := by
  apply LinearMap.ext
  intro f
  change chart.d i (a * f) - a * chart.d i f = chart.d i a * f
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_comm]

theorem Local.d (a : R) (i : Fin 3) :
    Local (mult a) (mult a) (chart.d i).toLinearMap := by
  apply of_delta
  rw [delta_d]
  exact mulLeft a _

/-- A list specifies the order of composition, outermost derivative first. -/
def partials : List (Fin 3) → Module.End ℝ R
  | [] => LinearMap.id
  | i :: is => (chart.d i).toLinearMap.comp (partials is)

theorem Local.partials (a : R) (is : List (Fin 3)) :
    Local (mult a) (mult a) (Contact.partials is) := by
  induction is with
  | nil => exact id _
  | cons i _ ih => exact (d a i).comp ih

/-- Arbitrary smooth coefficients, arbitrary finite derivative orders. -/
theorem Local.differential (a : R) {ι : Type} (s : Finset ι)
    (c : ι → R) (D : ι → List (Fin 3)) :
    Local (mult a) (mult a) (∑ j ∈ s, (mult (c j)).comp (Contact.partials (D j))) :=
  sum s _ fun j _ => (mulLeft a (c j)).comp (partials a (D j))

theorem Local.proj {J : Type} (a : R) (j : J) :
    Local (fieldMult J a) (mult a) (LinearMap.proj j) := commutes rfl

theorem Local.single {J : Type} [DecidableEq J] (a : R) (j : J) :
    Local (mult a) (fieldMult J a) (LinearMap.single ℝ (fun _ : J => R) j) := by
  apply commutes
  apply LinearMap.ext
  intro f
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [Pi.single_eq_of_ne h]

/-- A finite tuple of local components has a common finite commutator order. -/
theorem Local.of_components {J : Type} [Finite J] {a : R} {F : V →ₗ[ℝ] (J → R)}
    (h : ∀ j : J, Local u (mult a) ((LinearMap.proj j).comp F)) :
    Local u (fieldMult J a) F := by
  classical
  letI := Fintype.ofFinite J
  let G (j : J) := (LinearMap.single ℝ (fun _ : J => R) j).comp ((LinearMap.proj j).comp F)
  have he : F = ∑ j, G j := by
    apply LinearMap.ext
    intro x
    funext k
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single k]
    · simp [G]
    · intro j _ hj
      simp [G, Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  rw [he]
  exact sum _ _ fun j _ => (single a j).comp (h j)

/-- For a finite component system inside a larger field space it suffices
to check locality of each component in the ambient coordinates. -/
theorem Local.of_embedding {J : Type} [Finite J] {a : R} (e : P →ₗ[ℝ] (J → R))
    (he : Function.Injective e) (h : ∀ y j, e (v y) j = a * e y j)
    (hT : ∀ j : J, Local u (mult a) ((LinearMap.proj j).comp (e.comp T))) :
    Local u v T := by
  apply of_injective e he (w := fieldMult J a)
  · exact LinearMap.ext fun y => funext (h y)
  · exact of_components hT

#print axioms delta_comp
#print axioms Local.zero
#print axioms Local.commutes
#print axioms Local.of_delta
#print axioms Local.add
#print axioms Local.smul
#print axioms Local.sub
#print axioms Local.sum
#print axioms Local.comp
#print axioms Local.of_injective
#print axioms FiniteRange.delta
#print axioms vanish_of_commutes
#print axioms vanish
#print axioms sin_image_infinite
#print axioms finite_evaluation_values
#print axioms noModes_scalar
#print axioms NoModes.of_separating
#print axioms noModes_of_embedding
#print axioms noModes_fields
#print axioms vanish_fields
#print axioms Local.id
#print axioms Local.mulLeft
#print axioms delta_d
#print axioms Local.d
#print axioms Local.partials
#print axioms Local.differential
#print axioms Local.proj
#print axioms Local.single
#print axioms Local.of_components
#print axioms Local.of_embedding

end Contact
