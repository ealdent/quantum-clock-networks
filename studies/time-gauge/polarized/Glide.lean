import Allplaces
import Shift

/- **The Hilbert space of cylindrical gravitational waves with both polarizations.** The states with their lengths are completed. Moving in time is unitary. -/
namespace Glide
open Swaps Mirror Weave Entries Relations Conjugate Shift
open scoped ComplexConjugate InnerProductSpace

theorem back_back (q : State) : back (back q) = q := by
  obtain ⟨s, rfl⟩ := state_surjective q
  rw [back_state, back_state, bar_bar facing_facing]

theorem product_back (q r : State) : product (back q) (back r) = conj (product q r) := by
  obtain ⟨s, rfl⟩ := state_surjective q
  obtain ⟨t, rfl⟩ := state_surjective r
  exact meet_bar s t

/-- The states made from the vacuum by finitely many letters. -/
def Waves : Type := State

noncomputable instance : AddCommGroup Waves := inferInstanceAs (AddCommGroup State)
noncomputable instance : Module ℂ Waves := inferInstanceAs (Module ℂ State)

/-- The scalar product, before it is known that only zero has the length zero. -/
noncomputable def before : PreInnerProductSpace.Core ℂ State where
  inner q r := product (back q) r
  conj_inner_symm q r := by rw [← product_back, back_back, product_comm]
  re_inner_nonneg q := by
    obtain ⟨s, rfl⟩ := state_surjective q
    exact Nearby.nonneg s
  add_left p q r := by rw [map_add, map_add, LinearMap.add_apply]
  smul_left q r k := by rw [map_smulₛₗ, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- **Only zero has the length zero.** -/
theorem definite {q : State} (h : product (back q) q = 0) : q = 0 := by
  have z : ∀ r, product r q = 0 := fun r => by
    have c := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ State _ _ _ before (back r) q
    have a : @inner ℂ State before.toInner (back r) q = product r q := by
      change product (back (back r)) q = _
      rw [back_back]
    have b : @inner ℂ State before.toInner q (back r) = conj (product r q) := by
      change product (back q) (back r) = _
      rw [product_back, product_comm]
    have e : @inner ℂ State before.toInner q q = 0 := h
    rw [a, b, e, map_zero, mul_zero, RCLike.norm_conj] at c
    exact norm_eq_zero.mp (mul_self_eq_zero.mp (le_antisymm c (mul_self_nonneg _)))
  obtain ⟨s, rfl⟩ := state_surjective q
  refine (Submodule.Quotient.mk_eq_zero voids).mpr fun t => ?_
  exact z (state t)

noncomputable def core : InnerProductSpace.Core ℂ Waves := { before with definite := fun _ h => definite h }

noncomputable instance : NormedAddCommGroup Waves := @InnerProductSpace.Core.toNormedAddCommGroup ℂ Waves _ _ _ core
noncomputable instance : InnerProductSpace ℂ Waves := InnerProductSpace.ofCore core

theorem inner_eq (q r : Waves) : ⟪q, r⟫_ℂ = product (back q) r := rfl

/-- **The Hilbert space.** -/
abbrev Space := UniformSpace.Completion Waves

noncomputable instance : InnerProductSpace ℂ Space := Allplaces.space Waves

/-- A state made by finitely many letters, as a member of the Hilbert space. -/
noncomputable def into : Waves →ₗᵢ[ℂ] Space := UniformSpace.Completion.toComplₗᵢ

theorem into_dense : DenseRange into := UniformSpace.Completion.denseRange_coe

/-- The operator `T₊^{ab}(z)` puts a letter in front. -/
noncomputable def create (a b : Bool) (z : Right) : Waves →ₗ[ℂ] Waves := entry a b z

/-- The operator `T₋^{ab}(y)` takes a letter away. -/
noncomputable def remove (a b : Bool) (y : Right) : Waves →ₗ[ℂ] Waves := lower a b y

/-- **`T₋^{ab}` at the reflected point is the adjoint of `T₊^{ab}`.** -/
theorem adjoint (a b : Bool) (z : Right) (q r : Waves) : ⟪create a b z q, r⟫_ℂ = ⟪q, remove a b z.bar r⟫_ℂ := by
  have h : ∀ q r : State, product (back (entry a b z q)) r = product (back q) (lower a b z.bar r) := fun q r => by rw [back_entry, product_entry]
  exact h q r

/-- Going on in time by `t`. -/
def later (t : ℝ) : Ahead := ⟨t * Complex.I, by simp⟩

theorem later_bar (t : ℝ) : (later t).bar = later (-t) := Subtype.ext (by simp [later, Ahead.bar])

theorem later_add (s t : ℝ) (q : State) : move (later s) (move (later t) q) = move (later (s + t)) q := by
  rw [move_add]
  congr 2
  refine Subtype.ext ?_
  simp only [later]
  push_cast
  ring

theorem later_zero (q : State) : move (later 0) q = q := by
  have : later 0 = ⟨0, le_rfl⟩ := Subtype.ext (by simp [later])
  rw [this, move_zero]

/-- A state with all points moved by `k`, as a map of the space of states with lengths. -/
noncomputable def slide (k : Ahead) : Waves →ₗ[ℂ] Waves := move k

/-- **Going on in time keeps all overlaps.** -/
theorem later_inner (t : ℝ) (q r : Waves) : ⟪slide (later t) q, slide (later t) r⟫_ℂ = ⟪q, r⟫_ℂ := by
  have h : ∀ q r : State, product (back (move (later t) q)) (move (later t) r) = product (back q) r := fun q r => by rw [back_move, later_bar, product_move, later_add, neg_add_cancel, later_zero]
  exact h q r

/-- Going on in time, on the states made by finitely many letters. -/
noncomputable def pass (t : ℝ) : Waves →ₗᵢ[ℂ] Waves := LinearMap.isometryOfInner (slide (later t)) (later_inner t)

theorem pass_eq (t : ℝ) (q : Waves) : pass t q = move (later t) q := rfl

/-- Every map of the states made by finitely many letters that keeps lengths has a continuation to the Hilbert space. -/
theorem extends_to (g : Waves →ₗᵢ[ℂ] Waves) : ∃ f : Space →ₗᵢ[ℂ] Space, ∀ q, f (into q) = into (g q) := by
  let h : Waves →L[ℂ] Space := (into.comp g).toContinuousLinearMap
  let e : Waves →L[ℂ] Space := into.toContinuousLinearMap
  have ind : IsUniformInducing e := into.isometry.isUniformInducing
  let f := h.extend e into_dense ind
  have on : ∀ q, f (into q) = into (g q) := fun q => ContinuousLinearMap.extend_eq h e into_dense ind q
  refine ⟨⟨f.toLinearMap, fun x => ?_⟩, on⟩
  refine into_dense.induction_on (p := fun x => ‖f x‖ = ‖x‖) x (isClosed_eq (by fun_prop) (by fun_prop)) fun q => ?_
  show ‖f (into q)‖ = ‖into q‖
  rw [on, into.norm_map, g.norm_map, into.norm_map]

/-- **Going on in time**, on the whole Hilbert space. -/
noncomputable def time (t : ℝ) : Space →ₗᵢ[ℂ] Space := (extends_to (pass t)).choose

theorem time_into (t : ℝ) (q : Waves) : time t (into q) = into (pass t q) := (extends_to (pass t)).choose_spec q

/-- Two continuous maps that agree on the states made by finitely many letters are equal. -/
theorem same {f g : Space → Space} (hf : Continuous f) (hg : Continuous g) (h : ∀ q, f (into q) = g (into q)) (x : Space) : f x = g x :=
  into_dense.induction_on (p := fun x => f x = g x) x (isClosed_eq hf hg) h

theorem time_zero (x : Space) : time 0 x = x := same (time 0).continuous continuous_id (fun q => by rw [time_into, pass_eq, later_zero]; rfl) x

theorem time_add (s t : ℝ) (x : Space) : time (s + t) x = time s (time t x) :=
  same (time _).continuous ((time s).continuous.comp (time t).continuous) (fun q => by
    show time (s + t) (into q) = time s (time t (into q))
    rw [time_into, time_into, time_into]
    exact congrArg into (later_add s t q).symm) x

/-- The vacuum. -/
noncomputable def empty : Waves := vac

/-- **The vacuum does not change.** -/
theorem pass_empty (t : ℝ) : pass t empty = empty := move_vac _

theorem empty_length : ‖empty‖ = 1 := by
  have : ⟪empty, empty⟫_ℂ = 1 := by
    rw [inner_eq]
    change product (back vac) vac = 1
    rw [back_vac, vac, product_state, meet_bare, close_bare]
  have e := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) empty
  rw [this] at e
  have : ‖empty‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact e.symm)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

/-- **Going on in time moves the operators**, here by `t` along the imaginary axis of `z`. -/
theorem pass_create (t : ℝ) (a b : Bool) (z : Right) (q : Waves) : pass t (create a b z q) = create a b (shifted (later t) z) (pass t q) := move_entry _ a b z q

#print axioms back_back
#print axioms product_back
#print axioms definite
#print axioms inner_eq
#print axioms into_dense
#print axioms adjoint
#print axioms later_bar
#print axioms later_add
#print axioms later_zero
#print axioms later_inner
#print axioms pass_eq
#print axioms extends_to
#print axioms time_into
#print axioms same
#print axioms time_zero
#print axioms time_add
#print axioms pass_empty
#print axioms empty_length
#print axioms pass_create
end Glide
