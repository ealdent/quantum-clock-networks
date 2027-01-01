import Slice
import Line
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic

/- Operators on two parts of any size, for the constraints of a theory in
   which all coordinates are on the same footing. -/
namespace Covariance
open Module Spacetime Slice
open scoped TensorProduct ContDiff

/-! ## Operators without interaction -/

variable (A B : Type*) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

/-- Operators that act on each part separately. -/
def separate : Submodule ℝ (Module.End ℂ (A ⊗[ℂ] B)) where
  carrier := {T | ∃ (a : Module.End ℂ A) (b : Module.End ℂ B), T = a.rTensor B + b.lTensor A}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by rw [LinearMap.rTensor_add, LinearMap.lTensor_add]; abel⟩
  smul_mem' := by
    rintro r _ ⟨a, b, rfl⟩
    refine ⟨(r : ℂ) • a, (r : ℂ) • b, ?_⟩
    rw [LinearMap.rTensor_smul, LinearMap.lTensor_smul, ← smul_add]
    ext; rfl

variable {A B}

/-- Their commutators do too. -/
theorem separate_comm {S T : Module.End ℂ (A ⊗[ℂ] B)} (hS : S ∈ separate A B) (hT : T ∈ separate A B) :
    S * T - T * S ∈ separate A B := by
  obtain ⟨a, b, rfl⟩ := hS
  obtain ⟨c, d, rfl⟩ := hT
  refine ⟨a * c - c * a, b * d - d * b, ?_⟩
  apply TensorProduct.ext'
  intro x y
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, map_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- The constraints in which the parts do not interact. -/
def idle {V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : V →ₗ[ℝ] Module.End ℂ (A ⊗[ℂ] B)) :
    Submodule ℝ V := (separate A B).comap ρ

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ} {C : Region ℝ R n}

/-- **All coordinates on the same footing: no interaction, or at least n.**
    There is a constraint for each vector field on an n-dimensional
    spacetime, and commutators of constraints are the constraints of the
    commutators, up to terms in which the parts do not interact. -/
theorem covariance (ρ : (Fin n → R) →ₗ[ℝ] Module.End ℂ (A ⊗[ℂ] B))
    (rep : ∀ X Y, ρ X * ρ Y - ρ Y * ρ X - ρ (bracket C X Y) ∈ separate A B) :
    idle ρ = ⊤ ∨ (n : Cardinal) ≤ Module.rank ℝ ((Fin n → R) ⧸ idle ρ) := by
  refine or_iff_not_imp_left.mpr fun h => least (C := C) (fun X hX Y hY => ?_) h
  have := (separate A B).sub_mem (separate_comm hX hY) (rep X Y)
  rwa [sub_sub_cancel] at this

theorem idle_closed {ρ : (Fin n → R) →ₗ[ℝ] Module.End ℂ (A ⊗[ℂ] B)}
    (rep : ∀ X Y, ρ X * ρ Y - ρ Y * ρ X - ρ (bracket C X Y) ∈ separate A B) : Closed C (idle ρ) :=
  fun X hX Y hY => by
    have := (separate A B).sub_mem (separate_comm hX hY) (rep X Y)
    rwa [sub_sub_cancel] at this

/-- **General relativity on a slice, without the disputed commutator.** The
    only commutators used are those with movements within the slice. -/
theorem relativity {q : Fin n → Fin n → R} (ρ : ((Fin n → R) × R) →ₗ[ℝ] Module.End ℂ (A ⊗[ℂ] B))
    (rep : ∀ ξ b, ρ (ξ, 0) * ρ b - ρ b * ρ (ξ, 0) - ρ (dirac C q (ξ, 0) b) ∈ separate A B) :
    idle ρ = ⊤ ∨ (n : Cardinal) ≤ Module.rank ℝ (((Fin n → R) × R) ⧸ idle ρ) := by
  refine or_iff_not_imp_left.mpr fun h => space (C := C) (q := q) (fun ξ hξ b hb => ?_) h
  have := (separate A B).sub_mem (separate_comm hξ hb) (rep ξ b)
  rwa [sub_sub_cancel] at this

/-- **With it: at least the dimension of spacetime.** -/
theorem relativity_full {q : Fin n → Fin n → R} (pos : 0 < n)
    (metric : ∀ p : R →ₐ[ℝ] ℝ, ∃ i j, p (q i j) ≠ 0)
    (ρ : ((Fin n → R) × R) →ₗ[ℝ] Module.End ℂ (A ⊗[ℂ] B))
    (rep : ∀ a b, ρ a * ρ b - ρ b * ρ a - ρ (dirac C q a b) ∈ separate A B) :
    idle ρ = ⊤ ∨ ((n + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ (((Fin n → R) × R) ⧸ idle ρ) := by
  refine or_iff_not_imp_left.mpr fun h => spacetime (C := C) (q := q) (fun a ha b hb => ?_) pos metric h
  have := (separate A B).sub_mem (separate_comm ha hb) (rep a b)
  rwa [sub_sub_cancel] at this

/-- **A single time is possible only without space.** If there is exactly
    one independent interaction, spacetime has at most one dimension. -/
theorem time_alone (ρ : (Fin n → R) →ₗ[ℝ] Module.End ℂ (A ⊗[ℂ] B))
    (rep : ∀ X Y, ρ X * ρ Y - ρ Y * ρ X - ρ (bracket C X Y) ∈ separate A B)
    (one : finrank ℝ ((Fin n → R) ⧸ idle ρ) = 1) : n ≤ 1 := by
  rcases covariance ρ rep with e | e
  · haveI : Subsingleton ((Fin n → R) ⧸ idle ρ) := Submodule.subsingleton_quotient_iff_eq_top.mpr e
    rw [finrank_zero_of_subsingleton] at one
    exact absurd one zero_ne_one
  · rw [rank_eq_one_iff_finrank_eq_one.mpr one] at e
    exact_mod_cast e

/-- The same on a slice: the slice has no dimensions, so there is no space. -/
theorem no_space {q : Fin n → Fin n → R} (metric : ∀ p : R →ₐ[ℝ] ℝ, ∃ i j, p (q i j) ≠ 0)
    (ρ : ((Fin n → R) × R) →ₗ[ℝ] Module.End ℂ (A ⊗[ℂ] B))
    (rep : ∀ a b, ρ a * ρ b - ρ b * ρ a - ρ (dirac C q a b) ∈ separate A B)
    (one : finrank ℝ (((Fin n → R) × R) ⧸ idle ρ) = 1) : n = 0 := by
  by_contra ne
  rcases relativity_full (Nat.pos_of_ne_zero ne) metric ρ rep with e | e
  · haveI : Subsingleton (((Fin n → R) × R) ⧸ idle ρ) := Submodule.subsingleton_quotient_iff_eq_top.mpr e
    rw [finrank_zero_of_subsingleton] at one
    exact absurd one zero_ne_one
  · rw [rank_eq_one_iff_finrank_eq_one.mpr one] at e
    have : n + 1 ≤ 1 := by exact_mod_cast e
    omega

/-! ## Smooth functions -/

/-- The smooth functions on n-dimensional space. -/
def Smooth (n : ℕ) : Subalgebra ℝ ((Fin n → ℝ) → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' := fun {f g} hf hg => by
    have hf : ContDiff ℝ ∞ f := hf
    exact hf.mul hg
  add_mem' := fun {f g} hf hg => by
    have hf : ContDiff ℝ ∞ f := hf
    exact hf.add hg
  algebraMap_mem' := fun c => (contDiff_const : ContDiff ℝ ∞ fun _ : Fin n → ℝ => c)

theorem smooth (f : Smooth n) : ContDiff ℝ ∞ f.1 := f.2
theorem diff (f : Smooth n) (a : Fin n → ℝ) : DifferentiableAt ℝ f.1 a :=
  (smooth f).differentiable (by simp) a

/-- The derivative along a coordinate. -/
noncomputable def partial_ (n : ℕ) (i : Fin n) : Derivation ℝ (Smooth n) (Smooth n) :=
  Derivation.mk'
    { toFun := fun f => ⟨fun a => fderiv ℝ f.1 a (Pi.single i 1),
        ((smooth f).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const⟩
      map_add' := fun f g => Subtype.ext <| funext fun a => by
        show fderiv ℝ (f.1 + g.1) a _ = _
        rw [fderiv_add (diff f a) (diff g a)]; rfl
      map_smul' := fun c f => Subtype.ext <| funext fun a => by
        show fderiv ℝ (c • f.1) a _ = _
        rw [fderiv_const_smul (diff f a)]; rfl }
    fun f g => Subtype.ext <| funext fun a => by
      show fderiv ℝ (f.1 * g.1) a _ = f.1 a * fderiv ℝ g.1 a _ + g.1 a * fderiv ℝ f.1 a _
      rw [fderiv_mul (diff f a) (diff g a)]; rfl

/-- Space with its coordinates and derivatives. -/
noncomputable def space (n : ℕ) : Region ℝ (Smooth n) n where
  d := partial_ n
  x := fun i => ⟨fun a => a i, (contDiff_apply ℝ ℝ i : ContDiff ℝ ∞ fun a : Fin n → ℝ => a i)⟩
  dx := fun i j => Subtype.ext <| funext fun a => by
    show fderiv ℝ (fun a : Fin n → ℝ => a j) a (Pi.single i 1) = _
    rw [show (fun a : Fin n → ℝ => a j) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)
      from rfl, ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]; rfl

/-- A value for every smooth function that respects sums and products is
    the value at a point. -/
theorem at_point (p : Smooth n →ₐ[ℝ] ℝ) : ∃ a : Fin n → ℝ, ∀ f, p f = f.1 a := by
  refine ⟨fun i => p ((space n).x i), fun f => ?_⟩
  by_contra ne
  let c : ℝ → Smooth n := algebraMap ℝ (Smooth n)
  let g : Smooth n := (f - c (p f)) * (f - c (p f)) +
    ∑ i, ((space n).x i - c (p ((space n).x i))) * ((space n).x i - c (p ((space n).x i)))
  have pg : p g = 0 := by
    have pc : ∀ r, p (c r) = r := fun r => AlgHom.commutes p r
    simp only [g, map_add, map_mul, map_sub, map_sum, pc, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
  have val : ∀ a, g.1 a = (f.1 a - p f) * (f.1 a - p f) +
      ∑ i, (a i - p ((space n).x i)) * (a i - p ((space n).x i)) := fun a => by
    have h : (∑ i, ((space n).x i - c (p ((space n).x i))) * ((space n).x i - c (p ((space n).x i)))).1 a =
        ∑ i, (a i - p ((space n).x i)) * (a i - p ((space n).x i)) := by
      rw [show ∀ s : Smooth n, s.1 a = ((Pi.evalAlgHom ℝ (fun _ : Fin n → ℝ => ℝ) a).comp (Smooth n).val) s
        from fun _ => rfl, map_sum]
      rfl
    show (f.1 a - p f) * (f.1 a - p f) + _ = _
    rw [h]
  have posg : ∀ a, 0 < g.1 a := fun a => by
    rw [val]
    have s0 : 0 ≤ ∑ i, (a i - p ((space n).x i)) * (a i - p ((space n).x i)) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases s0.eq_or_lt with e | e
    · have all := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp e.symm
      have : a = fun i => p ((space n).x i) := funext fun i =>
        sub_eq_zero.mp (mul_self_eq_zero.mp (all i (Finset.mem_univ i)))
      rw [← e, add_zero, this]
      exact mul_self_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) e
  let h : Smooth n := ⟨fun a => (g.1 a)⁻¹, (smooth g).inv fun a => (posg a).ne'⟩
  have one : g * h = 1 := Subtype.ext <| funext fun a => mul_inv_cancel₀ (posg a).ne'
  have := congrArg p one
  rw [map_mul, pg, zero_mul, map_one] at this
  exact zero_ne_one this

/-- **Exactly n: what can be told is a point of spacetime.** If the number
    of independent interactions is the least possible, there is a point such
    that the parts do not interact in a constraint exactly when it leaves
    the point where it is. -/
theorem event (pos : 0 < n) (ρ : (Fin n → Smooth n) →ₗ[ℝ] Module.End ℂ (A ⊗[ℂ] B))
    (rep : ∀ X Y, ρ X * ρ Y - ρ Y * ρ X - ρ (bracket (space n) X Y) ∈ separate A B)
    (h : finrank ℝ ((Fin n → Smooth n) ⧸ idle ρ) = n) :
    ∃ a : Fin n → ℝ, ∀ X, ρ X ∈ separate A B ↔ ∀ i, (X i).1 a = 0 := by
  obtain ⟨p, hp⟩ := point (idle_closed rep) pos h
  obtain ⟨a, ha⟩ := at_point p
  exact ⟨a, fun X => (hp X).trans (forall_congr' fun i => by rw [ha])⟩

/-! ## An example that reaches the least number -/

/-- Polynomials in the coordinates. -/
noncomputable def polys (n : ℕ) : Region ℝ (MvPolynomial (Fin n) ℝ) n where
  d := MvPolynomial.pderiv
  x := MvPolynomial.X
  dx := fun i j => by
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    exact if_congr eq_comm rfl rfl

theorem polys_flat (i j : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    (polys n).d i ((polys n).d j f) = (polys n).d j ((polys n).d i f) := by
  show MvPolynomial.pderiv i (MvPolynomial.pderiv j f) = MvPolynomial.pderiv j (MvPolynomial.pderiv i f)
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp =>
    have c : ∀ a b : Fin n, MvPolynomial.pderiv a ((Pi.single b (1 : MvPolynomial (Fin n) ℝ) :
        Fin n → MvPolynomial (Fin n) ℝ) l) = 0 := fun a b => by
      rw [Pi.single_apply]; split_ifs <;> simp
    simp only [Derivation.leibniz, map_add, MvPolynomial.pderiv_X, smul_eq_mul, hp, c]
    ring

/-- Linear functions on the polynomials, and one more number. -/
abbrev Field_ (n : ℕ) := (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℂ) × ℂ

/-- The derivative along X as a linear map. -/
noncomputable def move (X : Fin n → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun := along (polys n) X
  map_add' := along_add _ X
  map_smul' := along_smul _ X

/-- The value at a point, as a complex number. -/
noncomputable def value (a : Fin n → ℝ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℂ :=
  Complex.ofRealCLM.toLinearMap ∘ₗ (MvPolynomial.aeval a).toLinearMap

/-- A constraint moves the first part along X. -/
noncomputable def carry (X : Fin n → MvPolynomial (Fin n) ℝ) : Module.End ℂ (Field_ n) where
  toFun v := (-(v.1 ∘ₗ move X), 0)
  map_add' v w := by simp [LinearMap.add_comp, add_comm]
  map_smul' c v := by simp [LinearMap.smul_comp]

/-- And it moves the point a at which the second part is met. -/
noncomputable def meet (a : Fin n → ℝ) (X : Fin n → MvPolynomial (Fin n) ℝ) : Module.End ℂ (Field_ n) where
  toFun v := (v.2 • (value a ∘ₗ move X), 0)
  map_add' v w := by simp [add_smul]
  map_smul' c v := by simp [mul_smul]

/-- The two states of the second part, with opposite signs. -/
def sign : Module.End ℂ (ℂ × ℂ) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

theorem move_add (X Y : Fin n → MvPolynomial (Fin n) ℝ) : move (X + Y) = move X + move Y :=
  LinearMap.ext fun f => add_along _ X Y f
theorem move_smul (c : ℝ) (X : Fin n → MvPolynomial (Fin n) ℝ) : move (c • X) = c • move X :=
  LinearMap.ext fun f => csmul_along _ X c f

/-- The constraints: a system with two states that meets the first part at
    the point a. -/
noncomputable def meeting (a : Fin n → ℝ) :
    (Fin n → MvPolynomial (Fin n) ℝ) →ₗ[ℝ] Module.End ℂ (Field_ n ⊗[ℂ] (ℂ × ℂ)) where
  toFun X := (carry X).rTensor (ℂ × ℂ) + TensorProduct.map (meet a X) sign
  map_add' X Y := by
    have h1 : carry (X + Y) = carry X + carry Y := LinearMap.ext fun v => by
      simp [carry, move_add, LinearMap.comp_add, add_comm]
    have h2 : meet a (X + Y) = meet a X + meet a Y := LinearMap.ext fun v => by
      simp [meet, move_add, LinearMap.comp_add]
    rw [h1, h2, LinearMap.rTensor_add, TensorProduct.map_add_left]; abel
  map_smul' c X := by
    have h1 : carry (c • X) = (c : ℂ) • carry X := LinearMap.ext fun v => by
      refine Prod.ext (LinearMap.ext fun f => ?_) (by simp [carry])
      simp [carry, move_smul]
    have h2 : meet a (c • X) = (c : ℂ) • meet a X := LinearMap.ext fun v => by
      refine Prod.ext (LinearMap.ext fun f => ?_) (by simp [meet])
      simp [meet, move_smul]; ring
    rw [h1, h2, LinearMap.rTensor_smul, TensorProduct.map_smul_left, ← smul_add]
    exact LinearMap.ext fun _ => rfl

theorem meeting_tmul (a : Fin n → ℝ) (X : Fin n → MvPolynomial (Fin n) ℝ) (v : Field_ n) (b : ℂ × ℂ) :
    meeting a X (v ⊗ₜ b) = carry X v ⊗ₜ b + meet a X v ⊗ₜ sign b := rfl

/-- Their commutators are the constraints of the commutators. -/
theorem meeting_rep (a : Fin n → ℝ) (X Y : Fin n → MvPolynomial (Fin n) ℝ) :
    meeting a X * meeting a Y - meeting a Y * meeting a X = meeting a (bracket (polys n) X Y) := by
  have com : move (bracket (polys n) X Y) = move X ∘ₗ move Y - move Y ∘ₗ move X :=
    LinearMap.ext fun f => is_commutator (polys n) polys_flat X Y f
  have z : ∀ X v, (v : Field_ n).2 = 0 → meet a X v = 0 := fun X v h => by simp [meet, h]
  have h1 : carry (bracket (polys n) X Y) = carry X * carry Y - carry Y * carry X :=
    LinearMap.ext fun v => by
      refine Prod.ext (LinearMap.ext fun f => ?_) (by simp [carry])
      simp [carry, com]
  have h2 : meet a (bracket (polys n) X Y) = carry X * meet a Y - carry Y * meet a X :=
    LinearMap.ext fun v => by
      refine Prod.ext (LinearMap.ext fun f => ?_) (by simp [carry, meet])
      simp [carry, meet, com]; ring
  apply TensorProduct.ext'
  intro v b
  simp only [LinearMap.sub_apply, Module.End.mul_apply, meeting_tmul, map_add, h1, h2,
    TensorProduct.sub_tmul, z _ (carry _ _) rfl, z _ (meet _ _ _) rfl, TensorProduct.zero_tmul, add_zero]
  abel

/-- **The least number is reached.** The parts of this example do not
    interact in a constraint exactly when it leaves the point a where it
    is, and the number of independent interactions is n. -/
theorem reached (a : Fin n → ℝ) :
    (∀ X, meeting a X ∈ separate (Field_ n) (ℂ × ℂ) ↔ ∀ i, MvPolynomial.aeval a (X i) = (0 : ℝ)) ∧
      finrank ℝ ((Fin n → MvPolynomial (Fin n) ℝ) ⧸ idle (meeting a)) = n := by
  have iff : ∀ X, meeting a X ∈ separate (Field_ n) (ℂ × ℂ) ↔ ∀ i, MvPolynomial.aeval a (X i) = (0 : ℝ) := by
    intro X
    constructor
    · rintro ⟨s, t, h⟩ i
      -- compare the two states of the second part
      let e : ∀ _ : ℂ × ℂ →ₗ[ℂ] ℂ, Field_ n ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] Field_ n := fun l =>
        (TensorProduct.rid ℂ (Field_ n)).toLinearMap ∘ₗ l.lTensor (Field_ n)
      have ev : ∀ l v b, e l (v ⊗ₜ b) = l b • v := fun l v b => by simp [e]
      have o := LinearMap.congr_fun h (((0, 1) : Field_ n) ⊗ₜ ((1, 0) : ℂ × ℂ))
      have w := LinearMap.congr_fun h (((0, 1) : Field_ n) ⊗ₜ ((0, 1) : ℂ × ℂ))
      rw [meeting_tmul, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] at o w
      have o := congrArg (e (LinearMap.fst ℂ ℂ ℂ)) o
      have w := congrArg (e (LinearMap.snd ℂ ℂ ℂ)) w
      simp only [map_add, ev, sign, LinearMap.prodMap_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.id_apply, LinearMap.neg_apply, one_smul, neg_smul] at o w
      have d : (2 : ℂ) • meet a X (0, 1) = ((t (1, 0)).1 - (t (0, 1)).2) • ((0, 1) : Field_ n) := by
        rw [sub_smul, two_smul]
        have := congrArg₂ (· - ·) o w
        simp only at this
        rw [add_sub_add_left_eq_sub, sub_neg_eq_add] at this
        rw [← sub_eq_zero] at this ⊢
        rw [← this]; abel
      have s2 := congrArg Prod.snd d
      have : (t (1, 0)).1 - (t (0, 1)).2 = 0 := by simpa [meet] using s2.symm
      rw [this, zero_smul] at d
      have d := (smul_eq_zero.mp d).resolve_left two_ne_zero
      have := LinearMap.congr_fun (congrArg Prod.fst d) (MvPolynomial.X i)
      have m : move X (MvPolynomial.X i) = X i := along_x (polys n) X i
      simpa [meet, value, m] using this
    · intro h
      refine ⟨carry X, 0, ?_⟩
      have : meet a X = 0 := LinearMap.ext fun v => by
        refine Prod.ext (LinearMap.ext fun f => ?_) rfl
        have : MvPolynomial.aeval a (along (polys n) X f) = (0 : ℝ) := by
          rw [along, map_sum]
          exact Finset.sum_eq_zero fun j _ => by rw [map_mul, h j, zero_mul]
        have m : move X f = along (polys n) X f := rfl
        simp [meet, value, m, this]
      show (carry X).rTensor _ + TensorProduct.map (meet a X) sign = _
      rw [this, TensorProduct.map_zero_left, LinearMap.lTensor_zero]
  refine ⟨iff, ?_⟩
  have : idle (meeting a) = vanishing ℝ n (RingHom.ker (MvPolynomial.aeval (R := ℝ) a)) := by
    ext X
    exact (iff X).trans (forall_congr' fun i => (RingHom.mem_ker).symm)
  rw [this]
  exact (stay (polys n) (MvPolynomial.aeval a)).2

/-- **Points of a spacetime with two or more dimensions have no order.**
    Every rule that finds a middle one of three points changes its answer
    under arbitrarily small changes of the points. -/
theorem no_line (h : 2 ≤ n) (M : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Prop) :
    ¬ Line.Steady (fun x y => x ≠ y) M := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have ij : i ≠ j := by simp [i, j]
  refine Line.no_sheet (fun t : ℝ × ℝ => fun l => if l = i then t.1 else if l = j then t.2 else 0) ?_
    fun s t => ?_
  · refine continuous_pi fun l => ?_
    split_ifs
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  · refine not_congr ⟨fun e => ?_, fun e => by rw [e]⟩
    refine Prod.ext ?_ ?_
    · simpa using congrFun e i
    · simpa [ij.symm] using congrFun e j

#print axioms separate_comm
#print axioms covariance
#print axioms idle_closed
#print axioms relativity
#print axioms relativity_full
#print axioms time_alone
#print axioms no_space
#print axioms at_point
#print axioms event
#print axioms polys_flat
#print axioms meeting_rep
#print axioms reached
#print axioms no_line
end Covariance
