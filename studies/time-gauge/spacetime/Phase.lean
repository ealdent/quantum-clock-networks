import Model
import Covariance
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.Pi

/- Two parts with this pattern of interactions. The first part is somewhere
   in spacetime. The second has two states, and the phase between them
   depends on the interval between the first part and one point. -/
namespace Phase
open Arise Light MvPolynomial
open scoped TensorProduct

section general
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Module ℝ G]
  (μ : G →ₗ[ℝ] Module.End ℝ (ι → ℝ)) {b : G →ₗ[ℝ] G →ₗ[ℝ] G}

/-! ## Motions as derivatives of functions -/

/-- A linear function of the coordinates, as a polynomial. -/
noncomputable def lin : ((ι → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] MvPolynomial ι ℝ where
  toFun f := ∑ j, f (Pi.single j 1) • X j
  map_add' f g := by simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp only [LinearMap.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

theorem lin_apply (f : (ι → ℝ) →ₗ[ℝ] ℝ) : lin f = ∑ j, f (Pi.single j 1) • X j := rfl

theorem coords (f : (ι → ℝ) →ₗ[ℝ] ℝ) : f = ∑ j, f (Pi.single j 1) • (LinearMap.proj j : (ι → ℝ) →ₗ[ℝ] ℝ) := by
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  show f (Pi.single i 1) = (∑ j, f (Pi.single j 1) • (LinearMap.proj j : (ι → ℝ) →ₗ[ℝ] ℝ)) (Pi.single i 1)
  rw [LinearMap.sum_apply, Finset.sum_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
  simp

theorem lin_eval (f : (ι → ℝ) →ₗ[ℝ] ℝ) (w : ι → ℝ) : eval w (lin f) = f w := by
  conv_rhs => rw [coords f]
  rw [lin_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_eval, eval_X]; rfl

/-- The derivative along the motion x. -/
noncomputable def along (x : G) : Derivation ℝ (MvPolynomial ι ℝ) (MvPolynomial ι ℝ) :=
  mkDerivation ℝ fun i => -lin (LinearMap.proj i ∘ₗ μ x)

theorem along_X (x : G) (i : ι) : along μ x (X i) = -lin (LinearMap.proj i ∘ₗ μ x) := mkDerivation_X ..

theorem along_lin (x : G) (f : (ι → ℝ) →ₗ[ℝ] ℝ) : along μ x (lin f) = -lin (f ∘ₗ μ x) := by
  have e : f ∘ₗ μ x = ∑ j, f (Pi.single j 1) • ((LinearMap.proj j : (ι → ℝ) →ₗ[ℝ] ℝ) ∘ₗ μ x) :=
    LinearMap.ext fun w => by
      conv_lhs => rw [LinearMap.comp_apply, coords f]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [e, lin_apply, map_sum, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Derivation.map_smul, along_X, map_smul, smul_neg]

theorem along_add (x y : G) : along μ (x + y) = along μ x + along μ y := by
  refine derivation_ext fun i => ?_
  rw [Derivation.add_apply, along_X, along_X, along_X, map_add, LinearMap.comp_add, map_add, neg_add]

theorem along_smul (c : ℝ) (x : G) : along μ (c • x) = c • along μ x := by
  refine derivation_ext fun i => ?_
  rw [Derivation.smul_apply, along_X, along_X, map_smul, LinearMap.comp_smul, map_smul, smul_neg]

/-- These derivatives have the commutators of the motions. -/
theorem along_comm (rep : ∀ x y, μ (b x y) = μ x * μ y - μ y * μ x) (x y : G) (f : MvPolynomial ι ℝ) :
    along μ (b x y) f = along μ x (along μ y f) - along μ y (along μ x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; abel
  | mul_X p i hp =>
    have h : along μ (b x y) (X i) = along μ x (along μ y (X i)) - along μ y (along μ x (X i)) := by
      rw [along_X, along_X, along_X, map_neg, map_neg, along_lin, along_lin, neg_neg, neg_neg, ← map_sub, ← map_neg,
        rep]
      congr 1
      exact LinearMap.ext fun w => by simp
    simp only [Derivation.leibniz, smul_eq_mul, hp, h, map_add]
    ring

/-! ## The two parts -/

/-- Complex functions of the coordinates. -/
abbrev Fun (ι : Type*) := ℂ ⊗[ℝ] MvPolynomial ι ℝ

/-- The derivative along x. -/
noncomputable def shift (x : G) : Module.End ℂ (Fun ι) := ((along μ x).toLinearMap).baseChange ℂ

/-- Multiplication by i times a function. -/
noncomputable def twist : MvPolynomial ι ℝ →ₗ[ℝ] Module.End ℂ (Fun ι) where
  toFun f := Complex.I • (LinearMap.mulLeft ℝ f).baseChange ℂ
  map_add' f g := by
    rw [← smul_add, ← LinearMap.baseChange_add]
    congr 2; exact LinearMap.ext fun h => add_mul f g h
  map_smul' c f := by
    rw [RingHom.id_apply, smul_comm c, ← LinearMap.baseChange_smul]
    congr 2; exact LinearMap.ext fun h => smul_mul_assoc c f h

omit [Fintype ι] [DecidableEq ι] in
theorem twist_tmul (f g : MvPolynomial ι ℝ) (z : ℂ) : twist f (z ⊗ₜ g) = (Complex.I * z) ⊗ₜ (f * g) := by
  show Complex.I • (z ⊗ₜ[ℝ] (f * g)) = _
  rw [TensorProduct.smul_tmul']; rfl

theorem shift_tmul (x : G) (g : MvPolynomial ι ℝ) (z : ℂ) : shift μ x (z ⊗ₜ g) = z ⊗ₜ along μ x g := rfl

/-- One of the two states of the second part. -/
noncomputable def second : Module.End ℂ (ℂ × ℂ) := LinearMap.inr ℂ ℂ ℂ ∘ₗ LinearMap.snd ℂ ℂ ℂ

/-- The constraints. The first part is moved along x, and if the second part
    is in its second state the phase φ changes with it. -/
noncomputable def both (φ : MvPolynomial ι ℝ) : G →ₗ[ℝ] Module.End ℂ (Fun ι ⊗[ℂ] (ℂ × ℂ)) where
  toFun x := (shift μ x).rTensor (ℂ × ℂ) + TensorProduct.map (twist (along μ x φ)) second
  map_add' x y := by
    have h : shift μ (x + y) = shift μ x + shift μ y := by
      unfold shift
      rw [along_add, ← LinearMap.baseChange_add]; rfl
    rw [h, along_add, Derivation.add_apply, map_add, LinearMap.rTensor_add, TensorProduct.map_add_left]; abel
  map_smul' c x := by
    have h : shift μ (c • x) = (c : ℂ) • shift μ x := by
      unfold shift
      rw [along_smul, show ((c • along μ x : Derivation ℝ _ _) : MvPolynomial ι ℝ →ₗ[ℝ] _) =
        c • (along μ x).toLinearMap from rfl, LinearMap.baseChange_smul]
      exact LinearMap.ext fun _ => rfl
    have h' : twist (c • along μ x φ) = (c : ℂ) • twist (along μ x φ) := by
      rw [map_smul]; exact LinearMap.ext fun _ => rfl
    rw [h, along_smul, Derivation.smul_apply, h', LinearMap.rTensor_smul, TensorProduct.map_smul_left, ← smul_add]
    exact LinearMap.ext fun _ => rfl

theorem both_tmul (φ : MvPolynomial ι ℝ) (x : G) (v : Fun ι) (s : ℂ × ℂ) :
    both μ φ x (v ⊗ₜ s) = shift μ x v ⊗ₜ s + twist (along μ x φ) v ⊗ₜ second s := rfl

/-- **They have the commutators of the motions**, whatever the phase is. -/
theorem both_comm (φ : MvPolynomial ι ℝ) (rep : ∀ x y, μ (b x y) = μ x * μ y - μ y * μ x) (x y : G) :
    both μ φ (b x y) = both μ φ x * both μ φ y - both μ φ y * both μ φ x := by
  have h1 : ∀ v, shift μ (b x y) v = shift μ x (shift μ y v) - shift μ y (shift μ x v) := fun v => by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]; abel
    | tmul z g => simp only [shift_tmul, along_comm μ rep, TensorProduct.tmul_sub]
  have h2 : ∀ v, twist (along μ (b x y) φ) v = (shift μ x (twist (along μ y φ) v) - twist (along μ y φ) (shift μ x v)) -
      (shift μ y (twist (along μ x φ) v) - twist (along μ x φ) (shift μ y v)) := fun v => by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]; abel
    | tmul z g =>
      simp only [shift_tmul, twist_tmul, along_comm μ rep, ← TensorProduct.tmul_sub]
      congr 1
      simp only [Derivation.leibniz, smul_eq_mul]; ring
  have h3 : ∀ v, twist (along μ x φ) (twist (along μ y φ) v) = twist (along μ y φ) (twist (along μ x φ) v) := fun v => by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul z g => simp only [twist_tmul]; congr 1; ring
  have h4 : ∀ s, second (second s) = second s := fun s => rfl
  apply TensorProduct.ext'
  intro v s
  simp only [LinearMap.sub_apply, Module.End.mul_apply, both_tmul, map_add, h1, h2, h3, h4, TensorProduct.sub_tmul]
  abel

omit [Fintype ι] [DecidableEq ι] in
theorem one_tmul {f : MvPolynomial ι ℝ} {z : ℂ} (h : Complex.I ⊗ₜ[ℝ] f = z ⊗ₜ[ℝ] (1 : MvPolynomial ι ℝ)) :
    ∃ c : ℝ, f = C c := by
  have := congrArg ((TensorProduct.lid ℝ (MvPolynomial ι ℝ)).toLinearMap ∘ₗ Complex.imLm.rTensor _) h
  refine ⟨z.im, ?_⟩
  simpa [← Algebra.algebraMap_eq_smul_one, MvPolynomial.algebraMap_eq] using this

/-- **The parts do not interact in a constraint exactly when it changes the
    phase by a number.** -/
theorem both_idle (φ : MvPolynomial ι ℝ) (x : G) :
    both μ φ x ∈ Covariance.separate (Fun ι) (ℂ × ℂ) ↔ ∃ c, along μ x φ = C c := by
  constructor
  · rintro ⟨s, t, h⟩
    let e : ∀ _ : ℂ × ℂ →ₗ[ℂ] ℂ, Fun ι ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] Fun ι := fun l =>
      (TensorProduct.rid ℂ (Fun ι)).toLinearMap ∘ₗ l.lTensor (Fun ι)
    have ev : ∀ l v b, e l (v ⊗ₜ b) = l b • v := fun l v b => by simp [e]
    let u : Fun ι := (1 : ℂ) ⊗ₜ (1 : MvPolynomial ι ℝ)
    have o := congrArg (e (LinearMap.fst ℂ ℂ ℂ)) (LinearMap.congr_fun h (u ⊗ₜ ((1, 0) : ℂ × ℂ)))
    have z := congrArg (e (LinearMap.snd ℂ ℂ ℂ)) (LinearMap.congr_fun h (u ⊗ₜ ((0, 1) : ℂ × ℂ)))
    rw [both_tmul, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] at o z
    simp only [map_add, ev, second, LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, one_smul, zero_smul, add_zero] at o z
    have d : twist (along μ x φ) u = ((t (0, 1)).2 - (t (1, 0)).1) • u := by
      rw [sub_smul]
      have h1 := sub_eq_iff_eq_add'.mpr z
      have h2 := sub_eq_iff_eq_add'.mpr o
      rw [← sub_eq_zero] at h1 h2 ⊢
      calc _ = (shift μ x u + twist (along μ x φ) u - s u - (t (0, 1)).2 • u) -
          (shift μ x u - s u - (t (1, 0)).1 • u) := by abel
        _ = 0 := by rw [h1, h2, sub_zero]
    rw [twist_tmul, mul_one, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at d
    exact one_tmul d
  · rintro ⟨c, hc⟩
    refine ⟨shift μ x, (Complex.I * c) • second, ?_⟩
    have h : twist (along μ x φ) = (Complex.I * c) • (LinearMap.id : Module.End ℂ (Fun ι)) := by
      rw [hc]
      refine LinearMap.ext fun v => ?_
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add v w hv hw => rw [map_add, map_add, hv, hw]
      | tmul z g =>
        rw [twist_tmul, ← smul_eq_C_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', LinearMap.smul_apply,
          LinearMap.id_apply, TensorProduct.smul_tmul']
        congr 1
        rw [smul_eq_mul, Complex.real_smul]; ring
    show (shift μ x).rTensor _ + TensorProduct.map (twist (along μ x φ)) second = _
    rw [h, TensorProduct.map_smul_left, LinearMap.lTensor_smul]
    rfl
end general

/-! ## Spacetime -/

variable {G : Type*} [AddCommGroup G] [Module ℝ G] {m : ℕ}
  {b : G →ₗ[ℝ] G →ₗ[ℝ] G} {see : G →ₗ[ℝ] (Fin (m + 1) → ℝ)} {C : Set (Fin (m + 1) → ℝ)}

/-- For constraints on two parts, commutators of idle constraints are idle. -/
theorem closed {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (ρ : G →ₗ[ℝ] Module.End ℂ (A ⊗[ℂ] B)) (rep : ∀ x y, ρ (b x y) = ρ x * ρ y - ρ y * ρ x)
    (idle : ∀ x, ρ x ∈ Covariance.separate A B ↔ see x = 0) (h k : G) (hh : see h = 0) (hk : see k = 0) :
    see (b h k) = 0 := by
  rw [← idle, rep]
  exact Covariance.separate_comm ((idle h).mpr hh) ((idle k).mpr hk)

/-- The coordinates in one list. -/
abbrev Spot (m : ℕ) := Fin (m + 1) ⊕ Unit

/-- A list as a difference and one more number. -/
def split (m : ℕ) : (Spot m → ℝ) ≃ₗ[ℝ] ((Fin (m + 1) → ℝ) × ℝ) where
  toFun w := (fun i => w (Sum.inl i), w (Sum.inr ()))
  invFun p := Sum.elim p.1 fun _ => p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := by funext i; rcases i with i | i <;> rfl
  right_inv _ := rfl

/-- The interval from the point where the two parts meet. -/
noncomputable def interval (m : ℕ) : MvPolynomial (Spot m) ℝ :=
  ∑ i, Light.sign m i • (X (Sum.inl i) * X (Sum.inl i))

/-- **Every such pattern is that of two parts.** The first part is somewhere
    in spacetime, and constraints move it. The second part has two states,
    and the phase between them is the interval from one point. The
    constraints have the right commutators, and the parts do not interact in
    a constraint exactly when it is idle. The motions keep volumes. -/
theorem realized (three : 3 ≤ m) (W : Ordered b see C)
    (many : (m + 1) * m ≤ 2 * Module.finrank ℝ (LinearMap.ker see)) :
    ∃ μ : G →ₗ[ℝ] Module.End ℝ (Spot m → ℝ),
      (∀ x y, both μ (interval m) (b x y) = both μ (interval m) x * both μ (interval m) y -
        both μ (interval m) y * both μ (interval m) x) ∧
      (∀ x, both μ (interval m) x ∈ Covariance.separate (Fun (Spot m)) (ℂ × ℂ) ↔ see x = 0) ∧
      ∀ x, ∑ k, μ x (Pi.single k 1) k = 0 := by
  obtain ⟨Q, Λ, motion, -, rep, -, -, keep, -, base, -⟩ := W.spacetime three many
  let μ : G →ₗ[ℝ] Module.End ℝ (Spot m → ℝ) :=
    { toFun := fun x => (split m).symm.toLinearMap ∘ₗ motion x ∘ₗ (split m).toLinearMap
      map_add' := fun x y => LinearMap.ext fun w => by simp
      map_smul' := fun c x => LinearMap.ext fun w => by simp }
  have hμ : ∀ x w i, μ x w (Sum.inl i) = (motion x (split m w)).1 i := fun x w i => rfl
  have hμ' : ∀ x w, μ x w (Sum.inr ()) = (motion x (split m w)).2 := fun x w => rfl
  have repμ : ∀ x y, μ (b x y) = μ x * μ y - μ y * μ x := fun x y => LinearMap.ext fun w => by
    simp [μ, rep]
  have inl : ∀ i, split m (Pi.single (Sum.inl i) 1) = (Pi.single i 1, 0) := fun i => by
    refine Prod.ext (funext fun j => ?_) ?_
    · show (Pi.single (Sum.inl i) (1 : ℝ) : Spot m → ℝ) (Sum.inl j) = (Pi.single i 1 : Fin (m + 1) → ℝ) j
      simp [Pi.single_apply]
    · show (Pi.single (Sum.inl i) (1 : ℝ) : Spot m → ℝ) (Sum.inr ()) = 0
      simp
  have inr : split m (Pi.single (Sum.inr ()) 1) = (0, 1) := by
    refine Prod.ext (funext fun j => ?_) ?_
    · show (Pi.single (Sum.inr ()) (1 : ℝ) : Spot m → ℝ) (Sum.inl j) = 0
      simp
    · show (Pi.single (Sum.inr ()) (1 : ℝ) : Spot m → ℝ) (Sum.inr ()) = 1
      simp
  have skew : ∀ x i j, Light.sign m i * (motion x (Pi.single j 1, 0)).1 i +
      Light.sign m j * (motion x (Pi.single i 1, 0)).1 j = 0 := fun x i j => by
    have h1 := keep x (Pi.single i 1 + Pi.single j 1)
    have h2 := keep x (Pi.single i 1)
    have h3 := keep x (Pi.single j 1)
    have e : ((Pi.single i 1 + Pi.single j 1 : Fin (m + 1) → ℝ), (0 : ℝ)) =
        (Pi.single i 1, 0) + (Pi.single j 1, 0) := by simp
    rw [e, (motion x).map_add, Prod.fst_add] at h1
    simp only [map_add, LinearMap.add_apply, form_single] at h1 h2 h3
    linarith
  -- how the interval changes
  have change : ∀ x, along μ x (interval m) = (-2 : ℝ) • ∑ i, Light.sign m i •
      (X (Sum.inl i) * lin (LinearMap.proj (Sum.inl i) ∘ₗ μ x)) := fun x => by
    rw [interval, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, Derivation.leibniz, along_X, smul_eq_mul, smul_comm (-2 : ℝ)]
    congr 1
    rw [neg_smul, two_smul]; ring
  refine ⟨μ, both_comm μ _ repμ, fun x => ?_, fun x => ?_⟩
  · rw [both_idle, change]
    constructor
    · rintro ⟨c, hc⟩
      have ev : ∀ v s, -2 * form v (motion x (v, s)).1 = c := fun v s => by
        have := congrArg (eval ((split m).symm (v, s))) hc
        rw [eval_C, smul_eval, map_sum] at this
        rw [← this, form_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eval, map_mul, eval_X, lin_eval, LinearMap.comp_apply, LinearMap.proj_apply, hμ,
          LinearEquiv.apply_symm_apply, ← mul_assoc]
        rfl
      have c0 : c = 0 := by rw [← ev 0 0]; simp
      have z : ∀ v, form v (Q.symm (see x)) = 0 := fun v => by
        have h1 := ev v 1
        have e : (v, (1 : ℝ)) = (v, 0) + (0, 1) := by simp
        rw [e, (motion x).map_add, Prod.fst_add, map_add, keep, base, c0] at h1
        linarith
      refine Q.symm.map_eq_zero_iff.mp (funext fun i => ?_)
      have h1 := z (Pi.single i 1)
      rw [form_single] at h1
      have h2 := sign_unit i
      show Q.symm (see x) i = 0
      linear_combination Light.sign m i * h1 - Q.symm (see x) i * h2
    · intro hx
      refine ⟨0, ?_⟩
      have e : ∀ i, lin (LinearMap.proj (Sum.inl i) ∘ₗ μ x) =
          ∑ j, (motion x (Pi.single j 1, 0)).1 i • X (Sum.inl j) := fun i => by
        rw [lin_apply, Fintype.sum_sum_type]
        simp only [LinearMap.comp_apply, LinearMap.proj_apply, hμ, inl, inr, base, hx, map_zero, Pi.zero_apply,
          zero_smul, Finset.sum_const_zero, add_zero]
      let S : MvPolynomial (Spot m) ℝ := ∑ i, ∑ j, (Light.sign m i * (motion x (Pi.single j 1, 0)).1 i) •
        (X (Sum.inl i) * X (Sum.inl j))
      have hS : S = -S := by
        conv_lhs => rw [show S = ∑ j, ∑ i, _ from Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [eq_neg_of_add_eq_zero_left (skew x j i), neg_smul, mul_comm (X (Sum.inl j))]
      have S0 : S = 0 := by
        have : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rewrite 2 [hS]; exact add_neg_cancel S
        exact (smul_eq_zero.mp this).resolve_left two_ne_zero
      have : ∑ i, Light.sign m i • (X (Sum.inl i) * lin (LinearMap.proj (Sum.inl i) ∘ₗ μ x)) = S := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [e, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm, smul_smul]
      rw [this, S0, smul_zero, map_zero]
  · rw [Fintype.sum_sum_type]
    have h1 : ∀ i, μ x (Pi.single (Sum.inl i) 1) (Sum.inl i) = 0 := fun i => by
      rw [hμ, inl]
      have h1 := skew x i i
      have h2 := sign_unit i
      linear_combination (1 / 2 * Light.sign m i) * h1 - (motion x (Pi.single i 1, 0)).1 i * h2
    have h2 : μ x (Pi.single (Sum.inr ()) 1) (Sum.inr ()) = 0 := by rw [hμ', inr, base]
    simp only [h1, Finset.sum_const_zero, Finset.univ_unique, Finset.sum_singleton, zero_add]
    exact h2

/-- **Two parts for every curvature.** -/
theorem every (three : 3 ≤ m) (Λ : ℝ) :
    ∃ ρ : Model.Moves m →ₗ[ℝ] Module.End ℂ (Fun (Spot m) ⊗[ℂ] (ℂ × ℂ)),
      (∀ x y : Model.Moves m, ρ (Model.table Λ x y) = ρ x * ρ y - ρ y * ρ x) ∧
      ∀ x : Model.Moves m, ρ x ∈ Covariance.separate (Fun (Spot m)) (ℂ × ℂ) ↔ x.1 = 0 := by
  obtain ⟨μ, h1, h2, -⟩ := realized (G := Model.Moves m) three (Model.pattern Λ).1 (Model.pattern Λ).2
  exact ⟨_, h1, h2⟩

#print axioms along_comm
#print axioms both_comm
#print axioms both_idle
#print axioms closed
#print axioms realized
#print axioms every
end Phase
