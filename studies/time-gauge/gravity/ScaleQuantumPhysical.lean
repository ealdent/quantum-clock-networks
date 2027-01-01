import ScaleQuantumExistence

/-! # The physical Hilbert space as a differential constraint kernel

Represent a curve on an open interval by its zero extension. There is no
equation or regularity condition at the endpoints. This removes spurious
values outside the interval while keeping ordinary real derivatives inside.
-/
noncomputable section

namespace ADM.Quantum.ScaleQuantum
open Set Filter ComplexConjugate
open scoped Topology ContDiff InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : ℝ → ι → ι → ℂ} {J K : Set ℝ} {κ s t : ℝ}
variable {ψ φ : ℝ → State ι}

/-- The complex-linear domain of the time derivative on J. -/
def histories (ι : Type) [Fintype ι] (J : Set ℝ) : Submodule ℂ (ℝ → State ι) where
  carrier := {f | (∀ t ∈ J, DifferentiableAt ℝ f t) ∧ ∀ t ∉ J, f t = 0}
  zero_mem' := ⟨fun _ _ => differentiableAt_const _, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨fun t ht => (hf t ht).add (hg t ht), fun t ht => by
      rw [Pi.add_apply, hf' t ht, hg' t ht, add_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    exact ⟨fun t ht => (hf t ht).const_smul c, fun t ht => by
      rw [Pi.smul_apply, hf' t ht, smul_zero]⟩

/-- The differential constraint i ∂ₜ − κ H(t) on differentiable histories. -/
def constraint (κ : ℝ) (H : ℝ → ι → ι → ℂ) (J : Set ℝ) :
    histories ι J →ₗ[ℂ] (J → State ι) where
  toFun f t := Complex.I • deriv f.val t - (κ : ℂ) • hamiltonian (H t) (f.val t)
  map_add' := by
    intro f g
    funext t
    simp only [Submodule.coe_add, Pi.add_apply, deriv_add (f.property.1 t t.property)
      (g.property.1 t t.property), map_add, smul_add]
    abel
  map_smul' := by
    intro c f
    funext t
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, RingHom.id_apply,
      deriv_const_smul c (f.property.1 t t.property), map_smul, smul_sub]
    rw [smul_comm Complex.I c, smul_comm (κ : ℂ) c]

theorem mem_kernel_iff {f : histories ι J} :
    f ∈ LinearMap.ker (constraint κ H J) ↔ Solves κ H J f.val := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h t ht
    have e : Complex.I • deriv f.val t - (κ : ℂ) • hamiltonian (H t) (f.val t) = 0 :=
      congrFun h ⟨t, ht⟩
    have hd : deriv f.val t = generator κ (H t) (f.val t) :=
      smul_right_injective (State ι) Complex.I_ne_zero
        ((sub_eq_zero.mp e).trans (generator_equation _ _ _).symm)
    rw [← hd]
    exact (f.property.1 t ht).hasDerivAt
  · intro h
    funext t
    exact sub_eq_zero.mpr (h.equation t.property)

namespace Window

/-- A separate type for the actual kernel so its norm is physical. -/
def Physical (_W : Window H J) (κ : ℝ) :=
  ↥(LinearMap.ker (constraint κ H J))

variable (W : Window H J) (κ : ℝ)

instance : AddCommGroup (W.Physical κ) :=
  inferInstanceAs (AddCommGroup ↥(LinearMap.ker (constraint κ H J)))

instance : Module ℂ (W.Physical κ) :=
  inferInstanceAs (Module ℂ ↥(LinearMap.ker (constraint κ H J)))

/-- The identification with the kernel preserves all linear operations. -/
def asKernel : W.Physical κ ≃ₗ[ℂ] ↥(LinearMap.ker (constraint κ H J)) :=
  LinearEquiv.refl ℂ _

instance : CoeFun (W.Physical κ) (fun _ => ℝ → State ι) :=
  ⟨fun f => (W.asKernel κ f).val.val⟩

variable {W κ}

theorem Physical.solves (f : W.Physical κ) : Solves κ H J f :=
  mem_kernel_iff.mp (W.asKernel κ f).property

theorem Physical.off (f : W.Physical κ) (ht : t ∉ J) : f t = 0 :=
  (W.asKernel κ f).val.property.2 t ht

/-- Equality on J is the exact equality criterion on physical solutions. -/
theorem Physical.ext_iff {f g : W.Physical κ} : f = g ↔ EqOn f g J := by
  constructor
  · rintro rfl
    exact eqOn_refl _ _
  · intro h
    apply (W.asKernel κ).injective
    apply Subtype.ext
    apply Subtype.ext
    funext t
    by_cases ht : t ∈ J
    · exact h ht
    · exact (f.off ht).trans (g.off ht).symm

variable (W κ)

/-- Every solution, regardless of its off-interval values, gives exactly
one physical vector. -/
theorem represents (h : Solves κ H J ψ) : ∃! f : W.Physical κ, EqOn f ψ J := by
  have he : EqOn (J.indicator ψ) ψ J := fun _ ht => indicator_of_mem ht _
  have hd := h.congr W.isOpen he
  let f : histories ι J :=
    ⟨J.indicator ψ, fun t ht => (hd t ht).differentiableAt, fun _ ht => indicator_of_notMem ht _⟩
  let p : W.Physical κ := (W.asKernel κ).symm ⟨f, mem_kernel_iff.mpr hd⟩
  have hp : EqOn p ψ J := he
  exact ⟨p, hp, fun _ hg => Physical.ext_iff.mpr (hg.trans hp.symm)⟩

/-- The linear evaluation map, including its value zero off J. -/
def slice (t : ℝ) : W.Physical κ →ₗ[ℂ] State ι where
  toFun f := f t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_bijective (ht : t ∈ J) : Function.Bijective (W.slice κ t) := by
  constructor
  · intro f g he
    exact Physical.ext_iff.mpr (W.unique f.solves g.solves ht he)
  · intro x
    obtain ⟨ψ, hx, hd, hz⟩ := W.exists_solution κ ht x
    let f : histories ι J := ⟨ψ, fun u hu => (hd u hu).differentiableAt, hz⟩
    exact ⟨(W.asKernel κ).symm ⟨f, mem_kernel_iff.mpr hd⟩, hx⟩

/-- A reference used only to install instances. Time independence below
makes all choices agree. The kernel on the empty interval is zero. -/
private def reference (J : Set ℝ) := Classical.epsilon (· ∈ J)

private theorem ref_mem (h : J.Nonempty) : reference J ∈ J := Classical.epsilon_spec h

private theorem ref_injective : Function.Injective (W.slice κ (reference J)) := by
  by_cases h : J.Nonempty
  · exact (W.slice_bijective κ (ref_mem h)).1
  · exact fun _ _ _ => Physical.ext_iff.mpr fun t ht => (h ⟨t, ht⟩).elim

instance : NormedAddCommGroup (W.Physical κ) :=
  NormedAddCommGroup.induced _ _ (W.slice κ (reference J)) (W.ref_injective κ)

instance : InnerProductSpace ℂ (W.Physical κ) where
  toNormedSpace := NormedSpace.induced ℂ _ _ (W.slice κ (reference J))
  inner f g := ⟪f (reference J), g (reference J)⟫_ℂ
  norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f (reference J))
  conj_inner_symm f g := inner_conj_symm (f (reference J)) (g (reference J))
  add_left f g h := inner_add_left (f (reference J)) (g (reference J)) (h (reference J))
  smul_left f g c := inner_smul_left (f (reference J)) (g (reference J)) c

instance : FiniteDimensional ℂ (W.Physical κ) :=
  FiniteDimensional.of_injective _ (W.ref_injective κ)

instance : CompleteSpace (W.Physical κ) := FiniteDimensional.complete ℂ _

/-- A unitary map from the entire physical Hilbert space to any slice. -/
def eval (ht : t ∈ J) : W.Physical κ ≃ₗᵢ[ℂ] State ι where
  toLinearEquiv := LinearEquiv.ofBijective _ (W.slice_bijective κ ht)
  norm_map' f := W.norm_eq f.solves (ref_mem ⟨t, ht⟩) ht

theorem eval_apply (ht : t ∈ J) (f : W.Physical κ) : W.eval κ ht f = f t := rfl

theorem physical_inner (ht : t ∈ J) (f g : W.Physical κ) :
    ⟪f, g⟫_ℂ = ⟪f t, g t⟫_ℂ := ((W.eval κ ht).inner_map_map f g).symm

theorem physical_positive {f : W.Physical κ} (hf : f ≠ 0) : 0 < (⟪f, f⟫_ℂ).re :=
  (re_inner_self_pos (𝕜 := ℂ)).mpr hf

theorem physical_finrank (ht : t ∈ J) : Module.finrank ℂ (W.Physical κ) = Fintype.card ι :=
  (W.eval κ ht).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace

end Window

#print axioms mem_kernel_iff
#print axioms Window.represents
#print axioms Window.eval
#print axioms Window.physical_inner
#print axioms Window.physical_positive
#print axioms Window.physical_finrank
end ADM.Quantum.ScaleQuantum
