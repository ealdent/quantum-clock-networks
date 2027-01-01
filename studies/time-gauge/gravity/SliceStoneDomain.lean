import SliceStoneBase

/-! # The maximal differentiable orbit domain and its symmetric energy -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Set Filter Pair MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : ℝ → Op E}

/-- The full domain of the strong derivative at zero. -/
def domain (U : ℝ → Op E) : Submodule ℂ E where
  carrier := {x | ∃ w, HasDerivAt (fun s => U s x) w 0}
  zero_mem' := ⟨0, by simpa using (hasDerivAt_const (0 : ℝ) (0 : E))⟩
  add_mem' := by
    rintro x y ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w, by simpa only [map_add] using hv.fun_add hw⟩
  smul_mem' := by
    rintro z x ⟨v,hv⟩
    exact ⟨z • v, by simpa only [map_smul] using hv.fun_const_smul z⟩

theorem domain_deriv (x : ↥(domain U)) :
    HasDerivAt (fun s => U s x.val) (deriv (fun s => U s x.val) 0) 0 := by
  obtain ⟨w,h⟩ := x.property
  exact h.differentiableAt.hasDerivAt

def velocity (U : ℝ → Op E) : ↥(domain U) →ₗ[ℂ] E where
  toFun x := deriv (fun s => U s x.val) 0
  map_add' x y := by
    apply (domain_deriv (x+y)).unique
    simpa only [Submodule.coe_add, map_add] using (domain_deriv x).fun_add (domain_deriv y)
  map_smul' c x := by
    apply (domain_deriv (c • x)).unique
    simpa only [Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply] using
      (domain_deriv x).fun_const_smul c

def energy (U : ℝ → Op E) : ↥(domain U) →ₗ[ℂ] E := Complex.I • velocity U

theorem energy_eq (x : ↥(domain U)) : energy U x = Complex.I • velocity U x := rfl

theorem velocity_eq (x : ↥(domain U)) : velocity U x = (-Complex.I) • energy U x := by
  rw [energy_eq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem at_time (hu : GroupLaw U) {x w : E}
    (hd : HasDerivAt (fun s => U s x) w 0) (t : ℝ) :
    HasDerivAt (fun s => U s x) (U t w) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  have h := ((U t).continuous.tendsto w).comp hd
  simpa only [Function.comp_def, hu.add, hu.zero, zero_add, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply, ← Complex.coe_smul, map_smul, map_sub] using h

theorem orbit_deriv (hu : GroupLaw U) (x : ↥(domain U)) (t : ℝ) :
    HasDerivAt (fun s => U s x.val) ((-Complex.I) • U t (energy U x)) t := by
  have h : HasDerivAt (fun s => U s x.val) (velocity U x) 0 := domain_deriv x
  rw [velocity_eq x] at h
  simpa only [map_smul] using hu.at_time h t

theorem invariant (hu : GroupLaw U) (x : ↥(domain U)) (t : ℝ) :
    ∃ y : ↥(domain U), y.val = U t x.val ∧ energy U y = U t (energy U x) := by
  have he : (fun s => U s (U t x.val)) = (fun s => U t (U s x.val)) := by
    funext s
    rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply,
      ← hu.add, ← hu.add, add_comm]
  have hd : HasDerivAt (fun s => U s (U t x.val)) (U t (velocity U x)) 0 := by
    rw [he]
    exact (U t).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt 0 (domain_deriv x)
  let y : ↥(domain U) := ⟨U t x.val, ⟨_,hd⟩⟩
  refine ⟨y,rfl,?_⟩
  have hvel : velocity U y = U t (velocity U x) := (domain_deriv y).unique hd
  rw [energy_eq, hvel, energy_eq, map_smul]

theorem symmetric (hu : GroupLaw U) (x y : ↥(domain U)) :
    ⟪energy U x, y.val⟫_ℂ = ⟪x.val, energy U y⟫_ℂ := by
  have hd := (domain_deriv x).inner ℂ (domain_deriv y)
  have hh : (fun t => ⟪U t x.val, U t y.val⟫_ℂ) = fun _ => ⟪x.val,y.val⟫_ℂ :=
    funext fun t => hu.inner t x.val y.val
  rw [hh, hu.zero, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply] at hd
  have h : ⟪velocity U x, y.val⟫_ℂ + ⟪x.val, velocity U y⟫_ℂ = 0 :=
    (add_comm _ _).trans (hd.unique (hasDerivAt_const 0 _))
  rw [energy_eq, energy_eq, inner_smul_left, inner_smul_right, Complex.conj_I,
    eq_neg_of_add_eq_zero_left h, neg_mul_neg]

#print axioms orbit_deriv
#print axioms invariant
#print axioms symmetric

end ADM.Slice.GroupLaw
