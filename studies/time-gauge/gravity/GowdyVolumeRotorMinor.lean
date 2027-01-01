import GowdyVolumeRotorProduct

/-! # A two by two minor detecting entanglement

The test vectors in the second row and column can be chosen
orthogonal to the factors of the initial product. In that case the
first variation depends only on one off-diagonal amplitude.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier
open scoped InnerProductSpace Topology
set_option maxHeartbeats 990000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def reject (x y : E) : E := y - (⟪x,y⟫_ℂ / ⟪x,x⟫_ℂ) • x

theorem reject_right {x : E} (hx : x ≠ 0) (y : E) : ⟪x,reject x y⟫_ℂ = 0 := by
  rw [reject,inner_sub_right,inner_smul_right,
    div_mul_cancel₀ _ (inner_self_ne_zero.mpr hx), sub_self]

theorem reject_left {x : E} (hx : x ≠ 0) (y : E) : ⟪reject x y,x⟫_ℂ = 0 := by
  rw [← inner_conj_symm,reject_right hx, map_zero]

theorem reject_ne {x y : E} (h : ∀ z : ℂ, y ≠ z • x) : reject x y ≠ 0 :=
  sub_ne_zero.mpr (h _)

theorem reject_inner {x : E} (hx : x ≠ 0) (y : E) :
    ⟪reject x y,y⟫_ℂ = ⟪reject x y,reject x y⟫_ℂ := by
  conv_rhs => rhs; unfold reject
  rw [inner_sub_right,inner_smul_right,reject_left hx,mul_zero,sub_zero]

theorem reject_detect {x y : E} (hx : x ≠ 0) (h : ∀ z : ℂ, y ≠ z • x) :
    ⟪reject x y,y⟫_ℂ ≠ 0 := by
  rw [reject_inner hx]
  exact inner_self_ne_zero.mpr (reject_ne h)

def minor (f g : Weyl.H) (x y : E) (X : Kin E) : ℂ :=
  ⟪tensor f x,X⟫_ℂ * ⟪tensor g y,X⟫_ℂ - ⟪tensor f y,X⟫_ℂ * ⟪tensor g x,X⟫_ℂ

theorem Product.minor_zero {X : Kin E} (hX : Product X) (f g : Weyl.H) (x y : E) :
    minor f g x y X = 0 := by
  obtain ⟨u,v,rfl⟩ := hX
  simp only [minor,tensor_inner]
  ring

theorem coefficient_rate {X : ℝ → E} {V : E} {a : ℝ} (hd : HasDerivAt X V a) (w : E) :
    HasDerivAt (fun t => ⟪w,X t⟫_ℂ) ⟪w,V⟫_ℂ a := by
  simpa only [inner_zero_left,add_zero] using (hasDerivAt_const a w).inner ℂ hd

theorem minor_rate {X : ℝ → Kin E} {V : Kin E} {a : ℝ} (hd : HasDerivAt X V a)
    {f g : Weyl.H} {x y : E} (hi : X a = tensor f x)
    (hgf : ⟪g,f⟫_ℂ = 0) (hyx : ⟪y,x⟫_ℂ = 0) :
    HasDerivAt (fun t => minor f g x y (X t))
      ((⟪f,f⟫_ℂ * ⟪x,x⟫_ℂ) * ⟪tensor g y,V⟫_ℂ) a := by
  refine (((coefficient_rate hd (tensor f x)).mul (coefficient_rate hd (tensor g y))).sub
    ((coefficient_rate hd (tensor f y)).mul (coefficient_rate hd (tensor g x)))).congr_deriv ?_
  simp [hi,tensor_inner,hgf,hyx]


#print axioms reject
#print axioms reject_right
#print axioms reject_left
#print axioms reject_ne
#print axioms reject_inner
#print axioms reject_detect
#print axioms minor
#print axioms Product.minor_zero
#print axioms coefficient_rate
#print axioms minor_rate
end ADM.Gowdy.VolumeRotor
