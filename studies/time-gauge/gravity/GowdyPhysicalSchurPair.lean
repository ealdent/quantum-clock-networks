import GowdyPhysicalEvolution

/-! # The bounded commutant of both one-pair Weyl families is scalar

Compressing in each coordinate reduces the assertion to the proved
one-dimensional bounded Schur theorem. No phase relation between the
two coordinates is assumed. -/
noncomputable section
namespace ADM.Gowdy.Physical
open Product Weyl
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 210000

private theorem compression (A : H₂ →L[ℂ] H₂) (hc : ∀ z f, A (W₂ z f) = W₂ z (A f))
    (a b : H →L[ℂ] H₂) (D : ℝ → ℝ → Label)
    (ha : ∀ q p x, W₂ (D q p) (a x) = a (W q p x))
    (hb : ∀ q p x, W₂ (D q p) (b x) = b (W q p x)) (x y : H) :
    ⟪a x,A (b y)⟫_ℂ = ⟪a Weyl.vacuum,A (b Weyl.vacuum)⟫_ℂ * ⟪x,y⟫_ℂ := by
  let B := (ContinuousLinearMap.adjoint a).comp (A.comp b)
  have he (u v : H) : ⟪u,B v⟫_ℂ = ⟪a u,A (b v)⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right a u (A (b v))
  have hw (q p : ℝ) (u : H) : B (W q p u) = W q p (B u) := by
    refine ext_inner_left ℂ fun v => ?_
    obtain ⟨w,rfl⟩ := (W q p).surjective v
    rw [LinearIsometryEquiv.inner_map_map,he,he,← ha,← hb,hc,LinearIsometryEquiv.inner_map_map]
  obtain ⟨c,hs⟩ := schur_bounded B hw
  have hv : ⟪Weyl.vacuum,Weyl.vacuum⟫_ℂ = 1 := vacuum_inner Position.h
  rw [← he,← he,hs,hs,inner_smul_right,inner_smul_right,hv,mul_one]

theorem scalar_pair (A : H₂ →L[ℂ] H₂) (hc : ∀ z f, A (W₂ z f) = W₂ z (A f))
    (x y u v : H) :
    ⟪ket₂ x y,A (ket₂ u v)⟫_ℂ =
      ⟪vacuum₂,A vacuum₂⟫_ℂ * ⟪ket₂ x y,ket₂ u v⟫_ℂ := by
  have h₁ (y : H) (q p : ℝ) (x : H) :
      W₂ ⟨q,p,0,0⟩ (slot₁ y x) = slot₁ y (W q p x) := by
    change Weyl.pair (W q p) (W 0 0) (ket₂ x y) = ket₂ _ y
    rw [pair_ket₂,W_zero]
  have h₂ (x : H) (q p : ℝ) (y : H) :
      W₂ ⟨0,0,q,p⟩ (slot₂ x y) = slot₂ x (W q p y) := by
    change Weyl.pair (W 0 0) (W q p) (ket₂ x y) = ket₂ x _
    rw [pair_ket₂,W_zero]
  have hleft : ⟪ket₂ x y,A (ket₂ u v)⟫_ℂ =
      ⟪ket₂ Weyl.vacuum y,A (ket₂ Weyl.vacuum v)⟫_ℂ * ⟪x,u⟫_ℂ :=
    compression A hc (slot₁ y) (slot₁ v) (fun q p => ⟨q,p,0,0⟩) (h₁ y) (h₁ v) x u
  have hright : ⟪ket₂ Weyl.vacuum y,A (ket₂ Weyl.vacuum v)⟫_ℂ =
      ⟪vacuum₂,A vacuum₂⟫_ℂ * ⟪y,v⟫_ℂ :=
    compression A hc (slot₂ Weyl.vacuum) (slot₂ Weyl.vacuum) (fun q p => ⟨0,0,q,p⟩)
      (h₂ Weyl.vacuum) (h₂ Weyl.vacuum) y v
  rw [hleft,hright,inner_ket₂,mul_assoc,mul_comm ⟪y,v⟫_ℂ]

private theorem ext_pair {x y : H₂}
    (he : ∀ u v, ⟪ket₂ u v,x⟫_ℂ = ⟪ket₂ u v,y⟫_ℂ) : x = y := by
  refine ext_inner_left ℂ fun z => ?_
  refine ket₂_induction z (P := fun w => ⟪w,x⟫_ℂ = ⟪w,y⟫_ℂ)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    he (by simp) ?_ ?_
  · intro a b ha hb
    rw [inner_add_left,inner_add_left,ha,hb]
  · intro c a ha
    rw [inner_smul_left,inner_smul_left,ha]

theorem schur_pair (A : H₂ →L[ℂ] H₂) (hc : ∀ z f, A (W₂ z f) = W₂ z (A f)) (x : H₂) :
    A x = ⟪vacuum₂,A vacuum₂⟫_ℂ • x := by
  let c := ⟪vacuum₂,A vacuum₂⟫_ℂ
  refine ket₂_induction x (P := fun w => A w = c • w)
    (isClosed_eq A.continuous (continuous_const.smul continuous_id)) ?_ (by simp) ?_ ?_
  · intro u v
    refine ext_pair fun f g => ?_
    rw [inner_smul_right]
    exact scalar_pair A hc f g u v
  · intro a b ha hb
    rw [map_add,ha,hb,smul_add]
  · intro z a ha
    rw [map_smul,ha,smul_comm]

#print axioms scalar_pair
#print axioms schur_pair
end ADM.Gowdy.Physical
