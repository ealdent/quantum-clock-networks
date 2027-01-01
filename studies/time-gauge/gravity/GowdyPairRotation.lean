import GowdyPairLabels

/-! # The continuous residual circle action on the two-mode Hilbert space -/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open Real

private theorem R_exists (θ : ℝ) :
    ∃ A : Unitary₂, ∀ z, A (coherent z) = coherent (Label.rot θ z) := by
  refine gram₂ coherent_total (coherent_total.reindex (Label.rot θ)
    (Label.rot_surjective θ)) ?_
  intro z w
  rw [coherent_gram,coherent_gram,Label.rot_symp,Label.rot_distance]

def R (θ : ℝ) : Unitary₂ := (R_exists θ).choose

theorem R_coherent (θ : ℝ) (z : Label) :
    R θ (coherent z) = coherent (Label.rot θ z) := (R_exists θ).choose_spec z

theorem R_vacuum (θ : ℝ) : R θ vacuum₂ = vacuum₂ := by
  simpa only [coherent,Label.rot,mul_zero,add_zero,W_zero,vacuum₂] using
    R_coherent θ ⟨0,0,0,0⟩

theorem R_zero (f : H₂) : R 0 f = f := by
  refine coherent_total.ext (A := R 0) (B := LinearIsometryEquiv.refl ℂ H₂) ?_ f
  intro z
  rw [R_coherent,Label.rot_zero]
  rfl

theorem R_add (θ φ : ℝ) (f : H₂) : R (θ+φ) f = R θ (R φ f) := by
  refine coherent_total.ext (A := R (θ+φ)) (B := (R φ).trans (R θ)) ?_ f
  intro z
  simp only [LinearIsometryEquiv.trans_apply,R_coherent,Label.rot_add]

theorem R_period (θ : ℝ) (f : H₂) : R (θ+2*Real.pi) f = R θ f := by
  refine coherent_total.ext (A := R (θ+2*Real.pi)) (B := R θ) ?_ f
  intro z
  simp only [R_coherent,Label.rot,cos_add_two_pi,sin_add_two_pi]

theorem R_W₂ (θ : ℝ) (z : Label) (f : H₂) :
    R θ (W₂ z f) = W₂ (Label.rot θ z) (R θ f) := by
  refine coherent_total.ext (A := (W₂ z).trans (R θ))
    (B := (R θ).trans (W₂ (Label.rot θ z))) ?_ f
  intro w
  simp only [LinearIsometryEquiv.trans_apply,W₂_coherent,map_smul,R_coherent,
    Label.rot_plus,Label.rot_symp]

theorem R_covariance (θ q p r s : ℝ) (f : H₂) :
    R θ (pair (W q p) (W r s) f) =
      pair (W (cos θ*q+sin θ*r) (cos θ*p+sin θ*s))
        (W (-sin θ*q+cos θ*r) (-sin θ*p+cos θ*s)) (R θ f) :=
  R_W₂ θ ⟨q,p,r,s⟩ f

theorem R_continuous (f : H₂) : Continuous (fun θ => R θ f) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  refine coherent_total.tendsto R (R θ) ?_ f
  intro z
  simp only [R_coherent]
  have hl (x y : ℝ) : Continuous (fun t => cos t*x+sin t*y) := by fun_prop
  have hr (x y : ℝ) : Continuous (fun t => -sin t*x+cos t*y) := by fun_prop
  exact ket₂_tendsto
    (W_tendsto ((hl z.q z.r).tendsto θ) ((hl z.p z.s).tendsto θ) vacuum)
    (W_tendsto ((hr z.q z.r).tendsto θ) ((hr z.p z.s).tendsto θ) vacuum)

#print axioms R_vacuum
#print axioms R_zero
#print axioms R_add
#print axioms R_period
#print axioms R_covariance
#print axioms R_continuous
end ADM.Gowdy.Weyl
