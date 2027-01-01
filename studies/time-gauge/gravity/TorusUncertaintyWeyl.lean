import TorusUncertaintyPosition

/-! # A Weyl pair on any standing mode of the countably generated TT space -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
namespace Standing
open ADM.Gowdy
open ADM.Gowdy.Weyl (H₂ Unitary₂ phase phase_norm W W_mul W₂ vacuum₂ ket₂ pair_ket₂
  fourier fourier_W)
open ADM.Gowdy.Position₂ (Config observe base)
open ADM.Gowdy.Physical (Sector Local)
open HJ.Flow.DeSitter hiding Sector
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096

def transform (i : ℕ) : Torus.Op :=
  Product.site Position₂.h i (Weyl.pair fourier fourier)

theorem transform_commutes (θ : ℕ → ℝ) (i : ℕ) (ψ : Sector) :
    Physical.rotate θ (transform i ψ) = transform i (Physical.rotate θ ψ) :=
  Product.implement_site _ _ (Position₂.rotation_restricted θ) i _ _
    (Weyl.R_commute (θ i) Weyl.quarter Weyl.quarter_det) ψ

private theorem transfer (r : ℝ) (v : H₂) :
    Weyl.pair fourier fourier (W₂ ⟨-r,0,0,0⟩ v) =
      W₂ ⟨0,r,0,0⟩ (Weyl.pair fourier fourier v) := by
  have e := Weyl.pair_covariance Weyl.quarter fourier fourier
    (Weyl.covariance _ Weyl.quarter_det) (Weyl.covariance _ Weyl.quarter_det)
    ⟨-r,0,0,0⟩ v
  simpa only [Weyl.Label.transfer,Weyl.quarter,UV.Step.top,UV.Step.bot,
    zero_mul,mul_zero,one_mul,neg_mul,neg_neg,zero_add,add_zero,neg_zero] using e

theorem transform_translate (i : ℕ) (r : ℝ) (ψ : Sector) :
    transform i (Local i ⟨-r,0,0,0⟩ ψ) = Local i ⟨0,r,0,0⟩ (transform i ψ) := by
  have hx : (W₂ ⟨-r,0,0,0⟩).trans (Weyl.pair fourier fourier) =
      (Weyl.pair fourier fourier).trans (W₂ ⟨0,r,0,0⟩) :=
    LinearIsometryEquiv.ext (transfer r)
  have hh := congrArg (Product.site Position₂.h i) hx
  rw [Product.site_trans,Product.site_trans] at hh
  exact DFunLike.congr_fun hh ψ

private theorem pair_commute (t r : ℝ) (v : H₂) :
    W₂ ⟨0,t,0,0⟩ (W₂ ⟨r,0,0,0⟩ v) = phase (r*t) • W₂ ⟨r,0,0,0⟩ (W₂ ⟨0,t,0,0⟩ v) := by
  let A := W₂ ⟨0,t,0,0⟩
  let B := W₂ ⟨r,0,0,0⟩
  refine Weyl.ket₂_induction v (P:=fun x => A (B x) = phase (r*t) • B (A x))
    (isClosed_eq (A.continuous.comp B.continuous)
      (continuous_const.smul (B.continuous.comp A.continuous))) ?_ (by simp) ?_ ?_
  · intro x y
    simp only [A,B,Weyl.W₂,pair_ket₂,Weyl.W_zero,W_mul,zero_mul,sub_zero,zero_add,add_zero,
      Weyl.ket₂_smul_left,smul_smul,← Weyl.phase_add]
    rw [show r*t + (0 - r*t)/2 = t*r/2 by ring]
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy,smul_add]
  · intro c x hx
    rw [map_smul,map_smul,map_smul,map_smul,hx,smul_comm]

theorem commute (i : ℕ) (t r : ℝ) (ψ : Sector) :
    Local i ⟨0,t,0,0⟩ (Local i ⟨r,0,0,0⟩ ψ) =
      phase (r*t) • Local i ⟨r,0,0,0⟩ (Local i ⟨0,t,0,0⟩ ψ) := by
  have he := Product.site_smul Position₂.h i
    ((W₂ ⟨r,0,0,0⟩).trans (W₂ ⟨0,t,0,0⟩))
    ((W₂ ⟨0,t,0,0⟩).trans (W₂ ⟨r,0,0,0⟩)) (phase (r*t)) (pair_commute t r) ψ
  rw [Product.site_trans,Product.site_trans] at he
  exact he

/-- Position is multiplied by a and Fourier momentum by b, so the commutator
    scale is a*b. This construction is on the ambient paired tower. -/
def representation (i : ℕ) (a b : ℝ) : Weyl Sector (a*b) where
  q := along (measurable_coord i a)
  p := (along (measurable_coord i b)).pull (transform i)
  V t := Local i ⟨0,t*a,0,0⟩
  U r := Local i ⟨-(r*b),0,0,0⟩
  modulation t ψ := characteristic i a t ψ
  translation r ψ := by
    rw [← (transform i).inner_map_map,transform_translate]
    exact characteristic i b r (transform i ψ)
  commute t r ψ := by
    rw [commute,show -(r*b)*(t*a) = -(a*b)*r*t by ring]
    rfl

#print axioms transform_commutes
#print axioms commute
#print axioms representation
end Standing
end ADM.Quantum.TorusAtlas.Uncertainty
