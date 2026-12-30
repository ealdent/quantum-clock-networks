import DeSitterFlowContinuity
import DeSitterFlowGaussian

/-! # The transported state has the clock's Gaussian characteristic function

In the tensor oscillator plane, Q = y/√(2/k), P = √(2/k) r.
The Weyl convention is W(q,p) = exp(i(pQ - qP)).
Every physical quadrature A x + B p has the same characteristic
function on the product state as prescribed by HJClock's covariance. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

open ADM.Gowdy
open scoped InnerProductSpace

def displacement (c k t B : ℝ) := -√(2/k)*(size c t*k*B/2)
def modulation (c k t A B : ℝ) := √(2/k)*(A/size c t - hubble c * size c t^2 * B/2)

theorem observable_coordinates {k : ℝ} (hk : 0 < k) (c t A B x p : ℝ) :
    modulation c k t A B * (size c t*x/√(2/k)) -
      displacement c k t B * (√(2/k) * (p/size c t + hubble c*size c t^2*x/2)) =
      A*x+B*p := by
  have ha := size_pos c t
  have h : 0 < √(2/k) := by positivity
  rw [modulation,displacement]
  calc
    _ = (A/size c t - hubble c * size c t^2 * B/2) * (size c t*x) +
        √(2/k)^2 * (size c t*k*B/2) * (p/size c t + hubble c*size c t^2*x/2) := by
          field_simp
          ring
    _ = _ := by rw [sq_sqrt (by positivity)]; field_simp; ring

theorem rot_norm (θ q p : ℝ) :
    (rot θ).top q p ^ 2 + (rot θ).bot q p ^ 2 = q^2+p^2 := by
  simp only [Step.top,Step.bot,rot]
  linear_combination (q^2+p^2) * sin_sq_add_cos_sq θ

theorem form_norm {k : ℝ} (hk : 0 < k) (c t A B : ℝ) :
    let M := (frame 1 c k t).adj
    let q := displacement c k t B
    let p := modulation c k t A B
    M.top q p ^ 2 + M.bot q p ^ 2 = 2 * covarianceForm c k t A B := by
  have ha := size_pos c t
  let q := displacement c k t B
  let p := modulation c k t A B
  let S := (shear 1 (u c k t)).adj
  have ht : S.top q p = √(2/k)*(hubble c*A/k - size c t*k*B/2) := by
    simp only [S,q,p,displacement,modulation,Step.adj,Step.top,shear,u]
    field_simp
    ring
  have hb : S.bot q p = √(2/k)*(A / size c t) := by
    simp only [S,q,p,displacement,modulation,Step.adj,Step.bot,shear,u]
    field_simp
    ring
  dsimp only
  rw [frame,comp_adj,rot_adjoint,comp_top,comp_bot,rot_norm,ht,hb,
    mul_pow,mul_pow,sq_sqrt (by positivity),covarianceForm]
  ring

theorem reference_weyl (i : ℕ) (q p : ℝ) :
    ⟪Fock.vacuumKet,Fock.Local i q p Fock.vacuumKet⟫_ℂ =
      (Real.exp (-(q^2+p^2)/4):ℂ) := by
  let f := Product.reference Position.h
  have h : Product.fill f i Position.h.val = f := Product.fill_self f i
  change ⟪Product.ket f,Product.site Position.h i (Weyl.W q p) (Product.ket f)⟫_ℂ = _
  rw [← Product.slot_self f i,Product.site_slot,Product.slot_apply,Product.slot_apply,
    Product.inner_fill,h,inner_self_eq_norm_sq_to_K,Product.reference_norm,
    RCLike.ofReal_one,one_pow,one_mul]
  exact Weyl.vacuum_coefficient q p

variable (e : Enumeration) (c : ℝ)

theorem vacuum_weyl (t : ℝ) (i : ℕ) (q p : ℝ) :
    let M := (column e c t i).adj
    ⟪vacuum e c t,Fock.Local i q p (vacuum e c t)⟫_ℂ =
      (Real.exp (-(M.top q p ^ 2 + M.bot q p ^ 2)/4):ℂ) := by
  dsimp only
  rw [← (prepare e c t).symm.inner_map_map,inverse_covariant,vacuum,
    LinearIsometryEquiv.symm_apply_apply,reference_weyl]

def test (t : ℝ) (i : ℕ) (A B : ℝ) :=
  Fock.Local i (displacement c (waveNumber e i) t B)
    (modulation c (waveNumber e i) t A B)

theorem vacuum_test (t : ℝ) (i : ℕ) (A B : ℝ) :
    ⟪vacuum e c t,test e c t i A B (vacuum e c t)⟫_ℂ =
      (Real.exp (-(covarianceForm c (waveNumber e i) t A B)/2):ℂ) := by
  rw [test,vacuum_weyl,column,form_norm (number_pos e i)]
  congr 2
  ring

theorem clock_covariance (hc : c ≠ 0) (s t : ℝ) (i : ℕ) (A B : ℝ) :
    let ψ := evolution e c s t (vacuum e c s)
    ⟪ψ,test e c t i A B ψ⟫_ℂ =
      (Real.exp (-(moment c (waveNumber e i) t A B)/2):ℂ) := by
  dsimp only
  rw [carries_vacuum,vacuum_test,moment_value hc (number_pos e i)]

#print axioms observable_coordinates
#print axioms form_norm
#print axioms reference_weyl
#print axioms vacuum_weyl
#print axioms vacuum_test
#print axioms clock_covariance

end ADM.Quantum.HJ.Flow.DeSitter
