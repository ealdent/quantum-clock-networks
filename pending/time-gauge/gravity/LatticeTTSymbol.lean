import LatticeTTNorm
import HJTensorSymbol

/-! The mixed quadratic form and true shifted-Hamiltonian limit on any
real lattice polarization. -/
noncomputable section
namespace ADM.Quantum.LatticeTT
open TorusSpace Wheeler
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value
open HJ (stretch rescale background hessianAt movingADM movedTangent)
variable (s : ℝ) {p q : Lattice} {A B : Tensor ℝ}

def dual (p : Lattice) (A : Tensor ℝ) (r : ℝ) : Fields J :=
  Real.exp (-s) • mode p A r

theorem stretch_mode (p : Lattice) (A : Tensor ℝ) (r : ℝ) :
    stretch s (mode p A r) = Real.exp s • mode p A r := by
  funext j
  cases j with
  | none => exact (smul_zero (Real.exp s) : Real.exp s • (0 : R) = 0).symm
  | some i => rfl

theorem dual_push (h : TT p A) (r : ℝ) :
    (kernel 1).A (rescale s background) (dual s p A r) =
      ((Real.exp (s/2))^3)⁻¹ • stretch s (mode p A r) := by
  have e : (kernel 1).A (rescale s background) (mode p A r) =
      Real.exp (s/2) • mode p A r := HJ.scaled_traceless s (tensor_trace h r)
  rw [dual,map_smul,e,stretch_mode,smul_smul,smul_smul,
    ← Real.exp_nat_mul,← Real.exp_neg,← Real.exp_add,← Real.exp_add]
  ring_nf

theorem dual_pair (p q : Lattice) (A B : Tensor ℝ) (r u : ℝ) :
    pairing (dual s p A r) (stretch s (mode q B u)) = pairing (mode p A r) (mode q B u) := by
  rw [stretch_mode,dual,map_smul pairing,LinearMap.smul_apply,map_smul,smul_smul,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

theorem dual_unit (hp : p ≠ 0) (hu : pair A A = 2) (r : ℝ) :
    pairing (dual s p A r) (stretch s (mode p A r)) = 1 := by
  rw [dual_pair,normalized hp hu]

theorem dual_shift (hp : p ≠ 0) (h : TT p A) (r : ℝ) (X : Vec R) :
    pairing (dual s p A r) ((tangent X).X (rescale s background)) = 0 := by
  have hs : stretch s ((tangent X).X background) = Real.exp s • (tangent X).X background := by
    funext j
    cases j with
    | none =>
      change (tangent X).X background none = Real.exp s • (tangent X).X background none
      have hz : (tangent X).X background none = 0 := by
        rw [tangent_X]
        change chart.dir X 0 = 0
        simp [Electric.Chart.dir]
      rw [hz,smul_zero]
    | some i => rfl
  rw [HJ.scaledOrigin_tangent,hs,background,dual,map_smul pairing,LinearMap.smul_apply,
    map_smul,shift_zero hp h,smul_zero,smul_zero]

theorem kinetic_mixed (p : Lattice) (A : Tensor ℝ) (h : TT q B) (r u : ℝ) :
    pairing (dual s p A r) ((kernel 1).A (rescale s background) (dual s q B u)) =
      ((Real.exp (s/2))^3)⁻¹ * pairing (mode p A r) (mode q B u) := by
  rw [dual_push s h,map_smul,dual_pair,smul_eq_mul]

theorem hessian_mixed (h : TT p A) (r : ℝ) (v : Fields J) :
    pairing (hessianAt (rescale s background) (HJ.curvature 1)
        (stretch s (mode p A r))) (stretch s v) =
      Real.exp (s/2) * (freqSq p/2) * pairing (mode p A r) v := by
  have e : hessianAt background (HJ.curvature 1) (mode p A r) = (freqSq p/2) • mode p A r := by
    rw [HJ.curvature,HJ.hessianAt_label]
    exact potential_hessian p h r
  have a := HJ.finite_hessian s background (HJ.scale_curvature 1) (mode p A r) v
  rw [e,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,one_div,inv_mul_eq_div] at a
  exact a

theorem canonical (hp : p ≠ 0) (hu : pair A A = 2) (r c x P y Q' : ℝ) :
    let z := rescale s background
    let v := stretch s (mode p A r)
    let d := dual s p A r
    pairing (movedTangent c z (y • v) (Q' • d)) (x • v) -
      pairing (movedTangent c z (x • v) (P • d)) (y • v) = x*Q' - y*P := by
  dsimp only
  rw [HJ.characteristic_canonical]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,dual_unit s hp hu]
  ring

theorem quadratic (hp : p ≠ 0) (h : TT p A) (hu : pair A A = 2) (r x P : ℝ) :
    let z := rescale s background
    let v := x • stretch s (mode p A r)
    let d := P • dual s p A r
    pairing d ((kernel 1).A z d) + pairing (hessianAt z (HJ.curvature 1) v) v / 2 =
      ((Real.exp (s/2))^3)⁻¹ * P^2 + Real.exp (s/2) * freqSq p * x^2 / 4 := by
  dsimp only
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,kinetic_mixed s p A h,
    hessian_mixed s h,normalized hp hu]
  ring

theorem symbol_limit (hp : p ≠ 0) (h : TT p A) (hu : pair A A = 2)
    {Λ c : ℝ} (hc : c^2 = 16*Λ/3) (r x P : ℝ) :
    Tendsto (fun t : ℝ => movingADM Λ c (region.move (rescale s background)
        (x • stretch s (mode p A r)) t) (t • P • dual s p A r) / t^2)
      (𝓝[≠] 0) (𝓝 (((Real.exp (s/2))^3)⁻¹ * P^2 +
        Real.exp (s/2) * freqSq p * x^2 / 4)) := by
  have e := HJ.movingADM_limit hc (HJ.scaledOrigin_critical s)
    (x • stretch s (mode p A r)) (P • dual s p A r)
  rw [quadratic s hp h hu r x P] at e
  exact e

#print axioms dual_shift
#print axioms hessian_mixed
#print axioms canonical
#print axioms quadratic
#print axioms symbol_limit
end ADM.Quantum.LatticeTT
