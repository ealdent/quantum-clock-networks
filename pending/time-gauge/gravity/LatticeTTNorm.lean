import LatticeTTBase
import HJTensorNorm

/-! # Exact Fourier normalization and orthogonality on the real ADM modes

Membership in the spatial quotient and orthogonality to pure trace are
separate statements. A trace displacement is not declared to be gauge. -/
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

theorem mean_cosine (p : Lattice) (r : ℝ) :
    avg (cosine p r) = if p = 0 then Real.cos r else 0 := by
  split
  next h =>
    subst p
    have e : cosine 0 r = Real.cos r • (1 : R) := by
      apply eval_ext
      intro x
      simp [cosine_eval,phase,smul_eq_mul]
    rw [e,map_smul,avg_one,smul_eq_mul,mul_one]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have e := stokes i (sine p r)
    rw [d_sine,map_smul,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (Int.cast_ne_zero.mpr hi)

theorem mean_product (p q : Lattice) (r s : ℝ) :
    avg (sine p r * sine q s) =
      ((if p-q = 0 then Real.cos (r-s) else 0) -
       (if p+q = 0 then Real.cos (r+s) else 0)) / 2 := by
  have h : sine p r * sine q s + sine p r * sine q s =
      cosine (p-q) (r-s) - cosine (p+q) (r+s) := by
    apply eval_ext
    intro x
    have he : phase (p-q) x = phase p x - phase q x := by
      simp [phase,sub_mul,Finset.sum_sub_distrib]
    have ha : phase (p+q) x = phase p x + phase q x := by
      simp [phase,add_mul,Finset.sum_add_distrib]
    simp only [map_add,map_sub,map_mul,cosine_eval,sine_eval,he,ha]
    rw [show phase p x - phase q x + (r-s) = phase p x + r - (phase q x + s) by ring,
      show phase p x + phase q x + (r+s) = phase p x + r + (phase q x + s) by ring,
      Real.cos_sub,Real.cos_add (phase p x + r) (phase q x + s)]
    ring
  have e := congrArg avg h
  rw [map_add,map_sub,mean_cosine,mean_cosine] at e
  linarith

theorem contraction (p q : Lattice) (A B : Tensor ℝ) (r s : ℝ) :
    pair (tensor p A r) (tensor q B s) = pair A B • (sine p r * sine q s) := by
  apply eval_ext
  intro x
  simp only [pair,tensor,map_sum,map_mul,map_smul,smul_eq_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem pairing_formula (p q : Lattice) (A B : Tensor ℝ) (r s : ℝ) :
    pairing (mode p A r) (mode q B s) =
      pair A B * avg (sine p r * sine q s) := by
  rw [mode,mode,pairing_pack,Symbol.test,Symbol.contract,zero_mul,add_zero,contraction,
    map_smul,smul_eq_mul]
  rfl

variable {p q : Lattice} {A B : Tensor ℝ}

theorem pairing_mode (hp : p ≠ 0) (A B : Tensor ℝ) (r s : ℝ) :
    pairing (mode p A r) (mode p B s) = pair A B * Real.cos (r-s) / 2 := by
  have hn : p+p ≠ 0 := by
    intro h
    apply hp
    funext i
    have e : p i + p i = 0 := congrFun h i
    change p i = 0
    omega
  rw [pairing_formula,mean_product,sub_self,if_pos rfl,if_neg hn,sub_zero]
  ring

theorem pairing_other (hd : p ≠ q) (hn : p ≠ -q) (A B : Tensor ℝ) (r s : ℝ) :
    pairing (mode p A r) (mode q B s) = 0 := by
  rw [pairing_formula,mean_product,if_neg (sub_ne_zero.mpr hd),
    if_neg (fun h => hn (eq_neg_of_add_eq_zero_left h)),sub_zero,zero_div,mul_zero]

theorem normalized (hp : p ≠ 0) (hu : pair A A = 2) (r : ℝ) :
    pairing (mode p A r) (mode p A r) = 1 := by
  rw [pairing_mode hp,hu,sub_self,Real.cos_zero]
  norm_num

theorem quadratures (hp : p ≠ 0) (A B : Tensor ℝ) (r : ℝ) :
    pairing (mode p A (r+Real.pi/2)) (mode p B r) = 0 := by
  rw [pairing_mode hp,add_sub_cancel_left,Real.cos_pi_div_two,mul_zero,zero_div]

theorem shift_zero (hp : p ≠ 0) (h : TT p A) (r : ℝ) (X : Vec R) :
    pairing (mode p A r) ((tangent X).X (flat 0)) = 0 := by
  have e := region.symmetric (flat 0) (HJ.U 1) (mode p A r) ((tangent X).X (flat 0))
  rw [potential_hessian p h,HJ.U_hess_shift,map_smul,LinearMap.smul_apply,
    smul_eq_mul,map_zero,LinearMap.zero_apply] at e
  exact (mul_eq_zero.mp e).resolve_left (half_pos (freqSq_pos hp)).ne'

theorem trace_zero (h : TT p A) (r : ℝ) (f s : R) :
    pairing (mode p A r) (pack (f • delta,s)) = 0 := by
  rw [mode,pairing_pack,Symbol.test,Symbol.contract,zero_mul,add_zero,
    pair_mul,pair_comm,tensor_trace h,mul_zero,map_zero]

def readout (hp : p ≠ 0) (h : TT p A) (r : ℝ) : HJ.SpatialTangent →ₗ[ℝ] ℝ :=
  HJ.linearShifts.liftQ (pairing (mode p A r)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,rfl⟩
    exact shift_zero hp h r X)

theorem readout_apply (hp : p ≠ 0) (h : TT p A) (r : ℝ) (w : Fields J) :
    readout hp h r (HJ.linearShifts.mkQ w) = pairing (mode p A r) w := rfl

#print axioms pairing_mode
#print axioms pairing_other
#print axioms normalized
#print axioms shift_zero
#print axioms trace_zero
#print axioms readout_apply
end ADM.Quantum.LatticeTT
