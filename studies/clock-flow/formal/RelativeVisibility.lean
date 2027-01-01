import ClockFlow.RelativePhase

/-! The blank test sees the difference of the two settings. The
phase is a basis choice, with no rate or elapsed duration. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {G W : Obs J} {M : Obs I}

omit [DecidableEq I] [DecidableEq J] in
theorem together {K : Type*} (T : Matrix K J ℂ) (X : Matrix J I ℂ) (M : Obs I) :
    onlySide T (onlySide X M) = onlySide (T*X) M := by
  simp only [onlySide,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq J] in
theorem lifted_side {K : Type*} (T : Matrix K J ℂ) (X : Matrix J I ℂ) :
    onlySide T (side X) = side (T*X) := by
  simp only [onlySide,side,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq J] in
theorem overlap_probability (d : density M) {c : ℂ}
    (p : Xᴴ*Y=c • (1 : Obs I)) :
    trace (side X * onlySide Y M) = conj c*c := by
  rw [from_input,side,← Matrix.mul_assoc,Matrix.mul_assoc (Yᴴ*X),scalar_overlap p,p,
    Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
    trace_smul,trace_smul,d.2,smul_eq_mul,smul_eq_mul,mul_one]

theorem amplitude (h : Images X Y) (w z : ℂ) :
    let G := plane X Y
    (frame G w * X)ᴴ * (frame G z * X) = ((1+conj w*z)/2) • (1 : Obs I) := by
  dsimp only
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (frame _ w)ᴴ,
    frame_overlap (plane_legal h),← Matrix.mul_assoc,spin,Matrix.mul_add,
    Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,h.left,(balanced h).2.1]
  module

theorem visibility (h : Images X Y) (d : density M) {w z : ℂ}
    (a : conj w*w=1) (b : conj z*z=1) :
    let G := plane X Y
    let E := onlySide (frame G w) (side X)
    let W := onlySide (frame G z) (onlySide X M)
    avg W E = (1+(conj w*z).re)/2 := by
  dsimp only
  have k : conj (conj w*z) * (conj w*z) = 1 := by
    rw [map_mul,starRingEnd_self_apply]
    linear_combination (conj z*z)*a+b
  rw [avg,together,lifted_side,overlap_probability d (amplitude h w z)]
  let t := conj w*z
  have p : conj ((1+t)/2) * ((1+t)/2) = (2+t+conj t)/4 := by
    rw [map_div₀,map_add,map_one,map_ofNat]
    linear_combination k/4
  rw [p]
  simp only [Complex.div_ofNat_re,Complex.add_re,show (2:ℂ).re = 2 by norm_num,Complex.conj_re]
  unfold t
  ring

end ClockFlow.RelativeCode
