import ModularTime.HeatInformation
import ModularTime.StationaryCapacity

/-! Produce the two spectral frames of the heat-kernel problem from a
mixed density matrix. The right frame is allowed to depend on the date. -/
namespace ModularTime.Heat
open Real Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open PathClock SignalInfo SignalRead Matrix DateBit PathMoments
open scoped MatrixOrder ComplexOrder
variable {d n : ℕ} {C : Clock d} (R : Orbit C)
  (U V : Frame (Fin d)) (y : Fin d → ℝ)
def inv (U : Frame (Fin d)) : Frame (Fin d) := ⟨_,Physical.dual_frame U⟩
def auxClock (C : Clock d) (y : Fin d → ℝ) : Clock d := {C with energy := y}
def free (C : Clock d) (y : Fin d → ℝ) (t : ℝ) : Frame (Fin d) :=
  ⟨_,(auxClock C y).unitary t⟩
def diff (C : Clock d) (y : Fin d → ℝ) (i : Index (Fin d)) := C.energy i.1 - y i.2
def undo (C : Clock d) (V : Frame (Fin d)) (y : Fin d → ℝ) (t : ℝ) :=
  free C y t * inv V

theorem twisting (C : Clock d) (t : ℝ) (M : CMat (Fin d)) :
    mat (twist (vec M) (diff C y) t) =
      C.propagator t * M * (free C y t).valᴴ := by
  ext i k
  simp only [mat,twist,vec,diff,free,auxClock,Clock.propagator,Matrix.of_apply,
    diagonal_conjTranspose,mul_diagonal,diagonal_mul,Pi.star_apply,sub_mul,← wave_difference]
  ring

theorem adapted (t : ℝ) :
    inFrame U (undo C V y t)
      (twist (vec (Physical.amp R * V.val)) (diff C y) t) =
      U.val * (C.propagator t * Physical.amp R) := by
  rw [inFrame,twisting]
  change _ * _ * ((free C y t).val * V.valᴴ) = _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (free C y t).valᴴ,SignalRead.left,Matrix.one_mul,
    SignalRead.right,Matrix.mul_one]

theorem norm_init :
    Mixed.size (vec (Physical.amp R * V.val)) = 1 := by
  apply Complex.ofReal_injective
  rw [← trace_norm,trace_mul_comm,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ V.val V.valᴴ,SignalRead.right,Matrix.mul_one,Physical.out,
    Physical.normalized,Complex.ofReal_one]

theorem diagonal_right (t : ℝ) :
    let X := U.val * (C.propagator t * Physical.amp R)
    Xᴴ * X = D (Physical.spectrum R) := by
  intro X
  unfold X
  have f : (C.propagator t)ᴴ * C.propagator t = 1 := SignalRead.left ⟨_,C.unitary t⟩
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ U.valᴴ,SignalRead.left,
    Matrix.mul_one,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (C.propagator t)ᴴ,
    f,Matrix.mul_one,Physical.inside]

theorem diagonal_left (t : Fin n → Interval) (q : Fin n → ℝ) :
    mix q (fun j => U.val * (C.propagator (t j).val * Physical.amp R)) =
      U.val * (R.path.sample t).mix q * U.valᴴ := by
  simp only [mix,Ensemble.mix,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U.val _ (_ * _)ᴴ,
    DateBit.transport,Physical.out]
  rfl

theorem energy (W : CMat (Fin d)) :
    ∑ i, ‖vec W i‖^2 * (diff C y i)^2 =
      ‖ket (D C.energy * W - W * D y)‖^2 := by
  rw [Physical.square_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  simp only [vec,diff,Matrix.sub_apply,D,diagonal_mul,mul_diagonal]
  rw [mul_comm (W i k),← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

end
end ModularTime.Heat
