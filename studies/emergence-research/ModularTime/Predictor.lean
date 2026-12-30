import ModularTime.Horizontal

/-! Short-step predictors in a fixed spectral representation. -/
namespace ModularTime.Physical
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo SignalRead MeasureTheory Real DateBit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace ComplexConjugate
noncomputable section
variable {d : ℕ} {C : Clock d} {L : ℝ}
open Filter Topology
def scale (n : ℕ) : ℂ := ((n:ℂ)/2) * Complex.I
def observed (C : Clock d) (n : ℕ) (i : Fin d) : ℝ :=
  (n:ℝ) * sin (C.energy i/n)

theorem obs (n : ℕ) : D (observed C n) =
    scale n • (C.propagator (1/n) - (C.propagator (1/n))ᴴ) := by
  rw [DateBit.adjoint,Clock.propagator,Clock.propagator,diagonal_sub,
    ← diagonal_smul,D]
  congr 1
  ext i : 1
  rw [Pi.smul_apply,smul_eq_mul,mul_neg,← neg_sub _ (wave (C.energy i * (1/↑n))),DateBit.sine]
  simp only [observed,scale,Complex.ofReal_mul,Complex.ofReal_natCast,mul_one_div]
  linear_combination ((n:ℂ)*↑(sin (C.energy i/n)))*Complex.I_sq

theorem adjoint_prediction (n : ℕ) (U : Frame (Fin d)) :
    (scale n • (U.valᴴ-U.val)).IsHermitian := by
  have h : star (scale n) = -scale n := by simp [scale]
  show (scale n • (U.valᴴ-U.val))ᴴ = _
  rw [conjTranspose_smul,h,conjTranspose_sub,conjTranspose_conjTranspose,neg_smul,
    ← smul_neg,neg_sub]

theorem norm_scalar (n : ℕ) : ‖scale n‖ = (n:ℝ)/2 := by
  simp [scale]

theorem estimate (Z U : Frame (Fin d)) (n : ℕ) (W : CMat (Fin d)) :
    ‖ket ((scale n • (Z.val-Z.valᴴ))*W - W*(scale n • (U.valᴴ-U.val)))‖ ≤
     (n:ℝ) * ‖ket (Z.val * W * U.val - W)‖ := by
  rw [Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
  change ‖scale n • ket ((Z.val-Z.valᴴ)*W - W*(U.valᴴ-U.val))‖ ≤ _
  rw [norm_smul,norm_scalar]
  exact (mul_le_mul_of_nonneg_left (unit_sub W Z U)
    (by positivity : 0 ≤ (n:ℝ)/2)).trans_eq (by ring)

theorem square_sum (A : CMat (Fin d)) :
    ‖ket A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,sum_comm]
  rfl

def drift (C : Clock d) (W : CMat (Fin d)) (n : ℕ) :=
  ‖ket ((D C.energy - D (observed C n)) * W)‖

theorem decay (C : Clock d) (W : CMat (Fin d)) :
    Tendsto (drift C W) atTop (𝓝 0) := by
  have t : Tendsto (fun n => (drift C W n)^2) atTop (𝓝 0) := by
    simp only [drift,square_sum,D,diagonal_sub,diagonal_mul]
    convert tendsto_finset_sum univ (fun i _ => tendsto_finset_sum univ (fun j _ =>
      (((tendsto_const_nhds (x := (C.energy i:ℂ))).sub (sine_limit (C.energy i)).ofReal
        ).mul_const (W i j)).norm.pow 2)) using 2
    simp
  have e := t.sqrt
  simpa only [sqrt_zero,drift, Real.sqrt_sq (norm_nonneg _)]
    using e

theorem approximate [NeZero d] (R : Orbit C) {W : CMat (Fin d)} (w : W * Wᴴ = R.init)
    (budget : R.path.budget L) (n : ℕ) :
    ∃ (V : Frame (Fin d)) (y : Fin d → ℝ),
    ‖ket (D C.energy * (W * V.val) - W * V.val * D y)‖ ≤ L + drift C W n := by
  obtain ⟨U,q⟩ := chord_unit R w (1/n)
  let K := scale n • (U.valᴴ-U.val)
  have k : K.IsHermitian := adjoint_prediction _ _
  let V := k.eigenvectorUnitary
  have h : K * V.val = V.val * D k.eigenvalues := by
    let y := k.eigenvalues
    have m : K = V.val * D y * V.valᴴ := spec k
    exact (congrArg (· * V.val) m).trans (by rw [Matrix.mul_assoc,left,Matrix.mul_one])
  have s := (estimate ⟨_,C.unitary (1/n)⟩ U n W).trans
    ((mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (n:ℝ))).trans
      (PathClock.lower R.path R.step (fun x y => R.elapsed x.val y.val) budget n))
  have j : ‖ket (D (observed C n) * W - W * K)‖ ≤ L := by
    rw [obs]; exact s
  refine ⟨V,k.eigenvalues,?_⟩
  rw [← Matrix.mul_assoc,Matrix.mul_assoc W,← h,← Matrix.mul_assoc,
    ← Matrix.sub_mul,unit_right]
  have a : D C.energy * W - W * K =
      D (observed C n) * W - W * K + (D C.energy - D (observed C n))*W := by
    rw [Matrix.sub_mul]; abel
  rw [a]
  exact (norm_add_le (ket (D (observed C n) * W - W * K))
    (ket ((D C.energy - D (observed C n))*W))).trans (add_le_add_right j _)

end
end ModularTime.Physical
