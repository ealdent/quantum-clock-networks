import ModularTime.HeatOrbit

/-! Uniform information bounds for Borel priors, including unrestricted
senders. The only speed input is the actual partition-angle budget. -/
namespace ModularTime.Heat
open Real Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open PathClock SignalInfo SignalRead Matrix DateBit PathMoments Filter Topology
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} [NeZero d] {C : Clock d} (R : Orbit C)
  (μ : Measure Interval) [IsProbabilityMeasure μ] {a L : ℝ}

theorem matrix_bound (V : Frame (Fin d)) (y : Fin d → ℝ) (ha : 0 < a) :
    let W := Physical.amp R * V.val
    R.path.information μ ≤ ‖ket (D C.energy * W - W * D y)‖^2 / (2*a) +
      log (1+√(a/(2*π))) := by
  intro W
  let h := (R.positive μ).isHermitian
  let U := inv h.eigenvectorUnitary
  let p := h.eigenvalues
  have g : U.val * R.avg μ * U.valᴴ = D p := by
    let B := h.eigenvectorUnitary
    have m : R.avg μ = B.val * D p * B.valᴴ := spec h
    change B.valᴴ * R.avg μ * B.valᴴᴴ = D p
    rw [conjTranspose_conjTranspose,m,← Matrix.mul_assoc,← Matrix.mul_assoc,
      SignalRead.left,Matrix.one_mul,Matrix.mul_assoc,SignalRead.left,Matrix.mul_one]
  obtain ⟨n,_,t,q,_,hq,sq,e,_⟩ := R.path.nodes μ
  let S : Signal (Fin (n+1)) (Fin d) := {
    q := q, t := fun i => (t i).val, A := vec W, E := diff C y, U := U,
    V := fun i => undo C V y (t i).val, p := p, s := Physical.spectrum R
    prob := fun i => (hq i).le, total := sq, times := fun i => (t i).property
    norm := norm_init R V
    mean := by
      unfold W
      simp_rw [adapted,diagonal_left,e]
      exact g
    inside := by
      intro j M
      unfold M W
      rw [adapted]
      exact diagonal_right R U _
  }
  have m : R.path.information μ = Mixed.entropy S.p - Mixed.entropy S.s := by
    rw [Source.information]
    simp [Physical.constant_entropy,Measure.real]
    rfl
  have k : 2 * S.charge a = ‖ket (D C.energy * W - W * D y)‖^2 / (2*a) := by
    rw [← energy y]
    change 2 * (∑ i, ‖vec W i‖^2 * tax a (diff C y i)) = _
    simp only [tax,mul_div_assoc',← sum_div]
    ring
  exact m.le.trans ((S.information ha).trans_eq (by rw [k]))

theorem all (ha : 0 < a) (b : R.path.budget L) :
    R.path.information μ ≤ L^2/(2*a) + log (1+√(a/(2*π))) := by
  have v := ((((Physical.decay C (Physical.amp R)).const_add L).pow 2).div_const (2*a)).add_const
    (log (1+√(a/(2*π))))
  rw [add_zero] at v
  apply ge_of_tendsto v
  filter_upwards with n
  obtain ⟨V,y,m⟩ := Physical.approximate R (Physical.out R) b n
  exact (matrix_bound R μ V y ha).trans (add_le_add_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) m 2) (by positivity)) _)

theorem interval {β : ℝ} (p : 0 < β) (b : R.path.budget L) :
    R.path.information μ ≤ β*L^2 + log (1+1/(2*√(π*β))) := by
  have h := all R μ (a := 1/(2*β)) (by positivity) b
  have w : √(1/(2*β)/(2*π)) = 1/(2*√(π*β)) := by
    rw [show 1/(2*β)/(2*π) = 1/(4*(π*β)) by ring,Real.sqrt_div (by positivity),
      Real.sqrt_one,Real.sqrt_mul (by norm_num)]
    rw [show √4 = (2:ℝ) by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  rw [w,show L^2/(2*(1/(2*β)))=β*L^2 by field_simp] at h
  exact h

/-- The leading constant is the full-period discrete Gaussian constant,
even with arbitrary spectrum, date law and initial density matrix. -/
theorem simple (lo : 0 < L) (b : R.path.budget L) :
    R.path.information μ ≤ 1/2 + log (1+L/√(2*π)) := by
  have h := all R μ (a := L^2) (by positivity) b
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq lo.le,
    show L^2/(2*L^2)=(1:ℝ)/2 by field_simp] at h
  exact h

end
end ModularTime.Heat
