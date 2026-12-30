import ModularTime.Basis

/-! Transport of the experiment under one fixed change of energy basis.
In particular the Bures budget refers to the original, unrotated orbit. -/
namespace ModularTime.Physical
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo SignalRead MeasureTheory Real DateBit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace ComplexConjugate
noncomputable section
variable {d : ℕ} {C : Clock d} {L : ℝ}

variable {A B X Y : CMat (Fin d)} (V : Frame (Fin d))

theorem conjugate_entropy (a : A.IsHermitian) (b : B.IsHermitian)
    (e : B = V.valᴴ * A * V.val) : vNEntropy b = vNEntropy a := by
  let U : Frame (Fin d) := a.eigenvectorUnitary
  let T : Frame (Fin d) := ⟨_,dual_frame V⟩ * U
  apply vNEntropy_eq_of_unitary_diag b T.val (left T) (right T) a.eigenvalues
  change B = V.valᴴ * U.val * D _ * (V.valᴴ * U.val)ᴴ
  have p : A = U.val * D a.eigenvalues * U.valᴴ := spec a
  calc
    B = V.valᴴ * (U.val * D a.eigenvalues * U.valᴴ) * V.val :=
      e.trans (congrArg (fun M => V.valᴴ * M * V.val) p)
    _ = _ := by rw [conjTranspose_mul,conjTranspose_conjTranspose];simp only [Matrix.mul_assoc]

theorem rotate_output (X : CMat (Fin d)) :
    V.valᴴ * X * (V.valᴴ * X)ᴴ = V.valᴴ * (X*Xᴴ) * V.val := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem conjugate_angle [NeZero d] (a : A.PosSemidef) (b : B.PosSemidef)
    (x : X = V.valᴴ * A * V.val) (y : Y = V.valᴴ * B * V.val) :
    turn X Y ≤ turn A B := by
  apply antitone_arccos
  obtain ⟨W,q,e⟩ := aligned (A := A) b
  have m := overlap_le (V.valᴴ * CFC.sqrt A) (V.valᴴ * W)
  rwa [rotate_output,rotate_output,PathMoments.square a,q,← x,← y,
    conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc _ V.val V.valᴴ,right,Matrix.mul_one,e] at m

variable {F : Clock d} (R : Orbit C) (S : Orbit F)

/-- Apply the same function of each energy gap before or after rotation.
This covers both point dates and arbitrary probability integrals. -/
theorem rotate_cells (v : C.quiet V.val) (e : F.energy = C.energy)
    (w : S.init = V.valᴴ * R.init * V.val) (f : ℝ → ℂ)
    (a : ∀ i j, A i j = R.init i j * f (C.energy i-C.energy j))
    (b : ∀ i j, B i j = S.init i j * f (F.energy i-F.energy j)) :
    B = V.valᴴ * A * V.val := by
  ext i j
  rw [b,w,e]
  simp only [Matrix.mul_apply,Finset.sum_mul,conjTranspose_apply,a]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases p : C.energy k = C.energy j
  · by_cases q : C.energy l = C.energy i
    · rw [p,q]; ring
    simp [v l i q]
  simp [v k j p]

theorem angle_budget [NeZero d] (v : C.quiet V.val) (e : F.energy = C.energy)
    (w : S.init = V.valᴴ * R.init * V.val) (b : R.path.budget L) : S.path.budget L := by
  have m (t : Interval) : S.state t = V.valᴴ * R.state t * V.val :=
    rotate_cells V R S v e w (fun x => PathClock.wave (x*t.val)) (R.cell t) (S.cell t)
  intro n t h
  refine le_trans ?_ (b n t h)
  apply sum_le_sum
  intro i _
  exact conjugate_angle V (R.path.ps (t i.castSucc)) (R.path.ps (t i.succ))
    (m _) (m _)

theorem same_information [NeZero d] (μ : Measure Interval) [IsProbabilityMeasure μ]
    (v : C.quiet V.val) (e : F.energy = C.energy)
    (w : S.init = V.valᴴ * R.init * V.val) :
    S.path.information μ = R.path.information μ := by
  have m : S.avg μ = V.valᴴ * R.avg μ * V.val :=
    rotate_cells V R S v e w (fun x => ∫ t : Interval, PathClock.wave (x*t.val) ∂μ)
      (R.avg_cell μ) (S.avg_cell μ)
  have c : Mixed.entropy (spectrum S) = Mixed.entropy (spectrum R) :=
    conjugate_entropy V R.ps.isHermitian S.ps.isHermitian w
  have f : (∫ x, S.path.entropy x ∂μ) = ∫ x, R.path.entropy x ∂μ := by
    simp only [constant_entropy,c]
  exact congrArg₂ (fun a b : ℝ => a-b)
    (conjugate_entropy V (R.positive μ).isHermitian (S.positive μ).isHermitian m) f

end
end ModularTime.Physical
