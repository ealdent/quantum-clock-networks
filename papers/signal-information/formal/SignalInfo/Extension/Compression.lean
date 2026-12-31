import SignalInfo.Extension.Spectral

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {F : Type} [Fintype F] [DecidableEq F] {J : Matrix F E ℂ}

omit [DecidableEq F] in
theorem compressScore (j : Jᴴ * J = 1) (X Y : CMat F) (Z : CMat E) (t : ℝ) :
    score (Jᴴ * X * J) (Jᴴ * Y * J) Z t = score X Y (J * Z * Jᴴ) t := by
  have e (B : CMat E) (A : CMat F) :
      ((J * B * Jᴴ) * A).trace = (B * (Jᴴ * A * J)).trace := by
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm J]
    simp only [Matrix.mul_assoc]
  have g (A B : CMat E) : J*A*Jᴴ*(J*B*Jᴴ) = J*(A*B)*Jᴴ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Jᴴ J,j,Matrix.mul_one]
  have f : (J * Z * Jᴴ)ᴴ = J * Zᴴ * Jᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [score,score,f,g,g,e,e,e,e]

/-- Monotonicity for unnormalised corners. The two kernel inclusions
ensure the logarithms are evaluated only on the relevant supports. -/
theorem compression {X Y : CMat F} {A B : CMat E} (x : X.PosSemidef) (y : Y.PosSemidef)
    (a : A.PosSemidef) (b : B.PosSemidef) (j : Jᴴ * J = 1)
    (ha : A = Jᴴ * X * J) (hb : B = Jᴴ * Y * J)
    (s : ∀ v, Y *ᵥ v = 0 → X *ᵥ v = 0) (r : ∀ v, B *ᵥ v = 0 → A *ᵥ v = 0) :
    relative a b ≤ relative x y := by
  rw [relativeSpectral,relativeSpectral]
  apply compareCorners (fun i : F × F => x.isHermitian.eigenvalues i.1)
    (fun i => y.isHermitian.eigenvalues i.2) (weights x y)
    (fun i : E × E => a.isHermitian.eigenvalues i.1)
    (fun i => b.isHermitian.eigenvalues i.2) (weights a b)
    (fun _ => x.eigenvalues_nonneg _) (fun _ => y.eigenvalues_nonneg _) (weightsSupport x y s)
    (fun _ => a.eigenvalues_nonneg _) (fun _ => b.eigenvalues_nonneg _) (weightsSupport a b r)
  intro t ht
  obtain ⟨Z,h⟩ := scoreHit a.isHermitian.eigenvectorUnitary b.isHermitian.eigenvectorUnitary
    a.eigenvalues_nonneg b.eigenvalues_nonneg t ht
  have k := scoreBound x.isHermitian.eigenvectorUnitary y.isHermitian.eigenvectorUnitary
    x.eigenvalues_nonneg y.eigenvalues_nonneg t ht (J * Z * Jᴴ)
  have u : score A B Z t = score X Y (J * Z * Jᴴ) t := by rw [ha,hb,compressScore j]
  unfold inBasis at h k
  rw [← spec a.isHermitian,← spec b.isHermitian,u] at h
  rw [← spec x.isHermitian,← spec y.isHermitian,h] at k
  simpa only [Fintype.sum_prod_type,weights,quadraticCost] using k

end SignalRead.Extension
