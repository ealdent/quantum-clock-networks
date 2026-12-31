import SignalInfo.Extension.Lower

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {F : Type} [Fintype F] [DecidableEq F] {J : Matrix F E ℂ}

theorem lessTrace {M N P : CMat F} (m : (M-N).PosSemidef) (p : P.PosSemidef) :
    (N * P).trace.re ≤ (M * P).trace.re := by
  obtain ⟨Y,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp p.nonneg
  have g := (Complex.nonneg_iff.mp (m.mul_mul_conjTranspose_same Y).trace_nonneg).1
  rw [trace_mul_cycle,trace_mul_comm,← star_eq_conjTranspose,← h,Matrix.sub_mul,
    trace_sub,Complex.sub_re] at g
  exact sub_nonneg.mp g

theorem projectScore (j : (1 - Jᴴ * J).PosSemidef) {X Y : CMat F}
    (x : X.PosSemidef) (y : Y.PosSemidef) (Z : CMat E)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    score (Jᴴ * X * J) (Jᴴ * Y * J) Z t ≤ score X Y (J * Z * Jᴴ) t := by
  have e (B : CMat E) (A : CMat F) :
      ((J * B * Jᴴ) * A).trace = (B * (Jᴴ * A * J)).trace := by
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm J]
    simp only [Matrix.mul_assoc]
  have g (A : CMat E) :
      (J*(A*Aᴴ)*Jᴴ - J*A*Jᴴ*(J*Aᴴ*Jᴴ)).PosSemidef := by
    have w := j.mul_mul_conjTranspose_same (J*A)
    simp only [conjTranspose_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc] at w ⊢
    exact w
  have f : (J * Z * Jᴴ)ᴴ = J * Zᴴ * Jᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have b := g Zᴴ
  rw [conjTranspose_conjTranspose] at b
  rw [score,score,f,← e,← e,← e,← e]
  exact sub_le_sub le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (lessTrace (g Z) y) (sub_nonneg.mpr ht.2.le))
    (mul_le_mul_of_nonneg_left (lessTrace b x) ht.1.le))

theorem contraction {X Y : CMat F} {A B : CMat E} (x : X.PosSemidef) (y : Y.PosSemidef)
    (a : A.PosSemidef) (b : B.PosSemidef) (j : (1 - Jᴴ * J).PosSemidef)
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
  have u : score A B Z t ≤ score X Y (J * Z * Jᴴ) t := by
    rw [ha,hb]; exact projectScore j x y Z ht
  unfold inBasis at h k
  rw [← spec a.isHermitian,← spec b.isHermitian] at h
  rw [← spec x.isHermitian,← spec y.isHermitian] at k
  rw [h] at u
  simpa only [Fintype.sum_prod_type,weights,quadraticCost] using u.trans k

end SignalRead.Extension
