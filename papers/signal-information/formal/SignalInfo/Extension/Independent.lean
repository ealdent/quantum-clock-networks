import SignalInfo.Extension.Phases

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

theorem independentPD {x : Vectors n d} (hp : ∀ i, 0 < p i)
    (h : LinearIndependent ℂ x) : (gram p x).PosDef := by
  let w : Fin n → ℂˣ := fun i => Units.mk0 (Real.sqrt (p i) : ℂ)
    (by exact_mod_cast (Real.sqrt_pos.mpr (hp i)).ne')
  exact PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff.mpr (h.units_smul w))

theorem gramStrict {x : Vectors n d} (hp : ∀ i, 0 < p i) (u : SignalLab.Units x)
    (a : (gram p x).PosDef) (i j : Fin n) (ne : i ≠ j) :
    closeness x i j < 1 := by
  let A := gram p x
  let v : Fin n → ℂ := Pi.single i (A i j) - Pi.single j (p i : ℂ)
  have nz : v ≠ 0 := by
    intro h
    have s := congrFun h j
    simp [v,ne.symm,(hp i).ne'] at s
  have s (k : Fin n) (z : ℂ) : star (Pi.single k z : Fin n → ℂ) = Pi.single k (star z) := by
    funext l; by_cases e : l = k
    · subst l; simp
    simp [e]
  have r := a.2 v nz
  change 0 < star v ⬝ᵥ A.mulVec v at r
  have diag : ∀ k, A k k = p k := SignalLab.diag hp x u
  have e : A j i = star (A i j) := (a.isHermitian.apply j i).symm
  simp only [v,star_sub,s,sub_dotProduct,single_dotProduct,mulVec_sub,mulVec_single,
    Pi.sub_apply,Pi.smul_apply,show ∀ a b : ℂ, MulOpposite.op a • b = b*a from fun _ _ => rfl,col_apply,diag,e,
    Complex.star_def,Complex.conj_ofReal] at r
  have b : ‖A i j‖^2 < p i * p j := by
    have q := (Complex.pos_iff.mp r).1
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im] at q ⊢
    exact lt_of_mul_lt_mul_left (by linarith only [q] : p i * _ < p i * _) (hp i).le
  have y : ‖A i j‖ < Real.sqrt (p i * p j) := (Real.lt_sqrt (norm_nonneg _)).mpr b
  rw [show A = gram p x from rfl,gram_norm hp] at y
  exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using y :
    Real.sqrt (p i*p j) * closeness x i j < Real.sqrt (p i*p j) * 1) (Real.sqrt_nonneg _)

theorem realOfPD (h : G.IsHermitian) (a : (toComplex G).PosDef) : G.PosDef := by
  refine ⟨h,fun x nz => ?_⟩
  have v : (fun i => (x i:ℂ)) ≠ 0 := by
    intro e
    exact nz (funext fun i => Complex.ofReal_eq_zero.mp (congrFun e i))
  have y := (Complex.pos_iff.mp (a.2 _ v)).1
  simpa [dotProduct,mulVec,toComplex,Complex.re_sum,Complex.mul_re,Complex.im_sum] using y

end SignalRead.Extension
