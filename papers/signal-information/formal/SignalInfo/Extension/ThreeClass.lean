import SignalInfo.Extension.Signed

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

variable {X : CMat (Fin 3)} {p₃ : Fin 3 → ℝ} {x : Vectors 3 d}

theorem signedReduction (hp : ∀ i, 0 < p₃ i) (u : SignalLab.Units x)
    (a : (gram p₃ x).PosDef) (nz : triple (gram p₃ x) ≠ 0)
    (δ : ℝ) (ab : |δ| = 1) (pr : triple (gram p₃ x) = ↑(δ * ‖triple (gram p₃ x)‖)) :
    let R := signedForm (gram p₃ x) δ
    R.PosDef ∧ ∃ w : Fin 3 → ℂ, (∀ i, ‖w i‖ = 1) ∧
      SignalLab.Units (rotate w x) ∧ gram p₃ (rotate w x) = toComplex R ∧
      (Gain hp (rotate w x) ↔ Gain hp x) ∧ (Drop hp (rotate w x) ↔ Drop hp x) := by
  intro R
  obtain ⟨w,m,e⟩ := signChanges a.isHermitian nz δ ab pr
  obtain ⟨v,b,c,f,g⟩ := rotateFacts hp u a w m
  have y : gram p₃ (rotate w x) = toComplex R := by ext i j; rw [g,e]
  have s : R.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    have k : ‖gram p₃ x j i‖ = ‖gram p₃ x i j‖ := by rw [← a.isHermitian.apply j i,norm_star]
    simp [R,signedForm,h,Ne.symm h,k]
  refine ⟨realOfPD s (y ▸ b),w,m,v,y,?_,?_⟩
  · unfold Gain; rw [c,f]
  unfold Drop; rw [c,f]

def negativeLog (B : RMat (Fin 3)) :=
  ∃ h : B.PosDef, ∃ i j, i ≠ j ∧ matLog h.isHermitian i j < 0

/-- Proposition 1. Nonzero product means that none of the three pairs is orthogonal. -/
theorem threeClass (hp : ∀ i, 0 < p₃ i) (sp : ∑ i, p₃ i = 1)
    (u : SignalLab.Units x) (lin : LinearIndependent ℂ x) (nz : triple (gram p₃ x) ≠ 0) :
    let P := triple (gram p₃ x)
    (P.im ≠ 0 → Gain hp x ∧ Drop hp x) ∧
    (0 < P → Drop hp x ∧ (Gain hp x ↔ negativeLog (signedForm (gram p₃ x) 1))) ∧
    (P < 0 → Gain hp x ∧ ¬Drop hp x) := by
  intro P
  have a := independentPD hp lin
  obtain ⟨up,down⟩ := phaseChange hp sp u a nz
  have l : 0 < ‖P‖ := norm_pos_iff.mpr nz
  refine ⟨?_,?_,?_⟩
  · intro im
    have b : P.re^2 < ‖P‖^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      nlinarith [sq_pos_of_ne_zero im]
    exact ⟨up (by change P.re < ‖P‖; nlinarith),
      down (by change -‖P‖ < P.re; nlinarith)⟩
  · intro h
    obtain ⟨r,i⟩ := Complex.pos_iff.mp h
    have t : P = (P.re:ℂ) := Complex.ext rfl i.symm
    have z : P = ↑((1:ℝ)*‖P‖) := by rw [t,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r,one_mul]
    obtain ⟨b,w,m,v,y,g,_⟩ := signedReduction hp u a nz 1 (by norm_num) z
    refine ⟨down (by change -‖P‖ < P.re; linarith),?_⟩
    have pos (i j) (ne : i ≠ j) : 0 ≤ signedForm (gram p₃ x) 1 i j := by simp [signedForm,ne]
    have q := gramStrict hp v (rotateFacts hp u a w m).2.1
    rw [← g,← strict_iff hp sp q,strict_gain_iff hp sp b.posSemidef v y pos q]
    refine ⟨?_,fun ⟨_,k⟩ => Or.inr k⟩
    rintro (⟨j,k⟩|k)
    · exact ((b.eigenvalues_pos j).ne' k).elim
    exact ⟨b,k⟩
  intro h
  have hi := Complex.pos_iff.mp (neg_pos.mpr h)
  have r : P.re < 0 := by simpa using hi.1
  have i : P.im = 0 := by simpa using hi.2.symm
  have t : P = (P.re:ℂ) := Complex.ext rfl i
  have z : P = ↑((-1:ℝ)*‖P‖) := by
    rw [t,Complex.norm_real,Real.norm_eq_abs,abs_of_neg r,neg_one_mul,neg_neg]
  obtain ⟨b,w,_,v,y,_,k⟩ := signedReduction hp u a nz (-1) (by norm_num) z
  refine ⟨up (by change P.re < ‖P‖; linarith),?_⟩
  rw [← k]
  rintro ⟨_,j,o,c,f⟩
  exact f.not_ge (no_drop hp sp b.posSemidef v y (by intro i j ne; simp [signedForm,ne]) j o c)

end SignalRead.Extension
