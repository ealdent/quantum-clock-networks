import SignalInfo.Extension.Variation

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

variable {X : CMat (Fin 3)} {p₃ : Fin 3 → ℝ} {x : Vectors 3 d}

def Drop (hp : ∀ i, 0 < p i) (x : Vectors n d) :=
  ∃ (m : ℕ) (y : Vectors n m), SignalLab.Units y ∧
    (∀ i j, i ≠ j → closeness y i j ≤ closeness x i j) ∧ info hp y < info hp x

theorem phaseChange (hp : ∀ i, 0 < p₃ i) (sp : ∑ i, p₃ i = 1)
    (u : SignalLab.Units x) (a : (gram p₃ x).PosDef) (nz : triple (gram p₃ x) ≠ 0) :
    let P := triple (gram p₃ x)
    (P.re < ‖P‖ → Gain hp x) ∧ (-‖P‖ < P.re → Drop hp x) := by
  intro P
  let A := gram p₃ x
  have tr : A.trace = 1 := by simp [A, Matrix.trace,SignalLab.diag hp x u,← Complex.ofReal_sum,sp]
  have pos := (Complex.pos_iff.mp a.det_pos).1
  have bound := abs_le.mp (Complex.abs_re_le_norm P)
  have move (r : ℝ) (l : -‖P‖ ≤ r) (h : r ≤ ‖P‖)
      (s : 0 < A.det.re + 2*(r-P.re)) :
      ∃ y : Vectors 3 3, SignalLab.Units y ∧ (∀ i j, closeness y i j = closeness x i j) ∧
        (P.re < r → info hp x < info hp y) ∧ (r < P.re → info hp y < info hp x) := by
    obtain ⟨Y,b,e,m,k⟩ := varyTriple a nz l h s
    have g (i) := (e i).trans (SignalLab.diag hp x u i)
    obtain ⟨y,v,w,f⟩ := complexRealize hp b.posSemidef g
    have ty : Y.trace = 1 := by simp [Matrix.trace,g,← Complex.ofReal_sum,sp]
    refine ⟨y,v,?_,?_,?_⟩
    · intro i j
      apply mul_left_cancel₀ (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))).ne'
      rw [closeness,closeness,← gram_norm hp,← gram_norm hp,w,m]
    · intro d
      rw [gram_info hp x,f]
      apply detOrder a.posSemidef b.posSemidef tr ty
      intro t _
      rw [k]
      exact lt_add_of_pos_right _ (mul_pos (by norm_num) (sub_pos.mpr d))
    intro d
    rw [gram_info hp x,f]
    apply detOrder b.posSemidef a.posSemidef ty tr
    intro t _
    rw [k]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr d))
  change 0 < A.det.re at pos
  constructor
  · intro d
    obtain ⟨y,v,c,g,_⟩ := move _ (neg_le_self (norm_nonneg P)) le_rfl (by linarith)
    exact ⟨_,y,v,fun i j _ => (c i j).symm.le,g d⟩
  intro d
  let r := max ((P.re-‖P‖)/2) (P.re-A.det.re/4)
  have l : -‖P‖ ≤ r := le_max_of_le_left (by linarith)
  have k : r < P.re := max_lt (by linarith) (by linarith)
  have s : P.re-A.det.re/4 ≤ r := le_max_right _ _
  obtain ⟨y,v,c,_,g⟩ := move r l (k.le.trans bound.2) (by linarith)
  exact ⟨_,y,v,fun i j _ => (c i j).le,g k⟩

end SignalRead.Extension
