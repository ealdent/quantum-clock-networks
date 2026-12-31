import SignalInfo.Extension.Isometry

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {G K : RMat (Fin n)} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}

/-- Nonzero entries of the optimum are exactly pairs in the same
connected component of the positive off-diagonal multipliers. -/
theorem activeComponent (off : Off K) (e : exp ℝ K = G) (i j : Fin n) :
    G i j ≠ 0 ↔ Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < K i j) i j := by
  obtain ⟨s,f⟩ := shifted K
  let M := K + s • (1 : RMat (Fin n))
  let U : Blocks (Fin n) Unit := Matrix.of fun _ _ => 1
  have u : Connection U := ⟨fun _ => rfl,fun _ _ => by simp [U],fun _ _ => by simp [U]⟩
  have m (i j) : 0 ≤ M i j := f i j (or_iff_not_imp_right.mpr (off i j))
  have t : exp ℝ M = Real.exp s • G := by rw [translated,e]
  have a : G i j ≠ 0 ↔ exp ℝ M i j ≠ 0 := by
    rw [t,Matrix.smul_apply,smul_eq_mul]
    simp [(Real.exp_pos _).ne']
  rw [a]
  constructor
  · intro h
    obtain ⟨W,w⟩ := existsWalk m u h
    clear h a
    induction w with
    | nil => exact .refl
    | @step l b V W _ p _ ih =>
      by_cases lb : l = b
      · subst b; exact ih
      exact .tail ih ⟨lb,by simpa [M,lb] using p⟩
  intro r
  have w : ∃ W, Walk M U i j W := by
    clear a
    induction r with
    | refl => exact ⟨1,.nil⟩
    | @tail l b _ edge ih =>
      obtain ⟨V,v⟩ := ih
      exact ⟨_,v.step (show 0 < M l b by simpa [M,edge.1] using edge.2)
        (W := 1) rfl⟩
  obtain ⟨W,v⟩ := w
  exact (v.positive m).ne'

theorem rankRequirement {R : Ensemble n E} (hp : ∀ i, 0 < p i) (pd : G.PosDef)
    (h : Copies R p G) : n ≤ Fintype.card E := by
  obtain ⟨A,q,_,_,mass,_,b⟩ := h
  let Y : Matrix E (Fin n) ℂ := Matrix.of fun a i =>
    (Real.sqrt (p i) : ℂ) * ∑ k, A i a k
  have e : Yᴴ * Y = toComplex G := by
    ext i j
    have r := congrArg (fun B => ∑ k, ∑ l, B k l) (b i j)
    have t : (∑ k, ∑ l, (G i j • D (q j)) k l) = ↑(G i j) := by
      simp [D,diagonal_apply,Complex.real_smul,← Finset.mul_sum,← Complex.ofReal_sum,mass]
    change _ = (G i j : ℂ)
    dsimp only at r
    rw [← t,← r]
    simp only [Y,Matrix.mul_apply,conjTranspose_apply,of_apply,star_mul',star_sum,
      Matrix.smul_apply,Complex.real_smul,Complex.star_def,Complex.conj_ofReal,
      Real.sqrt_mul (hp i).le,Complex.ofReal_mul,Finset.mul_sum,Finset.sum_mul]
    conv_rhs => rw [sum_comm]; arg 2; ext l; rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro a _
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have unit : IsUnit (toComplex G) := pd.isUnit.map
    (Complex.ofRealHom.mapMatrix : RMat (Fin n) →+* CMat (Fin n))
  rw [← e] at unit
  have t := rank_mul_le_right (Yᴴ * Y)⁻¹ (Yᴴ * Y)
  rw [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp unit),rank_one,Fintype.card_fin] at t
  exact t.trans ((rank_mul_le_right _ _).trans (rank_le_card_height Y))

end SignalRead.Extension
