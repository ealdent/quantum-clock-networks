import SignalInfo.Sharp.Blocks
import SignalInfo.Sharp.BlockRect
import SignalInfo.Sharp.Test

/-! Sharp entropy cost at a specified sum of off-diagonal block trace norms. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.Extension SignalRead.GMT SignalInfo SignalLab Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} [NeZero n] {a b : ℝ}

variable {E : Type} [Fintype E] [DecidableEq E] {ℓ : E → Fin n}

/-- The uniform projector on the scalar Gram space. -/
theorem scalarCost (hn : 2 ≤ n) {G : RMat (Fin n)} (g : G.PosSemidef)
    (t : G.trace = 1) (nn : ∀ i j, 0 ≤ G i j) (lb : 0 ≤ b) (total : 1 + b ≤ ∑ i, ∑ j, G i j) :
    b ≤ (n:ℝ)-1 ∧ Real.log n - h n ((1+b)/n) ≤
      -(∑ i, G i i * Real.log (G i i)) - seriesEntropy G := by
  have d : ∑ i, G i i = 1 := t
  have p : (flatProj n).trace = 1 := uniformSum
  have test : (1+b)/n ≤ (G * flatProj n).trace := by
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,flatProj,of_apply,← sum_mul]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right total (div_pos one_pos cardPos).le
  have up := test.trans (projectionLe g t flatPSD.isHermitian flatIdem p)
  have r : (1+b)/(n:ℝ) ∈ Set.Icc (1/(n:ℝ)) 1 :=
    ⟨div_le_div_of_nonneg_right (by linarith) cardPos.le,up⟩
  have q : ∑ i, G i i * flatProj n i i = 1/(n:ℝ) := by
    simp only [flatProj,of_apply,← sum_mul,d,one_mul]
  have w := projectionEntropy hn g t flatPSD.isHermitian flatIdem (fun i => G i i)
    (fun i => nn i i) (fun _ e => e) (div_pos one_pos cardPos)
    (by rw [d,mul_div_cancel₀ _ cardPos.ne']) q r test
  rw [Real.log_div one_ne_zero cardPos.ne',Real.log_one] at w
  exact ⟨by linarith [(div_le_iff₀ cardPos).mp up],by linarith⟩

/-- No rank, invertibility, or positive block mass hypothesis. The inequality
even allows empty blocks. See blockMassRect for the rectangular formula. -/
theorem dephasingBound [Nonempty E] (hn : 2 ≤ n) (ℓ : E → Fin n)
    {X : CMat E} (x : X.PosSemidef) (tx : X.trace = 1) :
    blockMass ℓ X ∈ Set.Icc 0 ((n:ℝ)-1) ∧
    Real.log n - h n ((1+blockMass ℓ X)/n) ≤
      vNEntropy (dephasePos ℓ x).isHermitian - vNEntropy x.isHermitian := by
  obtain ⟨l,G,g,t,nn,m,d⟩ := blockReduction ℓ x tx
  obtain ⟨u,w⟩ := scalarCost hn g t nn l m
  exact ⟨⟨l,u⟩,w.trans d⟩

theorem completeTotal (n : ℕ) [NeZero n] (c : ℝ) :
    (∑ i, ∑ j, completeGram n c i j) = 1+((n:ℝ)-1)*c := by
  simp [completeGram,flatProj,Matrix.one_apply,sum_add_distrib]
  field_simp [cardPos.ne']
  ring

/-- Every mass in the interval occurs with equality on every partition
into n nonempty blocks. One coordinate in each block suffices. -/
theorem dephasingWitness (hn : 2 ≤ n) (surj : Function.Surjective ℓ)
    (hb : b ∈ Set.Icc 0 ((n:ℝ)-1)) :
    ∃ X : CMat E, ∃ x : X.PosSemidef, X.trace = 1 ∧ blockMass ℓ X = b ∧
      vNEntropy (dephasePos ℓ x).isHermitian - vNEntropy x.isHermitian =
        Real.log n - h n ((1+b)/n) := by
  let c := b / ((n:ℝ)-1)
  have m := sub_pos.mpr (size hn)
  have r : c ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hb.1 m.le,(div_le_iff₀ m).mpr (by rw [one_mul]; exact hb.2)⟩
  have e : ((n:ℝ)-1)*c = b := mul_div_cancel₀ _ m.ne'
  obtain ⟨g,nn⟩ := completeClosed (n:=n) r
  obtain ⟨X,x,t,y,f⟩ := blockRealize surj g.1 (tr_one uniformSum g) nn
  rw [completeTotal,e] at y
  refine ⟨X,x,t,by linarith,?_⟩
  rw [f,completeCurve hn r,e]
  simp only [g.2.1,uniform,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,mul_div_cancel₀ _ cardPos.ne',one_mul,Real.log_div one_ne_zero cardPos.ne',
    Real.log_one,zero_sub,neg_neg]

end SignalRead.Sharp
