import SignalInfo.Sharp.BlockLimit

/-! Reduction from a partition into arbitrary finite subspaces to the scalar
problem. No positivity assumption on the probability of an individual block. -/
noncomputable section
namespace SignalRead.Sharp
open SignalRead.GMT SignalRead.Extension
open SignalInfo SignalLab Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] {X : CMat E}

/-- Send the coordinate `u` to `(ℓ u, u)`. This is an isometry even when some
blocks have fewer coordinates than others. -/
theorem padBlocks (ℓ : E → Fin n) (a : X.PosSemidef) (tr : X.trace = 1) :
    ∃ Y : CMat (Fin n × E), ∃ y : Y.PosSemidef, Y.trace = 1 ∧
      (∀ i j, blk Y i j = blockSlice ℓ X i j) ∧
      vNEntropy (dephasePos Prod.fst y).isHermitian - vNEntropy y.isHermitian =
        vNEntropy (dephasePos ℓ a).isHermitian - vNEntropy a.isHermitian := by
  let W : Matrix (Fin n × E) E ℂ := Matrix.of fun z u => if z = (ℓ u,u) then 1 else 0
  have w : Wᴴ * W = 1 := by
    ext u v
    by_cases h : u = v
    · subst v
      simp [W,Matrix.mul_apply]
    simp [W,Matrix.mul_apply,h,Ne.symm h]
  have atBlock (M : CMat E) (i j : Fin n) (u v : E) :
      (W * M * Wᴴ) (i,u) (j,v) = if ℓ u = i ∧ ℓ v = j then M u v else 0 := by
    have r (k : Fin n) (x b : E) : (k,x) = (ℓ b,b) ↔ x = b ∧ ℓ x = k := by
      rw [Prod.mk.injEq]
      grind
    by_cases h : ℓ u = i <;> by_cases k : ℓ v = j <;> simp [W,Matrix.mul_apply,r,h,k]
  let Y := W * X * Wᴴ
  have y : Y.PosSemidef := a.mul_mul_conjTranspose_same W
  have d : dephase Prod.fst Y = W * dephase ℓ X * Wᴴ := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp only [dephase,of_apply,Y,atBlock]
    split_ifs <;> grind
  refine ⟨Y,y,?_,?_,?_⟩
  · unfold Y
    rw [trace_mul_cycle,w,Matrix.one_mul,tr]
  · intro i j
    ext u v
    exact atBlock X i j u v
  · rw [entropyIso w (dephasePos ℓ a) _ d,entropyIso w a _ rfl]

/-- The scalar Gram problem dominates every finite block density. Labels
may have zero mass. No assumption of invertibility or equal block sizes. -/
theorem blockReduction [NeZero n] [Nonempty E] (ℓ : E → Fin n)
    (a : X.PosSemidef) (tr : X.trace = 1) :
    0 ≤ blockMass ℓ X ∧ ∃ G : RMat (Fin n), G.PosSemidef ∧ G.trace = 1 ∧
      (∀ i j, 0 ≤ G i j) ∧ 1 + blockMass ℓ X ≤ ∑ i, ∑ j, G i j ∧
      -(∑ i, G i i * Real.log (G i i)) - seriesEntropy G ≤
        vNEntropy (dephasePos ℓ a).isHermitian - vNEntropy a.isHermitian := by
  obtain ⟨Y,y,t,b,e⟩ := padBlocks ℓ a tr
  obtain ⟨G,g,r,nn,m,d⟩ := limitBlocks y t
  refine ⟨blockNonneg ℓ X,G,g,r,nn,?_,d.trans_eq e⟩
  simpa only [offMass,b,blockMass] using m

end SignalRead.Sharp
