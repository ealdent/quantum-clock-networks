import SignalInfo.Extension.GoldenAlignment

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

open SignalInfo.BlockDomination SignalLab
variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {K G : RMat (Fin n)} {R : Ensemble n E} {U : Blocks (Fin n) E}
  {q : Fin n → E → ℝ}

/-- A return identity on the initial support suffices for a new
factorization of the same physical state. -/
theorem rotateAmp (R : Ensemble n E) (i : Fin n) (V : CMat E)
    (r : V * Vᴴ * D (R.weights i) = D (R.weights i)) :
    R.amp i * V * (R.amp i * V)ᴴ = R.state i := by
  let P := V * Vᴴ
  have t : (P - 1) * ((R.amp i)ᴴ * R.amp i) = 0 := by
    rw [R.inside,Matrix.sub_mul,Matrix.one_mul,r,sub_self]
  have z : (P - 1) * (R.amp i)ᴴ = 0 := by
    have h : ((P - 1) * (R.amp i)ᴴ) * ((P - 1) * (R.amp i)ᴴ)ᴴ = 0 := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
        Matrix.mul_assoc _ (R.amp i)ᴴ,t,Matrix.zero_mul]
    exact Matrix.self_mul_conjTranspose_eq_zero.mp h
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at z
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc V,z,R.output]

/-- Necessity in Theorem 7(c) using only the Golden--Thompson equality
route for the mixed bound. -/
theorem goldenNecessary [NeZero n] [Nonempty E] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (g : G ∈ Feasible p c) (best : ∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G)
    (R : Ensemble n E) (ob : obeys R c) (eq : R.chi hp = seriesEntropy G) : Copies R p G := by
  obtain ⟨pos,off,tight,_⟩ := maximizer_kkt hp sp sym lt g best
  have k := matLog_isHermitian g.1.isHermitian
  have e := exp_matLog _ pos
  obtain ⟨U,u⟩ := polarEdges R hp
  obtain ⟨r,V,v,s,t⟩ := goldenFrames hp sp k off (by rw [e,tr_one sp g]) ob
    (eq.trans (exact_price g sp pos tight).symm) u e g.2.1
  refine ⟨fun i => R.amp i * V i,fun i => R.weights (r i),
    fun i => rotateAmp R i (V i) (v.out i),
    fun i => R.wt _,fun i => R.normalized _,fun i j ne => congrArg _ (s i j ne),?_⟩
  intro i j
  have a := t i j
  rw [R.inter hp,Matrix.mul_smul,Matrix.smul_mul] at a
  rw [conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using a

end SignalRead.Extension
