import SignalInfo.Extension.Embed

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

section
variable {F : Type} [Fintype F] [DecidableEq F] {V : Matrix F E ℂ}

theorem entropyIso (v : Vᴴ * V = 1) {A : CMat E} (a : A.PosSemidef)
    {B : CMat F} (b : B.IsHermitian) (e : B = V * A * Vᴴ) :
    vNEntropy b = vNEntropy a.isHermitian := by
  obtain ⟨Y,f⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp a.nonneg
  change A = Yᴴ * Y at f
  have h : B = (V * Yᴴ) * (V * Yᴴ)ᴴ := by
    rw [e,f,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have g : (V * Yᴴ)ᴴ * (V * Yᴴ) = Y * Yᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc Y,v,Matrix.mul_one]
  exact (congr_entropy h _ _).trans ((vNEntropy_mul_conjTranspose_eq _).trans
    ((congr_entropy g _ _).trans ((vNEntropy_mul_conjTranspose_eq _).trans
      (congr_entropy f.symm _ _))))

theorem preserve (v : Vᴴ * V = 1) {R : Ensemble n E} {S : Ensemble n F}
    (e : ∀ i, S.state i = V * R.state i * Vᴴ) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    S.chi hp = R.chi hp ∧ fidelities S = fidelities R := by
  constructor
  · have a : S.mix p = V * R.mix p * Vᴴ := by
      simp only [Ensemble.mix,e,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [Ensemble.chi,Ensemble.chi,entropyIso v (R.mix_pos hp) _ a]
    exact congrArg (_ - ·) (sum_congr rfl fun i _ =>
      congrArg (p i * ·) (entropyIso v (R.ps i) _ (e i)))
  · funext i j
    rw [fidelities,fidelities,root,root,e,e,sqrtIso v (R.ps i),sqrtIso v (R.ps j)]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Vᴴ V,v,Matrix.mul_one,Matrix.mul_assoc V,nuclearIso V V v v]
end

variable {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ} [NeZero n]

omit [NeZero n] in
theorem exactEmbedding (R : Ensemble n (Fin n)) (hp : ∀ i, 0 < p i) :
    information (extend R) hp = ↑(R.chi hp) ∧ fidelity (extend R) = fidelities R := by
  have a := fun m (h : n ≤ m) => preserve (inclusionIso h) (cutExtend R h) hp
  constructor
  · apply Tendsto.limsup_eq
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m h =>
      congrArg (fun x : ℝ => (x : EReal)) (a m h).1.symm)
  · funext i j
    apply Tendsto.liminf_eq
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m h =>
      congrFun (congrFun (a m h).2.symm i) j)

/-- Coordinate version of Theorem 7(a). Every countable state is admitted,
even when its individual entropy is infinite. The maximum is attained
by zero-padding the real finite optimizer. -/
theorem countableOptimum (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (le : ∀ i j, i ≠ j → c i j ≤ 1) :
    ∃ G ∈ Feasible p c, (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) ∧
      IsGreatest {s : EReal | ∃ R : Fin n → Density, feasible R c ∧ information R hp = s}
        (seriesEntropy G : EReal) := by
  obtain ⟨G,h,best,cap⟩ := countableUpper hp sp sym le
  obtain ⟨x,u,_,_,r,t⟩ := real_signals hp sp h
  obtain ⟨a,b⟩ := exactEmbedding (pureSignals u) hp
  refine ⟨G,h,best,⟨extend (pureSignals u),?_,by rw [a,t]⟩,?_⟩
  · unfold feasible
    rw [b]
    exact r
  · rintro s ⟨R,f,rfl⟩
    exact cap R f

theorem replacement (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (R : Fin n → Density) :
    ∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i a, (x i a).im = 0) ∧
      (∀ i j, fidelity R i j ≤ fidelities (pureSignals u) i j) ∧
      information R hp ≤ ↑((pureSignals u).chi hp) := by
  have sym (i j : Fin n) : fidelity R i j = fidelity R j i := by
    unfold fidelity
    exact congrArg (fun f : ℕ → ℝ => liminf f atTop)
      (funext fun _ => root_symm _ _)
  obtain ⟨G,h,_,cap⟩ := countableUpper hp sp sym (fun i j _ => (fidelityBounds R i j).2)
  obtain ⟨x,u,real,_,o,v⟩ := real_signals hp sp h
  refine ⟨x,u,real,?_,by rw [v]; exact cap R (fun _ _ _ => le_rfl)⟩
  intro i j
  by_cases ne : i = j
  · subst j
    rw [fidelities,pure_root,closeness,overlap_self,u i,Complex.ofReal_one,norm_one]
    exact (fidelityBounds R i i).2
  exact o i j ne

end SignalRead.Extension
