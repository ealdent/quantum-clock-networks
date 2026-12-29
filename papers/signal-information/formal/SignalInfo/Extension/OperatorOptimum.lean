import SignalInfo.Extension.PureOperator

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (b : HilbertBasis ℕ ℂ H) {x : Vectors n n} {p : Fin n → ℝ}
  {c : Fin n → Fin n → ℝ}

omit [CompleteSpace H] in
theorem embedEntry (x : Vectors n n) (i : Fin n) (a : ℕ) :
    ⟪b a,embedVec b x i⟫_ℂ = if h : a < n then x i ⟨a,h⟩ else 0 := by
  by_cases h : a < n
  · have t (k : Fin n) : a = k.val ↔ (⟨a,h⟩ : Fin n) = k :=
      ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
    simp [embedVec,inner_sum,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,h,t]
  · have t (k : Fin n) : a ≠ k.val := fun e => h (e.symm ▸ k.isLt)
    simp [embedVec,inner_sum,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,h,t]

theorem embedCoordinates (u : SignalLab.Units x) :
    coordinates ∘ embedPure b u = extend (pureSignals u) := by
  funext i
  suffices ∀ A B : Density, A.ρ = B.ρ → A = B by
    apply this
    funext a d
    change ⟪b a,proj (embedVec b x i) (b d)⟫_ℂ = padded (ray x i) a d
    rw [projAt,inner_smul_right,← inner_conj_symm (𝕜 := ℂ) (embedVec b x i) (b d),
      embedEntry,embedEntry,mul_comm]
    by_cases ha : a < n <;> by_cases hd : d < n <;>
      simp [ha,hd,padded,ray_entry]
  rintro ⟨a,_,_,_⟩ ⟨b',_,_,_⟩ e
  cases e
  rfl

def operatorFeasible (R : Fin n → State b) (c : Fin n → Fin n → ℝ) :=
  ∀ i j, i ≠ j → c i j ≤ traceRoot (R i) (R j)

theorem toKernels (R : Fin n → State b) (f : operatorFeasible b R c) :
    overlapFeasible (coordinates ∘ R) c := by
  intro i j ne
  obtain ⟨w,k,h⟩ := traceKernel (R i) (R j)
  exact ⟨w,_,k,h,f i j ne⟩

variable [NeZero n]

/-- Theorem 7(a) for bounded positive operators of trace one on a
Hilbert space with an arbitrary countably infinite orthonormal basis. -/
theorem operatorOptimum (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (le : ∀ i j, i ≠ j → c i j ≤ 1) :
    ∃ G ∈ Feasible p c, (∀ A ∈ Feasible p c, seriesEntropy A ≤ seriesEntropy G) ∧
      IsGreatest {s : ℝ | ∃ R : Fin n → State b, operatorFeasible b R c ∧
        opChi hp (fun i => (R i).pos) = s} (seriesEntropy G) ∧
      ∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i a, (x i a).im = 0) ∧
        operatorFeasible b (embedPure b u) c ∧
        opChi hp (fun i => (embedPure b u i).pos) = seriesEntropy G := by
  obtain ⟨G,g,best,cap,_⟩ := separableOptimum hp sp sym le
  obtain ⟨x,u,real,_,o,v⟩ := real_signals hp sp g
  have f : operatorFeasible b (embedPure b u) c := by
    intro i j ne
    rw [embedRoot]
    exact o i j ne
  have a := chiEq hp sp (embedPure b u)
  rw [embedCoordinates,embeddedValue hp sp,v] at a
  refine ⟨G,g,best,⟨⟨_,f,a⟩,?_⟩,x,u,real,f,a⟩
  rintro _ ⟨R,r,rfl⟩
  exact cap.2 ⟨_,toKernels b R r,(chiEq hp sp R).symm⟩

theorem operatorReplacement (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (R : Fin n → State b) :
    ∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i a, (x i a).im = 0) ∧
      (∀ i j, traceRoot (R i) (R j) ≤ fidelities (pureSignals u) i j) ∧
      opChi hp (fun i => (R i).pos) ≤ (pureSignals u).chi hp := by
  obtain ⟨x,u,a,f,h⟩ := separableReplacement hp sp (coordinates ∘ R)
  refine ⟨x,u,a,?_,(chiEq hp sp R).le.trans h⟩
  intro i j
  obtain ⟨w,k,t⟩ := traceKernel (R i) (R j)
  exact f i j w _ k t

end SignalRead.Extension
