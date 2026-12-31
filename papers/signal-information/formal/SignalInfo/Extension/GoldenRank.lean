import SignalInfo.Extension.GoldenEdges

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

theorem rankLive (v : E → ℝ) : (D v).rank = Fintype.card (Live v) := by
  classical
  rw [D,rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => Complex.ofReal_ne_zero)

theorem sumLive (R : Ensemble n E) :
    Fintype.card (Live (fibreWeight R.weights)) = ∑ i, (R.state i).rank := by
  let e : Live (fibreWeight R.weights) ≃ Σ i, Live (R.weights i) :=
    { toFun := fun z => ⟨z.val.1,z.val.2,z.property⟩
      invFun := fun z => ⟨(z.1,z.2.val),z.2.property⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  apply sum_congr rfl
  intro i _
  rw [← rankLive,← R.inside,← R.output,rank_conjTranspose_mul_self,
    rank_self_mul_conjTranspose]

theorem compressedRank {v : E → ℝ} {X : CMat E} (x : X.PosSemidef)
    (z : ∀ i, v i = 0 → X i i = 0) (r : (restrictQ v X).PosDef) :
    X.rank = Fintype.card (Live v) := by
  have f : X = includeQ v * restrictQ v X * (includeQ v)ᴴ := supported x v z
  apply le_antisymm
  · calc
      X.rank = (includeQ v * restrictQ v X * (includeQ v)ᴴ).rank := congrArg Matrix.rank f
      _ ≤ (includeQ v * restrictQ v X).rank := rank_mul_le_left _ _
      _ ≤ _ := rank_le_card_width _
  rw [← rank_of_isUnit _ r.isUnit]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- The compressed Gram matrix is faithful. Thus equality requires room
for the sum of all signal ranks, with arbitrary degeneracies allowed. -/
theorem goldenRank [NeZero n] [Nonempty E] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (k : K.IsHermitian) (off : Off K) (tr : (exp ℝ K).trace = 1)
    (ob : obeys R c) (eq : R.chi hp = cert p c K) (u : PolarEdges R p U) :
    let v := fibreWeight R.weights
    (restrictQ v (R.density p)).PosDef ∧
    (R.mix p).rank = (R.density p).rank ∧
    (R.density p).rank = ∑ i, (R.state i).rank ∧
    n ≤ ∑ i, (R.state i).rank ∧ (∑ i, (R.state i).rank) ≤ Fintype.card E := by
  intro v
  have h : (restrictQ v (R.density p)).PosDef := by
    rw [(goldenOptimal hp sp k off tr ob eq u).2.1]
    exact expDef ((restrictSelfAdjoint v (coupled_hermitian k u.adj)).add (supportLogHerm v))
  have a : (R.mix p).rank = (R.density p).rank := by
    rw [R.state_sum hp,Ensemble.density,rank_self_mul_conjTranspose,rank_conjTranspose_mul_self]
  have b := (compressedRank (R.density_pos p) (signalZero R hp) h).trans (sumLive R)
  refine ⟨h,a,b,?_,by rw [← b,← a]; exact rank_le_card_width _⟩
  rw [← sumLive]
  choose f _ t using fun i => exists_ne_zero_of_sum_ne_zero
    ((R.normalized i).trans_ne one_ne_zero)
  let g : Fin n → Live (fibreWeight R.weights) := fun i => ⟨(i,f i),t i⟩
  simpa using Fintype.card_le_of_injective g (fun _ _ e => congrArg (fun z => z.val.1) e)

end SignalRead.Extension
