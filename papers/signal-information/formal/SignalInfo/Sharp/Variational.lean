import SignalInfo.Sharp.VarGram
import SignalInfo.Mixed.Loss

/-! # Maximum weighted root fidelity at fixed Holevo information

The diagonal and common-ray Gram matrices give the entropy endpoints.
Moving to the common ray increases every Gram entry weakly. This makes
the entropy superlevel constraint exact even for weights with zeros. -/
noncomputable section
namespace SignalRead.Sharp
open SignalInfo SignalLab Matrix Finset

variable {n : ℕ} {p : Fin n → ℝ} {G H : RMat (Fin n)} {s : ℝ}

/-- Nonnegative real PSD Gram matrices, diagonal p, entropy at least s. -/
def programSet (p : Fin n → ℝ) (s : ℝ) :=
  {G ∈ Feasible p 0 | s ≤ seriesEntropy G}

theorem programCompact (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (s : ℝ) :
    IsCompact (programSet p s) := by
  have k := feasible_isCompact (c := 0) hp sp
  exact k.of_isClosed_subset (k.isClosed.isClosed_le continuousOn_const
    (seriesEntropy_continuousOn sp)) (fun _ h => h.1)

private theorem betweenFeasible (g : G ∈ Feasible p 0) (h : H ∈ Feasible p 0)
    {t : ℝ} (x : 0 ≤ t) (y : t ≤ 1) : between G H t ∈ Feasible p 0 := by
  have a : partialGram p (fun _ _ => True) 0 G :=
    ⟨g.1,g.2.1,fun i j ne _ => g.2.2 i j ne⟩
  have b : partialGram p (fun _ _ => True) 0 H :=
    ⟨h.1,h.2.1,fun i j ne _ => h.2.2 i j ne⟩
  have c := graph_segment a b x y
  exact ⟨c.1,c.2.1,fun i j ne => c.2.2 i j ne trivial⟩

theorem programConvex (sp : ∑ i, p i = 1) (s : ℝ) : Convex ℝ (programSet p s) := by
  intro G g H h a b ha hb ab
  have l : b ≤ 1 := by linarith
  rw [show a = 1-b by linarith]
  refine ⟨betweenFeasible g.1 h.1 hb l,?_⟩
  refine le_trans ?_ (strong_entropy g.1.1 (tr_one sp g.1) h.1.1 (tr_one sp h.1) hb l)
  have nn : 0 ≤ deviation G H := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have m := sub_nonneg.mpr l
  linarith only [mul_le_mul_of_nonneg_left g.2 m,mul_le_mul_of_nonneg_left h.2 hb,
    mul_nonneg (mul_nonneg hb m) nn]

theorem diagonalProgram (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (hs : s ≤ -(∑ i, p i * Real.log (p i))) : diagonal p ∈ programSet p s := by
  have ps : (diagonal p).PosSemidef := posSemidef_diagonal_iff.mpr (fun i => (hp i).le)
  have g : diagonal p ∈ Feasible p 0 :=
    ⟨ps,fun i => diagonal_apply_eq _ _,fun i j ne => by simp [ne]⟩
  refine ⟨g,?_⟩
  rw [seriesEntropy_eq_vNEntropy ps (tr_one sp g),
    vNEntropy_eq_of_unitary_diag _ 1 (by simp) (by simp) p]
  · exact hs
  · ext i j
    by_cases h : i = j <;> simp [toComplex,h]

/-- The weighted Gram matrix of identical signals. -/
def commonGram (p : Fin n → ℝ) : RMat (Fin n) :=
  Matrix.of fun i j => Real.sqrt (p i * p j)

theorem commonEndpoint (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) :
    commonGram p ∈ Feasible p 0 ∧ seriesEntropy (commonGram p) = 0 := by
  let A : Matrix Unit (Fin n) ℝ := Matrix.of fun _ i => Real.sqrt (p i)
  have e : commonGram p = Aᴴ * A := by
    ext i j
    simp [commonGram,A,Matrix.mul_apply,Real.sqrt_mul (hp i).le]
  have ps : (commonGram p).PosSemidef := e.symm ▸ posSemidef_conjTranspose_mul_self A
  refine ⟨⟨ps,fun i => Real.sqrt_mul_self (hp i).le,fun i j _ => ?_⟩,?_⟩
  · simp [commonGram,Real.sqrt_nonneg]
  let x : Vectors n 1 := fun _ _ => 1
  have u : SignalLab.Units x := by simp [SignalLab.Units,x]
  have g : gram p x = toComplex (commonGram p) := by
    ext i j
    rw [entries hp]
    simp [x,overlap,toComplex,commonGram]
  rw [← (same_info hp sp ps u g).2,info,vNEntropy_eq_of_unitary_diag _ 1
    (by simp) (by simp) (fun _ => 1)]
  · simp
  · ext i j
    have h : i = j := Subsingleton.elim _ _
    simp [x,avgState,Matrix.sum_apply,← Complex.ofReal_sum,sp,h]

/-- Every relaxed feasible point can be improved entrywise at the
prescribed entropy, with no rank or positive-definiteness assumption. -/
theorem exactLevel (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (hs : 0 ≤ s)
    (g : G ∈ programSet p s) :
    ∃ H ∈ Feasible p 0, seriesEntropy H = s ∧ ∀ i j, G i j ≤ H i j := by
  obtain ⟨a,z⟩ := commonEndpoint hp sp
  let f := between (commonGram p) G
  have m : Set.MapsTo f (Set.Icc 0 1) (Feasible p 0) :=
    fun _ ht => betweenFeasible a g.1 ht.1 ht.2
  have c : Continuous f := by unfold f between; fun_prop
  have v := (seriesEntropy_continuousOn sp).comp c.continuousOn m
  have start : (seriesEntropy ∘ f) 0 = 0 := by simp [f,between,z]
  have stop : (seriesEntropy ∘ f) 1 = seriesEntropy G := by simp [f,between]
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one v
    (show s ∈ Set.Icc ((seriesEntropy ∘ f) 0) ((seriesEntropy ∘ f) 1) from
      ⟨start.trans_le hs,g.2.trans_eq stop.symm⟩)
  refine ⟨f t,m ht,e,fun i j => ?_⟩
  have b := (abs_le.mp (entry_bound hp g.1.1 g.1.2.1 i j)).2
  simp only [f,between,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,commonGram,of_apply]
  linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr ht.2)]

/-- Use just the upper triangle, so each unordered pair occurs once. -/
def pairSum (w f : Fin n → Fin n → ℝ) :=
  ∑ i, ∑ j ∈ Finset.Ioi i, w i j * f i j

def weightedRoot (w : Fin n → Fin n → ℝ)
    {E : Type} [Fintype E] [DecidableEq E] (R : Ensemble n E) :=
  pairSum w (fun i j => root (R.state i) (R.state j))

/-- The objective is linear in the weighted Gram matrix. -/
def gramObjective (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ) : RMat (Fin n) →ₗ[ℝ] ℝ where
  toFun G := pairSum w (fun i j => G i j / Real.sqrt (p i * p j))
  map_add' G H := by
    simp only [pairSum,Matrix.add_apply,add_div,mul_add,sum_add_distrib]
  map_smul' t G := by
    simp only [pairSum,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable {w : Fin n → Fin n → ℝ}

theorem pairSumMono (hw : ∀ i j, i < j → 0 ≤ w i j) {f g : Fin n → Fin n → ℝ}
    (h : ∀ i j, i < j → f i j ≤ g i j) : pairSum w f ≤ pairSum w g := by
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  exact mul_le_mul_of_nonneg_left (h i j (mem_Ioi.mp hj)) (hw i j (mem_Ioi.mp hj))

/-- For a fixed positive prior and arbitrary nonnegative pair weights the
same value maximizes both the real matrix program and the weighted mean
root fidelity over all finite-dimensional mixed ensembles. A real pure
family in dimension n attains the value with exactly the target χ. The
bound even allows competitors with χ above target. The weights need
not sum to one. -/
theorem weightedVariational [NeZero n] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (hw : ∀ i j, i < j → 0 ≤ w i j)
    (hs : 0 ≤ s) (top : s ≤ -(∑ i, p i * Real.log (p i))) :
    ∃ G ∈ programSet p s, seriesEntropy G = s ∧
      IsMaxOn (gramObjective p w) (programSet p s) G ∧
      (∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i a, (x i a).im = 0) ∧
        gram p x = toComplex G ∧ (pureSignals u).chi hp = s ∧
        weightedRoot w (pureSignals u) = gramObjective p w G) ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble n E),
        s ≤ R.chi hp → weightedRoot w R ≤ gramObjective p w G := by
  obtain ⟨H,h,best⟩ := (programCompact hp sp s).exists_isMaxOn ⟨_,diagonalProgram hp sp top⟩
    (gramObjective p w).continuous_of_finiteDimensional.continuousOn
  obtain ⟨G,g,v,m⟩ := exactLevel hp sp hs h
  have up : gramObjective p w H ≤ gramObjective p w G :=
    pairSumMono hw fun i j _ => div_le_div_of_nonneg_right (m i j) (Real.sqrt_nonneg _)
  have maxG : IsMaxOn (gramObjective p w) (programSet p s) G :=
    fun _ k => (best k).trans up
  refine ⟨G,⟨g,v.ge⟩,v,maxG,?_,?_⟩
  · obtain ⟨x,u,r,e,c,f⟩ := realizeNonnegative hp sp g
    refine ⟨x,u,r,e,c.trans v,?_⟩
    unfold weightedRoot
    simp only [f]
    rfl
  · intro E _ _ _ R hr
    obtain ⟨A,a,c,f⟩ := dominatingGram hp sp R
    refine le_trans ?_ (maxG (show A ∈ programSet p s from ⟨a,hr.trans c⟩))
    refine pairSumMono hw (fun i j _ => ?_)
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))),mul_comm]
    exact f i j

end SignalRead.Sharp
