import SignalInfo.Extension.ThreeClass

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

variable [NeZero n]
theorem costOfZeros (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (g : G ∈ Feasible p c) (best : ∀ A ∈ Feasible p c, seriesEntropy A ≤ seriesEntropy G)
    {R : RMat (Fin n)} (a : R.PosSemidef) (d : ∀ i, R i i = p i)
    (e : ∀ i j, i ≠ j → R i j = Real.sqrt (p i*p j)*c i j)
    (nn : ∀ i j, i ≠ j → 0 ≤ c i j)
    (onEdge : ∀ i j, i ≠ j → 0 < c i j → G i j = Real.sqrt (p i*p j)*c i j)
    {s t : Fin n} (ne : s ≠ t) (zero : c s t = 0) (slack : 0 < G s t) :
    sSup (planValues hp c (fun i j => 0 < c i j)) = seriesEntropy G ∧
    sSup (planValues hp c (fun _ _ => True)) < seriesEntropy G := by
  obtain ⟨x,u,r,_,f⟩ := realize_bound hp sp (G := R) (c := c) (show R ∈ Feasible p c from
    ⟨a,d,fun i j b => (e i j b).ge⟩)
  have h (J : Fin n → Fin n → Prop) : (planValues hp c J).Nonempty := by
    refine ⟨info hp x,n,x,⟨u,f,?_⟩,rfl⟩
    intro i j b _
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))).ne'
    rw [closeness,← gram_norm hp,r,toComplex,Matrix.map_apply,Complex.norm_real,
      Real.norm_eq_abs,e i j b,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (nn i j b))]
  refine ⟨(exactPairs hp sp sym lt g best (h (fun i j => 0 < c i j))).mpr onEdge,lt_of_le_of_ne ?_ ?_⟩
  · obtain ⟨pd,off,tight,_⟩ := maximizer_kkt hp sp sym lt g best
    obtain ⟨y,v,k⟩ := planReduce hp (planMax hp (h (fun _ _ => True))).1
    rw [← k,← exact_price g sp pd tight]
    exact pure_bound (matLog_isHermitian _) off hp sp y v.1 v.2.1
  intro q
  have b := (exactPairs hp sp sym lt g best (h (fun _ _ => True))).mp q s t ne trivial
  rw [zero,mul_zero] at b
  exact slack.ne' b

set_option maxHeartbeats 850000 in
theorem pathPrescribed {b : ℝ} (p : 0 < b) (h : b^2 = 1/2) :
    ∃ G ∈ Feasible third (pathFloor b), (∀ A ∈ Feasible third (pathFloor b),
      seriesEntropy A ≤ seriesEntropy G) ∧
    sSup (planValues thirds (pathFloor b) (fun i j => 0 < pathFloor b i j)) = seriesEntropy G ∧
    sSup (planValues thirds (pathFloor b) (fun _ _ => True)) < seriesEntropy G := by
  obtain ⟨a,_,_,G,g,k,_,s⟩ := pathThree p h
  have lt : b < 1 := by nlinarith
  have sym : ∀ i j, pathFloor b i j = pathFloor b j i := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have lim : ∀ i j, i ≠ j → pathFloor b i j < 1 := by
    intro i j _; fin_cases i <;> fin_cases j <;> norm_num [pathFloor,lt]
  have edges (i j) : 0 < pathFloor b i j ↔ Adjacent i j := by
    fin_cases i <;> fin_cases j <;> norm_num [pathFloor,Adjacent,p]
  have nn (i j) (_ : i ≠ j) : 0 ≤ pathFloor b i j := by
    fin_cases i <;> fin_cases j <;> norm_num [pathFloor,p.le]
  have bind := (pathOptimum thirds thirds_sum sym lim (fun i j => (edges i j).mpr)
    (fun i j ne w => le_antisymm (le_of_not_gt (mt (edges i j).mp w)) (nn i j ne)) g k).2.1
  refine ⟨G,g,k,costOfZeros thirds thirds_sum sym lim g k a.1 a.2.1 ?_ nn
    (fun i j _ z => (bind i j ((edges i j).mp z)).2) (by decide) rfl s⟩
  intro i j ne
  simp only [third,Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 1/3)]
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | norm_num [pathFloor,arc]

set_option maxHeartbeats 850000 in
theorem cyclePrescribed {b : ℝ} (p : 0 < b) (l : b < 1/2) :
    sSup (planValues (uniformPos (n := 4)) (fourFloor b)
      (fun i j => 0 < fourFloor b i j)) = seriesEntropy (fannesGibbs b) ∧
    sSup (planValues (uniformPos (n := 4)) (fourFloor b) (fun _ _ => True)) <
      seriesEntropy (fannesGibbs b) := by
  have h : b < 1 := by linarith
  obtain ⟨g,k,_⟩ := cycleOptimal p h
  refine costOfZeros uniformPos uniformSum ?_ ?_ g k (fannesAbsH_posDef p l).posSemidef
    ?_ ?_ ?_ ?_ (s := 0) (t := 2) (by decide) ?_ ?_
  · intro i j; unfold fourFloor; fin_cases i <;> fin_cases j <;> rfl
  · intro i j ne; unfold fourFloor
    rcases cycleEntries b i j ne with ⟨e,_⟩|⟨e,_⟩ <;> simp [e,h]
  · intro i; fin_cases i <;> simp [uniform,fannesAbsH,unsignedC4]
  · intro i j ne
    rw [uniform,uniform,Real.sqrt_mul_self (by positivity)]
    simp [fannesAbsH,fourFloor,ne]
  · intro i j ne; unfold fourFloor
    rcases cycleEntries b i j ne with ⟨e,_⟩|⟨e,_⟩ <;> simp [e,p.le]
  · intro i j ne w
    unfold fourFloor at w ⊢
    rw [uniform,uniform,Real.sqrt_mul_self (by positivity)]
    rcases cycleEntries b i j ne with ⟨e,y⟩|⟨e,y⟩ <;> simp [e,y] at w ⊢
    ring
  · simp [fourFloor,unsignedC4]
  simp [fannesGibbs,unsignedC4,oppC4]; positivity

end SignalRead.Extension
