import Frontiers.path_capacity.extensions.PairBound

/-! Exact binary optimum for any angular budget up to a right angle. -/
namespace PathCode
open Real Matrix Finset SignalInfo SignalRead Polynomial
noncomputable section

def fair (_ : Fin 2) : ℝ := 1/2

theorem fair_pos (i : Fin 2) : 0 < fair i := by norm_num [fair]
theorem fair_one : ∑ i, fair i = 1 := by norm_num [fair]

def pairMatrix (c : ℝ) : RMat (Fin 2) := !![1/2,c/2;c/2,1/2]

theorem pair_ok {c : ℝ} (l : 0 ≤ c) (r : c ≤ 1) :
    (pairMatrix c).PosSemidef ∧
    seriesEntropy (pairMatrix c) = binEntropy ((1-c)/2) := by
  have h : (pairMatrix c).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [pairMatrix]
  have t : (pairMatrix c).trace = 1 := by norm_num [pairMatrix,trace,Fin.sum_univ_two]
  let v : Fin 2 → ℝ := ![(1-c)/2,(1+c)/2]
  have e : (pairMatrix c).charpoly = ∏ i, (X - C (v i)) := by
    rw [Matrix.charpoly,Matrix.det_fin_two,Fin.prod_univ_two]
    have a : (1-c)/2 = 1/2-c/2 := by ring
    have b : (1+c)/2 = 1/2+c/2 := by ring
    simp [pairMatrix,v,a,b]
    ring
  have n (i : Fin 2) : 0 ≤ v i := by fin_cases i <;> simp [v] <;> linarith
  obtain ⟨q,m⟩ := spectrum h t e n
  refine ⟨q,?_⟩
  rw [m,Fin.sum_univ_two,binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show 1-(1-c)/2 = (1+c)/2 by ring]
  rfl

theorem length_two {E : Type} [Fintype E] [DecidableEq E] (R : Ensemble 2 E) :
    cost R = angle R 0 1 := by
  change (∑ i : Fin 1, angle R i.castSucc i.succ) = _
  rw [Fin.sum_univ_one]
  rfl

theorem binary_ceiling {L : ℝ} (lo : 0 ≤ L) (hi : L ≤ π/2)
    {p : Fin 2 → ℝ} (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble 2 E) (l : cost R ≤ L) :
    R.chi hp ≤ binEntropy ((1-cos L)/2) := by
  rw [length_two] at l
  apply mixed_pair hp sp R (Real.cos_nonneg_of_mem_Icc ⟨by linarith,hi⟩) (cos_le_one _)
  rw [← cosine_angle]
  exact Real.antitoneOn_cos ⟨arccos_nonneg _,arccos_le_pi _⟩ ⟨lo,by linarith⟩ l

theorem binary_attained {L : ℝ} (lo : 0 ≤ L) (hi : L ≤ π/2) :
    ∃ x : SignalLab.Vectors 2 2, ∃ u : SignalLab.Units x, (∀ i a, (x i a).im = 0) ∧
      cost (pureSignals u) = L ∧ (pureSignals u).chi fair_pos = binEntropy ((1-cos L)/2) := by
  have h : 0 ≤ cos L := Real.cos_nonneg_of_mem_Icc ⟨by linarith,hi⟩
  have z := pair_ok h (cos_le_one L)
  have d (i : Fin 2) : pairMatrix (cos L) i i = fair i := by fin_cases i <;> rfl
  obtain ⟨x,u,r,g,e⟩ := real_code fair_pos fair_one z.1 d
  refine ⟨x,u,r,?_,e.trans z.2⟩
  rw [length_two]
  apply angle_eq lo (by linarith)
  apply exact_root u fair_pos g h
  change cos L/2 = Real.sqrt ((1/2:ℝ)*(1/2)) * cos L
  rw [Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

end
end PathCode
