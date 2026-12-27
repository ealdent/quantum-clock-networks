import Frontiers.path_capacity.extensions.QubitPoints

/-! Attain the two-parameter tradeoff between average fidelity and
average height, including the fully mixed limit. -/
namespace PathQubit
open Real Matrix SignalInfo SignalRead PathCode Finset
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {w r : ℝ}

theorem uniform (T : Ensemble 2 (Fin 2)) (e : ∀ i, height (T.state i) = w) :
    averageHeight T fair = w ∧
    T.chi fair_pos = ent (height (T.mix fair)^2) - ent (w^2) := by
  constructor
  · simp only [averageHeight,e,← Finset.sum_mul,fair_one,one_mul]
  · rw [Ensemble.chi,state_entropy (T.mix_pos fair_pos) (trace_mix T fair_one)]
    simp only [state_entropy (T.ps _) (T.tr _),e,← Finset.sum_mul,fair_one,one_mul]

theorem make_pair (a : 0 ≤ w) (b : w ≤ r) (c : r ≤ 1) :
    ∃ T : Ensemble 2 (Fin 2), (∀ i, height (T.state i) = w) ∧ averageHeight T fair = w ∧
      meanFidelity T fair = (1+r^2)/2 ∧ cost T = arccos r ∧
      T.chi fair_pos = ent (1-r^2+w^2) - ent (w^2) := by
  let x := Real.sqrt (1-r^2)
  let z := Real.sqrt (r^2-w^2)
  have xr : x^2 = 1-r^2 := Real.sq_sqrt (by nlinarith)
  have zr : z^2 = r^2-w^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ a b 2))
  have h : x^2+z^2 ≤ 1 := by linarith [sq_nonneg w]
  let T := reflected h
  have e : ∀ i, height (T.state i) = w := half_height h a (by linarith)
  obtain ⟨u,v⟩ := uniform T e
  have q := height_sq (T.mix_pos fair_pos)
  change height (T.mix fair) ^ 2 = 4 * ((reflected h).mix fair).det.re at q
  conv_rhs at q => rw [half_mix,point_det,Complex.ofReal_re]
  have j : height (T.mix fair) ^ 2 = 1-r^2+w^2 := by linarith
  have y := spread T fair_pos fair_one
  rw [u,j] at y
  have f : meanFidelity T fair = (1+r^2)/2 := by linarith
  have s : cos (cost T) = r := by
    rw [pair_value] at f
    have t : 0 ≤ cos (cost T) := by rw [length_two,cosine_angle];exact root_ge _ _
    exact (sq_eq_sq₀ t (a.trans b)).mp (by linarith)
  refine ⟨T,e,u,f,?_,?_⟩
  · rw [length_two,cosine_angle] at s
    rw [length_two,angle,s]
  · rwa [j] at v

theorem by_averages {f : ℝ} (a : 0 ≤ w) (b : w^2 ≤ 2*f-1) (c : f ≤ 1) :
    ∃ T : Ensemble 2 (Fin 2), (∀ i, height (T.state i) = w) ∧ averageHeight T fair = w ∧
      meanFidelity T fair = f ∧ T.chi fair_pos = ent (2*(1-f)+w^2) - ent (w^2) := by
  obtain ⟨T,e,m,v,_,q⟩ := make_pair a (le_sqrt_of_sq_le b)
    (sqrt_le_one.mpr (by linarith))
  have u := Real.sq_sqrt ((sq_nonneg _).trans b)
  rw [u] at v q
  refine ⟨T,e,m,by linarith,?_⟩
  rwa [show 2*(1-f)+w^2 = 1-(2*f-1)+w^2 by ring]

end
end PathQubit
