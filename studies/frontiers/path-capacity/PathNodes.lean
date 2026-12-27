import Frontiers.path_capacity.extensions.PathCoordinates

/-! Exact finite replacement, preserving the average state and the mean
entropy. In particular this is not a convergence statement about meshes. -/
namespace PathMoments.Source
open Real Matrix SignalInfo SignalRead MeasureTheory Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T]
  [OpensMeasurableSpace T] {d : ℕ} (R : Source T d)
  (μ : Measure T) [IsProbabilityMeasure μ]

def average : CMat (Fin d) := Matrix.of fun i j => ∫ x, R.state x i j ∂μ

variable [NeZero d] {n : ℕ} {p : Fin n → ℝ} {t : Fin n → T}

theorem read_state (a : R.recorded μ t p) (sp : ∑ i, p i = 1) :
    (R.sample t).mix p = R.average μ := by
  apply Matrix.ext
  intro i j
  have u := R.read_plus a sp i j
  have v := R.read_plus a sp j i
  have m := (u.add v).halve
  have k := (u.sub v).halve
  have r (x : T) : (R.plus i j x + R.plus j i x)/2 = (R.state x i j).re := by
    rw [R.minus i j,plus]; ring
  have w (x : T) : (R.plus i j x - R.plus j i x)/2 = (R.state x i j).im := by
    rw [R.minus i j,plus]; ring
  have l := m.exact_sum
  have h := k.exact_sum
  simp only [r] at l
  simp only [w] at h
  have z := sum_exists μ (R.regular.matrix_elem i j)
  apply Complex.ext
  · simp only [sample,Ensemble.mix,average,Matrix.sum_apply,smul_apply,smul_eq_mul,
      Function.comp_apply,of_apply,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    exact l.trans (Complex.reCLM.integral_comp_comm z)
  · simp only [sample,Ensemble.mix,average,Matrix.sum_apply,smul_apply,smul_eq_mul,
      Function.comp_apply,of_apply,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero]
    exact h.trans (Complex.imCLM.integral_comp_comm z)

variable [LinearOrder T]

theorem nodes : ∃ m : ℕ, m+1 ≤ d^2+1 ∧ ∃ (u : Fin (m+1) → T) (q : Fin (m+1) → ℝ),
    StrictMono u ∧ (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧
    (R.sample u).mix q = R.average μ ∧
    (∑ i, q i * R.entropy (u i)) = ∫ x, R.entropy x ∂μ := by
  obtain ⟨m,b,u,q,h,z,r,k⟩ := quadrature μ R.coordinates_cont
  have v : R.recorded μ u q := fun i => Match.coord i (sum_exists μ R.coordinates_cont) k
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,← sq] at b
  exact ⟨m,b,u,q,h,z,r,R.read_state μ v r,(R.read_entropy v r).exact_sum⟩

theorem positive : (R.average μ).PosSemidef := by
  obtain ⟨_,_,u,_,_,hp,_,e,_⟩ := R.nodes μ
  rw [← e]
  exact (R.sample u).mix_pos hp

theorem unit_trace : (R.average μ).trace = 1 := by
  obtain ⟨_,_,u,_,_,_,sp,e,_⟩ := R.nodes μ
  rw [← e]
  simp only [Ensemble.mix,trace_sum,trace_smul,(R.sample u).tr,smul_eq_mul,mul_one,
    ← Complex.ofReal_sum,sp,Complex.ofReal_one]

def information := vNEntropy (R.positive μ).isHermitian - ∫ x, R.entropy x ∂μ

theorem preserve (m : (R.sample t).mix p = R.average μ)
    (h : (∑ i, p i * R.entropy (t i)) = ∫ x, R.entropy x ∂μ) (hp : ∀ i, 0 < p i) :
    (R.sample t).chi hp = R.information μ := by
  rw [Ensemble.chi,information,SignalLab.congr_entropy m _ (R.positive μ).isHermitian,← h]
  rfl

end
end PathMoments.Source
