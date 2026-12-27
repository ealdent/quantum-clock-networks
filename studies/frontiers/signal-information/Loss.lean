import Frontiers.signal_information.extensions.PartialGraph
import Frontiers.signal_information.extensions.Strong

/-! A quantitative check on numerical optimizers. The estimate is for
the real scalar program. It does not compare different physical encodings. -/
namespace SignalRead
open SignalInfo SignalLab Matrix Finset
noncomputable section
variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
variable {edge : Fin n → Fin n → Prop}
variable {G H : RMat (Fin n)} {t : ℝ}

theorem graph_segment (g : partialGram p edge c G) (h : partialGram p edge c H)
    (x : 0 ≤ t) (y : t ≤ 1) : partialGram p edge c (between G H t) := by
  refine ⟨(g.1.smul (sub_nonneg.mpr y)).add (h.1.smul x),?_,?_⟩
  · intro i
    simp only [between,Matrix.add_apply,Matrix.smul_apply,g.2.1,h.2.1,smul_eq_mul]
    ring
  · intro i j ne e
    simp only [between,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (g.2.2 i j ne e) (sub_nonneg.mpr y),
      mul_le_mul_of_nonneg_left (h.2.2 i j ne e) x]

theorem graph_mass (sp : ∑ i, p i = 1) (g : partialGram p edge c G) : G.trace = 1 := by
  simp only [Matrix.trace,diag_apply,g.2.1,sp]

theorem loss (sp : ∑ i, p i = 1) (g : partialGram p edge c G)
    (best : ∀ H, partialGram p edge c H → seriesEntropy H ≤ seriesEntropy G)
    (h : partialGram p edge c H) :
    deviation G H ≤ 2 * (seriesEntropy G - seriesEntropy H) := by
  have d : 0 ≤ seriesEntropy G - seriesEntropy H := sub_nonneg.mpr (best H h)
  have bound (t : ℝ) (x : 0 < t) (y : t ≤ 1) :
      (1-t) * deviation G H ≤ 2 * (seriesEntropy G - seriesEntropy H) := by
    have a := (strong_entropy g.1 (graph_mass sp g) h.1 (graph_mass sp h) x.le y).trans
      (best _ (graph_segment g h x.le y))
    apply le_of_mul_le_mul_left _ x
    linarith
  by_contra! bad
  have pos : 0 < deviation G H := (by positivity : 0 ≤ 2 *
    (seriesEntropy G - seriesEntropy H)).trans_lt bad
  let z := 2 * (seriesEntropy G - seriesEntropy H) / deviation G H
  have small : z < 1 := (div_lt_one pos).mpr bad
  have nn : 0 ≤ z := div_nonneg (by positivity) pos.le
  obtain ⟨u,lo,hi⟩ := exists_between small
  have w := (div_lt_iff₀ pos).mp lo
  exact (not_le.mpr w) (by simpa using bound (1-u) (sub_pos.mpr hi) (by linarith))

theorem unique (sp : ∑ i, p i = 1) (g : partialGram p edge c G)
    (best : ∀ H, partialGram p edge c H → seriesEntropy H ≤ seriesEntropy G)
    (h : partialGram p edge c H) (e : seriesEntropy G ≤ seriesEntropy H) : G = H :=
  zero_deviation ((loss sp g best h).trans (by linarith))

end
end SignalRead
