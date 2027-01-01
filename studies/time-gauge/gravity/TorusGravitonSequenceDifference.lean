import TorusGravitonSequenceEpochs

/-! # Signed elapsed time estimated from a single double interrogation -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}

variable {K : ℝ → End} {U : ℝ → ℝ → Motion}


def difference (T : ℝ) (b : Word n × Word n) := vote T b.2 - vote T b.1

def bad (T : ℝ) (n : ℕ) (s t ε : ℝ) :=
  Finset.univ.filter fun b : Word n × Word n => ε ≤ |difference T b - (t-s)|

def wrong (T : ℝ) (n : ℕ) (s t : ℝ) :=
  Finset.univ.filter fun b : Word n × Word n => difference T b * (t-s) ≤ 0

def price (T ε : ℝ) := 4*sensitivity T^2 / ε^2

theorem difference_risk (hn : 0 < n) (hs : |s| ≤ T) (ht : |t| ≤ T) :
    ∑ b : Word n × Word n,
      (draw s b.1 * draw t b.2) * (difference T b - (t-s))^2 ≤
      4 * sensitivity T^2 / n := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i : Word n, ∑ j : Word n,
        ((2*draw s i)*(draw t j*(vote T j-t)^2) + (2*(draw s i*(vote T i-s)^2))*draw t j) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hh : (difference T (i,j) - (t-s))^2 ≤
          2*(vote T j-t)^2 + 2*(vote T i-s)^2 := by
        simp only [difference]
        nlinarith [sq_nonneg ((vote T j-t)+(vote T i-s))]
      exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (draw_nonneg s i)
        (draw_nonneg t j))).trans_eq (by ring)
    _ = 2 * (∑ j : Word n, draw t j * (vote T j-t)^2) +
        2 * (∑ i : Word n, draw s i * (vote T i-s)^2) := by
      simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,draw_sum,mul_one]
      rw [← Finset.sum_mul,← Finset.mul_sum,draw_sum,mul_one,← Finset.mul_sum]
    _ ≤ _ := by
      refine (add_le_add (mul_le_mul_of_nonneg_left (vote_risk hn ht) (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left (vote_risk hn hs) (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

theorem ideal_error (M : End) (V : ℝ → Motion) (hn : 0 < n)
    (hs : |s| ≤ T) (ht : |t| ≤ T) (he : 0 < ε) :
    ∑ b ∈ bad T n s t ε, (pair M V n s t).ideal b ≤ price T ε / n := by
  rw [price,div_right_comm,le_div_iff₀' (sq_pos_of_pos he),Finset.mul_sum]
  refine le_trans ?_ (difference_risk hn hs ht)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (bad T n s t ε)) fun b _ _ =>
      mul_nonneg (mul_nonneg (draw_nonneg s b.1) (draw_nonneg t b.2)) (sq_nonneg _))
  apply Finset.sum_le_sum
  intro b hb
  rw [pair_ideal,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (draw_nonneg s b.1) (draw_nonneg t b.2))
  simpa only [sq_abs] using pow_le_pow_left₀ he.le (Finset.mem_filter.mp hb).2 2

theorem wrong_subset (h : ε ≤ |t-s|) : wrong T n s t ⊆ bad T n s t ε := by
  intro b hb
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ b,h.trans ?_⟩
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,sq_abs]
  have hd : difference T b * (t-s) ≤ 0 := (Finset.mem_filter.mp hb).2
  nlinarith [sq_nonneg (difference T b)]

theorem failure {V : ℝ → Motion} (hn : 0 < n) (hs : |s| ≤ T) (ht : |t| ≤ T)
    (he : 0 < ε) (hx : ‖x‖ = 1) (hd : 0 ≤ d)
    (hp : (pair M V n s t).Close x d) :
    ∑ b ∈ bad T n s t ε, ‖outgoing M V s t x b‖^2 ≤ 2*d + price T ε / n := by
  simp_rw [← pair_prob]
  have hh := (abs_le.mp (hp.event hd hx (bad T n s t ε))).2
  linarith [ideal_error M V hn hs ht he]

#print axioms difference_risk
#print axioms wrong_subset
#print axioms failure

end ADM.Quantum.Osgood.Pair.Sequence
