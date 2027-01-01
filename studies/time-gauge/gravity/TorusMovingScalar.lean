import TorusMovingScalarShift
import TorusMovingScalarSecant

/-! # Simultaneous scalar and shift estimates near the central data -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler Finset
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid scalar_polar)
open TorusLapse (Cap)
open TorusStaticKin (reduce)
open LatticeChart (scalarEq)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c ε η δ C K A : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {Y : Vec R} {f : R}


theorem ScalarPair.mono (h : ScalarPair u d z C ε) (hc : C ≤ K) :
    ScalarPair u d z K ε := by
  refine ⟨h.A,h.dA,h.strong.trans (mul_le_mul_of_nonneg_right hc (Rho.h2 _)),
    h.mean,?_,?_⟩
  · intro f
    exact (h.weak f).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (add_nonneg (L_nonneg _) (W_nonneg _))) (Rho.h1 _))
  intro hr f Y δ hy dy
  exact (h.shift hr f hy dy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc ((abs_nonneg _).trans (hy 0 0))) (sq_nonneg _))

theorem ScalarSecant.mono (h : ScalarSecant u d z d' z' C) (hc : C ≤ K) :
    ScalarSecant u d z d' z' K := by
  have he := mul_le_mul_of_nonneg_right hc
    (add_nonneg (norm_nonneg (d-d')) (norm_nonneg (z-z')))
  exact ⟨fun x => (h.A x).le he,fun x r => (h.dA x r).le he,
    fun hx => (h.strong hx).trans (mul_le_mul_of_nonneg_right he (Rho.h2 _))⟩

theorem scalar_near (u : Atlas s c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ p in 𝓝 (diagonal s), ScalarPair u p.1 p.2 K ε := by
  obtain ⟨C,hC,h⟩ := scalarD_near u
  obtain ⟨D,hD,ht⟩ := scalar_shift u
  let K := 1+C+D
  have hc : C ≤ K := by unfold K; linarith
  have hd : D ≤ K := by unfold K; linarith
  refine ⟨K,by unfold K; linarith,?_⟩
  intro ε he
  filter_upwards [scalarA_small u he,h ε he,ht] with p ha hp hq
  refine ⟨ha.1,ha.2,hp.1.trans (mul_le_mul_of_nonneg_right hc (Rho.h2 _)),
    hp.2.1,?_,?_⟩
  · intro f
    exact (hp.2.2 f).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (add_nonneg (L_nonneg _) (W_nonneg _))) (Rho.h1 _))
  intro hr f Y δ hy dy
  exact (hq hr f hy dy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd ((abs_nonneg _).trans (hy 0 0))) (sq_nonneg _))

#print axioms scalar_near
#print axioms scalar_secant
#print axioms scalar_split
#print axioms wind_remainder

end ADM.Quantum.Motion.Moving
