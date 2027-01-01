import GravOrderedSection

/-! Passing from order on actual configurations to order on the variance–Chern half-plane.
No continuity assumption on the joint amplitude is used. -/
noncomputable section
namespace ADM.Quantum.GravStationary.Ordered
open TorusSpace (R avg)
open Polynomial HalfFock HalfFock.Moments HalfFock.Variance
open scoped NNReal
open Filter Topology
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

open Stationary (Critical)
open Weight (OrderPositive)
variable (u : Interaction) (r : Critical u)

theorem substitute_limit (L : Bivariate →ₗ[ℂ] ℂ) (p : Bivariate) :
    Tendsto (fun n => L (universal u r (substitute u n p))) atTop (𝓝 (L p)) := by
  induction p using bi_induction with
  | mono m j =>
    simp only [substitute_power,map_smul,smul_eq_mul]
    simpa using (coeff_limit m).mul_const (L (monomial j (X ^ m)))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | smul c p hp =>
    simp only [map_smul,smul_eq_mul]
    exact hp.const_mul c

def OnPlane (L : Bivariate →ₗ[ℂ] ℂ) : Prop :=
  ∀ p, (∀ x, Nonnegative (value p x)) → Nonnegative (L p)

private theorem nonneg_limit {f : ℕ → ℂ} {z : ℂ}
    (h : Tendsto f atTop (𝓝 z)) (hp : ∀ i, Weight.OrderTest.Nonneg (f i)) :
    Nonnegative z := by
  have ha (i : ℕ) : (f i).im = 0 ∧ 0 ≤ (f i).re := by
    obtain ⟨r,hr,e⟩ := hp i
    rw [e,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,hr⟩
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp h)
    (tendsto_const_nhds.congr fun i => (ha i).1.symm),
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h)
      (Eventually.of_forall fun i => (ha i).2)⟩

theorem ordered {J : Test u →ₗ[ℂ] ℂ} (hj : Joint u r J) (hp : OrderPositive J) :
    OnPlane (J.comp (canonical u)) := by
  intro p hv
  refine nonneg_limit (substitute_limit u r (J.comp (canonical u)) p) fun n => ?_
  change Weight.OrderTest.Nonneg
    (((J.comp (canonical u)).comp (universal u r)) (substitute u n p))
  rw [reconstruct u r hj]
  apply hp
  intro z
  rw [substitute_at]
  obtain ⟨hi,hr⟩ := hv (point n z)
  exact ⟨_,hr,Complex.ext rfl hi⟩

#print axioms substitute_limit
#print axioms ordered
end ADM.Quantum.GravStationary.Ordered
