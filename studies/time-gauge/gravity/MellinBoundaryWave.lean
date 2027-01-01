import MellinBoundary
import MellinBoundaryLimit

/-! # One sequence of ADM polynomial waves for a whole conformal orbit

The calibration geometry is chosen once. Its normalization is constant
for all the conformal times. Restricting the finite waves to real scalar
coordinates gives genuine Gaussian Hilbert convergence, at each such metric,
for the vacuum plus the leading excitation. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Wheeler HJ Retarded
open HalfFock (embed P)
open HalfFock.Oscillator (amp)
open HalfFock.Oscillator.Profile (excited state_norm excited_norm)
open ShapeTime (Regular reference)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

variable {m c : ℝ} {z : Q}

open Filter
open scoped Topology
open HalfFock.Oscillator.Profile.Readout (probability projector)
open Moving (phaseAt detector visit)

/-- An actual finite ADM test with one constant calibration, fixed at z. -/
def boundaryWave (m c : ℝ) (b d : ℂ) (z : Q) (n : ℕ) : Wave :=
  b • seed + (d / (normalization m z:ℂ)) •
    (approximants (alpha m (rateH c)) n).sum (fun j a => a • Order.insertion 1 j)

/-- The corresponding polynomial on Gaussian scalar coordinates. -/
def cutoff (m c : ℝ) (b d : ℂ) (y : Q) (n : ℕ) : P :=
  b • (1:P) + d • ((‖embed (Moving.level m c reference y)‖:ℂ)⁻¹ •
    leading y (approximants (alpha m (rateH c)) n))

private theorem eval_sum (F : ℕ →₀ ℂ) (y : Q) :
    (F.sum (fun j a => a • Order.insertion 1 j)).val y =
      F.sum (fun j a => a * (Order.insertion 1 j).val y) := by
  let ev : Wave →ₗ[ℂ] ℂ := {
    toFun := fun p => p.val y
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change ev (F.sum _) = _
  rw [Finsupp.sum,map_sum,Finsupp.sum]
  rfl

theorem boundaryWave_apply (hm : 0 < m) {y : Q} (hy : Regular y)
    (he : reference y = reference z) (c : ℝ) (b d : ℂ) (n : ℕ) (h : R) :
    (boundaryWave m c b d z n).val (fixed y (amp m • (nu y * h))) =
      (cutoff m c b d y n).val h := by
  have en : normalization m z = normalization m y := by rw [normalization,normalization,he]
  have ha := Complex.ofReal_ne_zero.mpr (amp_positive hm).ne'
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
    (Moving.level_ne m c (U := reference) (ShapeTime.reference_pos hy)))
  rw [boundaryWave,w_add,w_smul,seed_apply,w_smul,eval_sum,←leading_apply,
    en,normalization_level m c,Complex.ofReal_mul]
  change _ = b * (1:ℂ) + d * ((‖embed (Moving.level m c reference y)‖:ℂ)⁻¹ *
    (leading y (approximants (alpha m (rateH c)) n)).val h)
  field_simp

theorem cutoff_strong (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) :
    Tendsto (fun n => embed (cutoff m c b d z n)) atTop
      (𝓝 (embed (recovered hm hc hz b d))) := by
  simp only [cutoff,recovered_eq,Moving.pair,Moving.first,Moving.unit,map_add,map_smul]
  exact tendsto_const_nhds.add (((leading_strong m hc hz).const_smul _).const_smul _)

theorem cutoff_probability (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z)
    (b d : ℂ) (hd : b ≠ 0 ∨ d ≠ 0) (v : HalfFock.Space) :
    Tendsto (fun n => probability v (embed (cutoff m c b d z n))) atTop
      (𝓝 (probability v (embed (recovered hm hc hz b d)))) := by
  have hs := cutoff_strong hm hc hz b d
  have hn : ‖embed (recovered hm hc hz b d)‖ ^ 2 ≠ 0 := by
    rw [recovered_norm]
    rcases hd with h|h <;> positivity
  exact (((projector v).continuous.tendsto _).comp hs).norm.pow 2 |>.div (hs.norm.pow 2) hn

/-- The same finite waves, without changing their calibration at different
clock readings, yield the intrinsic cosine law in the limit. -/
theorem boundaryWave_detector (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (s t : ℝ) :
    (∀ n h, (boundaryWave m c 1 (phaseAt m t) z n).val
      (fixed (visit c s z) (amp m • (nu (visit c s z) * h))) =
        (cutoff m c 1 (phaseAt m t) (visit c s z) n).val h) ∧
    Tendsto (fun n => probability (detector (reference z))
      (embed (cutoff m c 1 (phaseAt m t) (visit c s z) n))) atTop
      (𝓝 ((1 + Real.cos (m*(t-s)))/2)) := by
  refine ⟨boundaryWave_apply hm (Moving.visit_regular c s hz) (Moving.visit_reference c s z)
    c 1 (phaseAt m t),?_⟩
  rw [←boundary_hand hm hc hz s t]
  exact cutoff_probability hm hc (Moving.visit_regular c s hz) _ _ (Or.inl one_ne_zero) _

#print axioms boundaryWave_apply
#print axioms cutoff_strong
#print axioms cutoff_probability
#print axioms boundaryWave_detector
end ADM.Quantum.Response.Mellin
