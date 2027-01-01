import TorusOrbitBoundDefect
import TorusOrbitBoundGraph

/-! # Error from clipping an arbitrary pair of Hamiltonian differentials

Off the identity region, the energy cost for the first differential compensates
the weighted summability of the second. A priori summability is needed only
for their *unclipped* Darboux series.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Osgood
open scoped Topology
open LatticeCharge (Site idx)
open TorusAtlas.Clip (Slots)
open LatticeAtlas (envelope envelope_pos)

set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {a B V J E D s t : ℝ} {x p : Slots} {z : ChartState} {L M : Differential}

private def weight (V : ℝ) (M : Differential) : Band → ℝ
  | .inl _ => V
  | .inr i => (TensorForm.K (idx i 0))^6 * (magBand M (.inr i) / envelope (idx i 0))

private theorem weight_nn (hV : 1 ≤ V) (M : Differential) (b : Band) :
    0 ≤ weight V M b := by
  cases b with
  | inl g => exact zero_le_one.trans hV
  | inr i =>
    exact mul_nonneg (by positivity) (div_nonneg (magBand_nonneg M (.inr i)) (envelope_pos _).le)

private theorem band_difference (ha : 0 < a) (hj : ClipBound a J)
    (hB : 1 ≤ B) (hV : 1 ≤ V) (hE : 0 ≤ E) (hz : ‖z.2‖ ≤ a/4)
    (hm : ∀ g : Fin 5, magBand M (.inl g) ≤ V)
    (hl : ∀ g, a/16 ≤ jointGap (world s t ha x p) z (.inl g) → magBand L (.inl g) ≤ B * E)
    (hw : ∀ i, a/16 ≤ jointGap (world s t ha x p) z (.inr i) →
      envelope (idx i 0) * magBand L (.inr i) ≤ B * (TensorForm.K (idx i 0))^6 * E)
    (b : Band) :
    |bandDar a x p L M b - bandDar a 0 0 L M b| ≤ 8 * J^2 * B * E * weight V M b := by
  have hB₀ := zero_le_one.trans hB
  by_cases he : jointGap (world s t ha x p) z b < a/16
  · have hv : jointGap (world s t ha x p) (s+t,z.2) b < a/16 := he
    rw [bandDar_near ha ((norm_fst_le _).trans hz) ((norm_snd_le _).trans hz) hv,
      sub_self,abs_zero]
    exact mul_nonneg (by positivity) (weight_nn hV M b)
  have h : magBand L b * magBand M b ≤ B*E*weight V M b := by
    cases b with
    | inl g =>
      exact mul_le_mul (hl g (le_of_not_gt he)) (hm g) (magBand_nonneg _ _) (mul_nonneg hB₀ hE)
    | inr i =>
      have hp := envelope_pos (idx i 0)
      have h := mul_le_mul_of_nonneg_right (hw i (le_of_not_gt he))
        (div_nonneg (magBand_nonneg M (.inr i)) hp.le)
      unfold weight
      convert h using 1
      · field_simp
      · ring
  refine (abs_sub _ _).trans ((add_le_add (hj.dar_all L M x p b)
    (hj.dar_all L M 0 0 b)).trans ?_)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ 8*J^2)).trans_eq ?_) <;> ring

private theorem sum_difference (hV : 1 ≤ V)
    (hs : Summable (waveDar a 0 0 L M))
    (hw : HasSum (fun i : Site => weight V M (.inr i)) D) (hD : D ≤ V)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ b, |bandDar a x p L M b - bandDar a 0 0 L M b| ≤ r * weight V M b) :
    Summable (waveDar a x p L M) ∧
      |fullDar a x p L M - fullDar a 0 0 L M| ≤ r * (6*V) := by
  have hd : Summable (waveDar a x p L M - waveDar a 0 0 L M) := by
    refine (hw.summable.mul_left r).of_norm_bounded fun i => ?_
    rw [Real.norm_eq_abs]
    exact h (.inr i)
  have hx : Summable (waveDar a x p L M) := by
    simpa only [Pi.sub_apply,sub_add_cancel] using hd.add hs
  refine ⟨hx,le_of_tendsto' ((finiteDar_limit hx).sub (finiteDar_limit hs)).abs ?_⟩
  intro R
  rw [← bandTotal_dar,← bandTotal_dar]
  refine (bandTotal_abs R h).trans (mul_le_mul_of_nonneg_left ?_ hr)
  have hw' := ((hw.summable.sum_le_tsum R
    (fun i _ => weight_nn hV M (.inr i))).trans_eq hw.tsum_eq).trans hD
  have he : ∑ g : Fin 5, weight V M (.inl g) = 5 * V := by simp [weight]
  rw [bandTotal,he]
  linarith only [hw']

/-- Estimate uniform in both differentials and all raw coordinates.
The reference scale is immaterial. Its two coordinate norms must lie inside
the inner quarter. The first differential has no separate summability premise. -/
theorem clip_difference (ha : 0 < a) (hB : 1 ≤ B) (hV : 1 ≤ V) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s t E : ℝ) (x p : Slots) (z : ChartState) (L M : Differential),
      0 ≤ E → ‖z.2‖ ≤ a/4 →
      Summable (waveDar a 0 0 L M) →
      (∀ g : Fin 5, magBand M (.inl g) ≤ V) →
      (∃ D : ℝ, HasSum (fun i : Site => (TensorForm.K (idx i 0))^6 *
        (magBand M (.inr i) / LatticeAtlas.envelope (idx i 0))) D ∧ D ≤ V) →
      (∀ g, a/16 ≤ jointGap (world s t ha x p) z (.inl g) → magBand L (.inl g) ≤ B * E) →
      (∀ i, a/16 ≤ jointGap (world s t ha x p) z (.inr i) →
        LatticeAtlas.envelope (idx i 0) * magBand L (.inr i) ≤ B * (TensorForm.K (idx i 0))^6 * E) →
      |fullDar a x p L M - plainDar L M| ≤ C * E := by
  obtain ⟨J,_,hj⟩ := clip_derivative_cap ha
  have hB₀ := zero_le_one.trans hB
  have hV₀ := zero_le_one.trans hV
  refine ⟨1 + 48 * J^2 * B * V,le_add_of_nonneg_right (by positivity),?_⟩
  rintro s t E x p z L M hE hz hs hm ⟨D,hw,hD⟩ hl hi
  have h := band_difference ha (show ClipBound a J from hj) hB hV hE hz hm hl hi
  have he := (sum_difference hV hs (D:=D) hw hD (by positivity) h).2
  rw [fullDar_origin ha] at he
  exact he.trans (by linarith only [hE])

#print axioms clip_difference
end ADM.Quantum.Motion.Moving
