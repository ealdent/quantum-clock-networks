import GowdyOperator

/-!
# The finite scalar floor of the accumulated Gowdy observable

Integrate first. Each forward mode is positive and has mean at least
k times half the interval length. The loss from the vacuum mean to
the completed-square floor is bounded by the squared pair coefficient
divided by this positive lower bound.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

def Positive (F : Form) : Prop := 0 < F.mean ∧ ‖F.pair‖ ≤ F.mean

def frequency (F : Form) := Real.sqrt (F.mean^2 - ‖F.pair‖^2)

def strength (F : Form) := F.mean + frequency F

theorem frequency_eq (F : Form) : frequency F = Real.sqrt F.det := by
  rw [frequency,F.pair_sq,sub_sub_cancel]

theorem frequency_nonneg (F : Form) : 0 ≤ frequency F := Real.sqrt_nonneg _

variable {F : Form}

theorem Positive.strength_pos (h : Positive F) : 0 < strength F :=
  add_pos_of_pos_of_nonneg h.1 (frequency_nonneg F)

theorem Positive.sq (h : Positive F) : (frequency F)^2 = F.mean^2 - ‖F.pair‖^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h.2 2))

theorem Positive.difference (h : Positive F) :
    (F.mean-frequency F) * strength F = ‖F.pair‖^2 := by
  unfold strength
  nlinarith [h.sq]

theorem Positive.strength_sq (h : Positive F) :
    (strength F)^2 + ‖F.pair‖^2 = 2 * strength F * F.mean := by
  unfold strength
  nlinarith [h.sq]

theorem Positive.loss (h : Positive F) {b : ℝ} (hb : 0 < b) (hm : b ≤ F.mean) :
    0 ≤ F.mean - frequency F ∧ F.mean - frequency F ≤ ‖F.pair‖^2 * b⁻¹ := by
  have h0 := h.strength_pos
  have he : F.mean-frequency F = ‖F.pair‖^2 / strength F :=
    (eq_div_iff h0.ne').mpr h.difference
  rw [he,← div_eq_mul_inv]
  exact ⟨by positivity,div_le_div_of_nonneg_left (sq_nonneg _) hb
    (hm.trans (le_add_of_nonneg_right (frequency_nonneg _)))⟩

variable {k s a t : ℝ}

theorem raw_mean_pos (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    k/2 ≤ (raw k s t).mean ∧ ‖(raw k s t).pair‖ ≤ (raw k s t).mean := by
  have hp : 0 ≤ (raw k s t).mean := by
    unfold Form.mean raw quadratic
    positivity
  have h := raw_pair_sq hk hs ht
  constructor
  · nlinarith [sq_nonneg ‖(raw k s t).pair‖]
  nlinarith [sq_nonneg k,norm_nonneg (raw k s t).pair]

theorem integral_mean_lower (hk : 0 < k) (hs : 0 < s) (ha : 0 < a) (hat : a ≤ t) :
    (t-a) * (k/2) ≤ (integrated k s a t).mean := by
  have ht := ha.trans_le hat
  rw [integrated_mean hk s ha ht]
  have h := intervalIntegral.integral_mono_on (f := fun _ => k/2) hat intervalIntegrable_const
    (mean_integrable hk s ha ht) fun x hx => (raw_mean_pos hk hs (ha.trans_le hx.1)).1
  rwa [intervalIntegral.integral_const,smul_eq_mul] at h

theorem integral_positive (hk : 0 < k) (hs : 0 < s) (ha : 0 < a) (hat : a < t) :
    Positive (integrated k s a t) := by
  have ht := ha.trans hat
  refine ⟨lt_of_lt_of_le (mul_pos (sub_pos.mpr hat) (half_pos hk))
    (integral_mean_lower hk hs ha hat.le),?_⟩
  rw [integrated_mean hk s ha ht,integrated_pair hk s ha ht]
  exact (intervalIntegral.norm_integral_le_integral_norm hat.le).trans
    (intervalIntegral.integral_mono_on hat.le (pair_integrable hk s ha ht).norm
      (mean_integrable hk s ha ht) fun x hx => (raw_mean_pos hk hs (ha.trans_le hx.1)).2)

structure Forward (A : Prescription) : Prop where
  pos : ∀ i, Positive (A.F i)
  lower : ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ (A.F i).mean

theorem forward (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hat : a < t) :
    Forward (accumulated hs ha ht) where
  pos i := integral_positive (UV.freq_pos i) hs ha hat
  lower := by
    refine ⟨(t-a)*(1/2),mul_pos (sub_pos.mpr hat) (by norm_num),fun i => ?_⟩
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (UV.freq_ge i)
      (by norm_num : (0:ℝ) ≤ 2)) (sub_nonneg.mpr hat.le)).trans
        (integral_mean_lower (UV.freq_pos i) hs ha hat.le)

def offset (A : Prescription) (i : ℕ) := 2 * (frequency (A.F i) - A.c i)

def bottom (A : Prescription) := ∑' i, offset A i

variable {A : Prescription}

theorem Forward.loss_summable (h : Forward A) :
    Summable (fun i => (A.F i).mean - frequency (A.F i)) := by
  obtain ⟨b,hb,hm⟩ := h.lower
  exact Summable.of_nonneg_of_le (fun i => ((h.pos i).loss hb (hm i)).1)
    (fun i => ((h.pos i).loss hb (hm i)).2) (A.pair.mul_right b⁻¹)

theorem Forward.offset_summable (h : Forward A) : Summable (offset A) := by
  refine ((A.scalar.of_abs.sub h.loss_summable).mul_left 2).congr ?_
  intro i
  unfold offset
  ring

#print axioms integral_positive
#print axioms forward
#print axioms Forward.offset_summable
end ADM.Gowdy.Operator.Spectrum
