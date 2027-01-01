import VolumeCauchy
import ConeFront

/-! # An endpoint statistic built from position probabilities

The statistic uses probabilities of open half-lines. Values of a
representative on null sets cannot move it.
-/
noncomputable section
namespace ADM.Cone.Volume
open KG MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 800000

def mass (g : ℝ → ℂ) := ∫ x : ℝ, ‖g x‖^2

def tail (g : ℝ → ℂ) (r : ℝ) := (∫ x in Ioi r, ‖g x‖^2) / mass g

def endpoint (T : ℝ → ℝ) := sInf {r | T r = 0}

variable {g : ℝ → ℂ} {B r : ℝ}

theorem norm_integrable (hc : Continuous g) (hs : HasCompactSupport g) :
    Integrable (fun x => ‖g x‖^2) := by
  simp only [sq]
  exact (hc.norm.mul hc.norm).integrable_of_hasCompactSupport
    (hs.norm.mul_right (f' := fun x => ‖g x‖))

theorem mass_pos (hc : Continuous g) (hs : HasCompactSupport g) (he : RightEdge g B) :
    0 < mass g := by
  obtain ⟨x,_,hx⟩ := he.approach _ (sub_lt_self B zero_lt_one)
  exact trace_positive hc hs ⟨x,hx⟩

theorem tail_range (hc : Continuous g) (hs : HasCompactSupport g)
    (he : RightEdge g B) (r : ℝ) : 0 ≤ tail g r ∧ tail g r ≤ 1 := by
  have h := mass_pos hc hs he
  exact ⟨div_nonneg (integral_nonneg fun _ => sq_nonneg _) h.le,
    (div_le_one h).mpr (setIntegral_le_integral (norm_integrable hc hs)
      (Eventually.of_forall (fun _ => sq_nonneg _)))⟩

theorem tail_pos (hc : Continuous g) (hs : HasCompactSupport g)
    (he : RightEdge g B) (hr : r < B) : 0 < tail g r := by
  obtain ⟨x,hx,hg⟩ := he.approach r hr
  refine div_pos ?_ (mass_pos hc hs he)
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (norm_integrable hc hs).integrableOn).mpr
  exact ((hc.norm.pow 2).isOpen_support.inter isOpen_Ioi).measure_pos _
    ⟨x,pow_ne_zero 2 (norm_ne_zero_iff.mpr hg),hx⟩

theorem tail_zero (he : RightEdge g B) (hr : B ≤ r) : tail g r = 0 := by
  rw [tail, setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by
    rw [he.vanish x (hr.trans_lt hx)]
    simp), zero_div]

theorem tail_edge (hc : Continuous g) (hs : HasCompactSupport g) (he : RightEdge g B) :
    endpoint (tail g) = B := by
  have h : {r | tail g r = 0} = Ici B := by
    ext r
    exact ⟨fun hz => le_of_not_gt (fun h => (tail_pos hc hs he h).ne' hz), tail_zero he⟩
  rw [endpoint, h, csInf_Ici]

theorem miss_probability (hc : Continuous g) (hs : HasCompactSupport g)
    (he : RightEdge g B) (hr : r < B) :
    Tendsto (fun n : ℕ => (1-tail g r)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (tail_range hc hs he r).2)
    (sub_lt_self _ (tail_pos hc hs he hr))

#print axioms norm_integrable
#print axioms mass_pos
#print axioms tail_range
#print axioms tail_pos
#print axioms tail_zero
#print axioms tail_edge
#print axioms miss_probability
end ADM.Cone.Volume
