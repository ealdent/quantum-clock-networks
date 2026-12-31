import SliceWeakIntegralFits

/-! # The full cubic norm bound for uniformly bounded weak spatial means -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : α → Op E} {a : α → ℝ} {H : β → Op E} {b : β → ℝ}
variable [CompleteSpace E]
theorem WeakDensity.contact_bounded [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {A B m : ℝ} (h : WeakDensity μ F (fun _ => A))
    (k : WeakDensity ν H (fun _ => B)) (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hc : ContactSets μ ν F H m) :
    ‖h.mean * k.mean - k.mean * h.mean‖ ≤ μ.real univ * (2 * A * (m * B)) := by
  have hb : ∀ᵐ x ∂μ, ‖F x * k.mean - k.mean * F x‖ ≤ 2 * A * (m * B) := by
    filter_upwards [hc,h.bound] with x hx ha
    obtain ⟨D,hD,hd,hcom⟩ := hx
    refine (k.localized _ hD hcom).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    calc
      _ ≤ 2 * ‖F x‖ * (m * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hB) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num))
        (by positivity)
  refine (h.commutator_le k.mean (integrable_const _) hb).trans_eq ?_
  rw [integral_const,smul_eq_mul]

attribute [local instance] cell_finite

/-- With constant caps at each slice, the norm itself obeys a cubic
bound, with the cap of the second reading explicit. -/
theorem GraphLaw.weak_bounded {G : Pair.Field E} {g : ℝ → X → Block E}
    {f : Frame} {t A : ℝ} {F : X → Op E} (c : GraphLaw f t G)
    (ht : OnBox G g t) (hF : LocalRead (jointReads G g) t F)
    (h : WeakDensity cell F (fun _ => A)) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, OnBox G g s → ∀ {H : X → Op E} {B : ℝ},
      LocalRead (jointReads G g) s H → ∀ k : WeakDensity cell H (fun _ => B), 0 ≤ B →
      ‖h.mean * k.mean - k.mean * h.mean‖ ≤ C * |s-t|^3 * B := by
  obtain ⟨D,hD,hc⟩ := c.contact ht
  have hr := measureReal_nonneg (μ:=cell) (s:=univ)
  refine ⟨cell.real univ * 2 * A * D,by positivity,?_⟩
  intro s hs H B hH k hB
  exact (h.contact_bounded k hB (by positivity) (hc s hs hF hH)).trans_eq (by ring)

#print axioms WeakDensity.contact_bounded
#print axioms GraphLaw.weak_bounded
end ADM.Slice
