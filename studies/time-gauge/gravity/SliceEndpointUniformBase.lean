import SliceEndpointBand
import SliceEndpointSeries

/-! # Continuous endpoint rows and a compact sup-norm summation criterion -/
noncomputable section
namespace ADM.Slice.Endpoint
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Band
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] (p : Band Ω)

omit [CompactSpace Ω] in
def root (t : ℝ) : C(Ω,ℝ) :=
  ⟨fun ξ => p.r ξ * Real.sqrt (q (p.a ξ) (p.b ξ) t), by unfold q; fun_prop⟩

/-- Positivity of the discriminant holds locally and uniformly, without
a sign condition on either endpoint. -/
theorem positive_near :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ ξ : Ω, 0 < q (p.a ξ) (p.b ξ) t := by
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), ∀ ξ ∈ (univ : Set Ω), 0 < q (p.a ξ) (p.b ξ) t := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro ξ _
    have hc : Continuous (fun z : ℝ × Ω => q (p.a z.2) (p.b z.2) z.1) := by
      unfold q
      fun_prop
    exact (hc.continuousAt (x:=(0,ξ))).eventually (lt_mem_nhds (by simp [q]))
  exact hs.mono fun _ h ξ => h ξ (mem_univ _)

theorem row_exists :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ X Y Z : C(Ω,ℝ), p.Rows t X Y Z := by
  filter_upwards [p.positive_near] with t ht
  have hq : Continuous (fun ξ => q (p.a ξ) (p.b ξ) t) := by unfold q; fun_prop
  have hh : Continuous (fun ξ => halfSq (p.a ξ) (p.b ξ)) := by unfold halfSq; fun_prop
  refine ⟨p.root t,⟨_,p.r.continuous.mul
    (hh.div (hq.sqrt.pow 3) (fun ξ => pow_ne_zero _ (Real.sqrt_pos.mpr (ht ξ)).ne'))⟩,
    ⟨_,(p.r.continuous.pow 2).mul (hh.div hq (fun ξ => (ht ξ).ne'))⟩,
    fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private theorem dominated {F : ℕ → C(Ω,ℝ)} {A : ℕ → ℝ} {R t : ℝ} {X : C(Ω,ℝ)}
    (hs : Summable (fun n => A n * t^n)) (hr : 0 ≤ R)
    (hb : ∀ n ξ, |F n ξ| ≤ R * |A n|)
    (he : ∀ ξ, HasSum (fun n => F n ξ * t^n) (X ξ)) :
    HasSum (fun n => t^n • F n) X := by
  have hu : Summable (fun n => t^n • F n) := by
    apply Summable.of_norm_bounded (hs.norm.mul_left R)
    intro n
    apply (ContinuousMap.norm_le _ (mul_nonneg hr (norm_nonneg _))).mpr
    intro ξ
    rw [ContinuousMap.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,
      abs_mul,← mul_assoc,mul_comm |t^n|]
    exact mul_le_mul_of_nonneg_right (hb n ξ) (abs_nonneg _)
  have hv : (∑' n, t^n • F n) = X := by
    ext ξ
    have h := (ContinuousMap.evalCLM ℝ ξ).hasSum hu.hasSum
    apply HasSum.unique h
    simpa only [ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,smul_eq_mul,
      mul_comm] using he ξ
  rw [← hv]
  exact hu.hasSum

/-- The envelope multiplies each coefficient by a fixed coordinate weight. -/
theorem weighted_sum {F : ℕ → C(Ω,ℝ)} {A : ℕ → ℝ} {t : ℝ} {X R : C(Ω,ℝ)}
    {B : Ω → ℕ → ℝ} {V : Ω → ℝ} (hs : Summable (fun n => A n * t^n))
    (hb : ∀ ξ n, |B ξ n| ≤ |A n|)
    (he : ∀ ξ, HasSum (fun n => B ξ n * t^n) (V ξ))
    (hf : ∀ n ξ, F n ξ = R ξ * B ξ n) (hx : ∀ ξ, X ξ = R ξ * V ξ) :
    HasSum (fun n => t^n • F n) X := by
  apply dominated hs (norm_nonneg R)
  · intro n ξ
    rw [hf,abs_mul]
    exact mul_le_mul (R.norm_coe_le_norm ξ) (hb ξ n) (abs_nonneg _) (norm_nonneg _)
  · intro ξ
    simp only [hf,hx,mul_assoc]
    exact (he ξ).mul_left _

#print axioms row_exists
#print axioms weighted_sum
end Band
end ADM.Slice.Endpoint
