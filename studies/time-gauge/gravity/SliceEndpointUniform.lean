import SliceEndpointUniformBase

/-! # Simultaneous norm-convergent expansions for compact positive bands -/
noncomputable section
namespace ADM.Slice.Endpoint
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Band
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] (p : Band Ω)

/-- A common interval obtained by dominating all coefficients by the
single positive pair (2U,U).  Neither endpoint is required to attain U. -/
theorem uniform_at (hp : p.Positive) {U : ℝ} (hu : 0 < U) (hb : ∀ ξ, p.a ξ ≤ U)
    {t : ℝ} (ht : |t| * (2*U) < 1) (X Y Z : C(Ω,ℝ)) (h : p.Rows t X Y Z) :
    HasSum (fun n => t^n • p.D n) X ∧
    HasSum (fun n => t^n • p.G n) Y ∧
    HasSum (fun n => t^n • p.W n) Z := by
  have hv : U < 2*U := by linarith
  have h₁ (ξ) : p.a ξ ≤ 2*U := (hb ξ).trans hv.le
  have h₂ (ξ) : p.b ξ ≤ U := (p.gap ξ).le.trans (hb ξ)
  have h₃ (ξ) : p.a ξ - p.b ξ ≤ 2*U - U := by linarith only [hp ξ,hb ξ]
  have h₄ (ξ) : |t| * p.a ξ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h₁ ξ) (abs_nonneg _)) ht
  have hg (ξ n) : g (p.a ξ) (p.b ξ) n ≤ g (2*U) U n :=
    g_mono (hp ξ).le (p.gap ξ).le (h₁ ξ) (h₂ ξ) (h₃ ξ) n
  have hs := (g_sum hu hv ht).summable
  refine ⟨weighted_sum (R:=p.r) (d_sum hu hv ht).summable ?_
      (fun ξ => d_sum (hp ξ) (p.gap ξ) (h₄ ξ)) (fun _ _ => rfl) h.1,
    weighted_sum (R:=p.r) hs ?_
      (fun ξ => g_sum (hp ξ) (p.gap ξ) (h₄ ξ)) (fun _ _ => rfl) h.2.1,
    weighted_sum (R:=p.r^2) hs ?_
      (fun ξ => w_sum (hp ξ) (p.gap ξ) (h₄ ξ)) (fun _ _ => rfl) h.2.2⟩
  · exact fun ξ n => d_abs_le (hp ξ).le (p.gap ξ).le (h₁ ξ) (h₂ ξ) (h₃ ξ) n
  · intro ξ n
    rw [abs_of_nonneg (g_nonneg (hp ξ).le (p.gap ξ).le n)]
    exact (hg ξ n).trans (le_abs_self _)
  · intro ξ n
    rw [abs_of_nonneg (w_nonneg (hp ξ).le (p.gap ξ).le n)]
    exact ((w_le_g (hp ξ).le (p.gap ξ).le n).trans (hg ξ n)).trans (le_abs_self _)

theorem uniform (hp : p.Positive) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ X Y Z : C(Ω,ℝ), p.Rows t X Y Z →
    HasSum (fun n => t^n • p.D n) X ∧ HasSum (fun n => t^n • p.G n) Y ∧
    HasSum (fun n => t^n • p.W n) Z := by
  let U := ‖p.a‖ + 1
  have hu : 0 < U := by unfold U; positivity
  have hb (ξ : Ω) : p.a ξ ≤ U := (p.a.apply_le_norm ξ).trans (by unfold U; linarith)
  have hc : ContinuousAt (fun t : ℝ => |t| * (2*U)) 0 := by fun_prop
  exact (hc.eventually (gt_mem_nhds (by simp : |(0:ℝ)| * (2*U) < 1))).mono
    fun _ ht => p.uniform_at hp hu hb ht

theorem rowD (hp : p.Positive) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ X : C(Ω,ℝ),
    (∀ ξ, X ξ = p.r ξ * Real.sqrt (q (p.a ξ) (p.b ξ) t)) →
      HasSum (fun n => t^n • p.D n) X := by
  filter_upwards [p.row_exists,p.uniform hp] with t hs hu
  obtain ⟨_,Y,Z,_,hYZ⟩ := hs
  exact fun X hX => (hu X Y Z ⟨hX,hYZ⟩).1

theorem root_sum (hp : p.Positive) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasSum (fun n => t^n • p.D n) (p.root t) :=
  (p.rowD hp).mono fun _ h => h _ (fun _ => rfl)

#print axioms uniform_at
#print axioms uniform
#print axioms rowD
#print axioms root_sum
end Band
end ADM.Slice.Endpoint
