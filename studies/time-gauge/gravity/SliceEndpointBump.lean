import SliceEndpointBand

/-! # Root growth localized to an arbitrarily small cap of the label space -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
variable {Ω : Type} [TopologicalSpace Ω] (p : Band Ω)


def Band.bump (x ρ : ℝ) : C(Ω,ℝ) :=
  ⟨fun ξ => min 1 (max 0 (x*p.a ξ - ρ)),by fun_prop⟩

def Band.mass (x ρ : ℝ) : C(Ω,ℝ) :=
  ⟨fun ξ => p.r ξ * halfSq (p.a ξ) (p.b ξ) * p.bump x ρ ξ,
    by unfold halfSq; fun_prop⟩

theorem Band.mass_nn (x ρ : ℝ) (ξ : Ω) : 0 ≤ p.mass x ρ ξ :=
  mul_nonneg (mul_nonneg (p.pos ξ).le (sq_nonneg _))
    (le_min zero_le_one (le_max_left _ _))

theorem Band.mass_pos {ξ : Ω} {x ρ : ℝ} (hx : ρ < x*p.a ξ) : 0 < p.mass x ρ ξ :=
  mul_pos (mul_pos (p.pos ξ)
    (sq_pos_of_pos (half_pos (sub_pos.mpr (p.gap ξ)))))
    (lt_min one_pos ((sub_pos.mpr hx).trans_le (le_max_right _ _)))

theorem Band.cap (hp : p.Positive) {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 ≤ ρ)
    (n : ℕ) (ξ : Ω) : ρ^n * p.mass x ρ ξ ≤ x^n * p.G n ξ := by
  have hr := (p.pos ξ).le
  have hg := g_nonneg (hp ξ).le (p.gap ξ).le n
  change ρ^n * (p.r ξ * halfSq (p.a ξ) (p.b ξ) * p.bump x ρ ξ) ≤
    x^n * (p.r ξ * g (p.a ξ) (p.b ξ) n)
  by_cases he : ρ ≤ x * p.a ξ
  · have hm : p.bump x ρ ξ ≤ 1 := min_le_left _ _
    calc
      _ ≤ (x*p.a ξ)^n * (p.r ξ * halfSq (p.a ξ) (p.b ξ) * 1) :=
        mul_le_mul (pow_le_pow_left₀ hρ he n)
          (mul_le_mul_of_nonneg_left hm (mul_nonneg hr (sq_nonneg _)))
          (p.mass_nn x ρ ξ) (pow_nonneg (hρ.trans he) _)
      _ = x^n * (p.r ξ * (halfSq (p.a ξ) (p.b ξ) * (p.a ξ)^n)) := by ring
      _ ≤ _ := by gcongr; exact g_lower (hp ξ).le (p.gap ξ).le n
  · have hb : p.bump x ρ ξ = 0 := by
      simp [Band.bump,max_eq_left (sub_nonpos.mpr (le_of_not_ge he))]
    rw [hb,mul_zero,mul_zero]
    exact mul_nonneg (pow_nonneg hx _) (mul_nonneg hr hg)
#print axioms Band.mass_nn
#print axioms Band.mass_pos
#print axioms Band.cap

end Endpoint

end ADM.Slice
