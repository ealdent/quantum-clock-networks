import SliceEndpointGeometryWindow

/-! # Characteristic rows as physical normal and raising readings -/
noncomputable section
namespace ADM.Slice.Endpoint
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Cone ContinuousMeter
variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {z : Jet} {l : Cov}

theorem Band.rows_mul {p : Band Ω} {t : ℝ} {A B C : C(Ω,ℝ)}
    (h : p.Rows t A B C) (hq : ∀ ξ, 0 < q (p.a ξ) (p.b ξ) t) : A * B = C := by
  ext ξ
  rw [ContinuousMap.mul_apply,h.1,h.2.1,h.2.2]
  generalize hq' : q (p.a ξ) (p.b ξ) t = Q
  have hp : 0 < Q := hq' ▸ hq ξ
  have he := Real.sq_sqrt hp.le
  have hn := Real.sqrt_pos.mpr hp
  field_simp
  rw [he]
  ring

/-- A and C are the conormal and the inverse spatial reading respectively.
B is the quotient C/A. No regularity for the inverse metric was assumed
independently of the normals. -/
structure GeometricRows (F : Ω → Frame) (z : Jet) (ξ₀ : Ω) (l : Cov) (t : ℝ)
    (A B C : C(Ω,ℝ)) : Prop where
  patch : slant z ((F ξ₀).n z) l t ∈ Multi.common F
  positive : ∀ ξ, 0 < A ξ
  speed : ∀ ξ, A ξ = speedAt (F ξ) z ((F ξ₀).n z) (pull (F ξ₀) z)
    (timeForm (F ξ₀) z) l t
  raised : ∀ ξ, C ξ = l ((F ξ).up (slant z ((F ξ₀).n z) l t) l)
  mul : A * B = C

namespace GeometricRows
variable {ξ₀ : Ω} {t : ℝ} {A B C : C(Ω,ℝ)}
  (h : GeometricRows F z ξ₀ l t A B C)
include h

theorem quotient (ξ : Ω) : B ξ = C ξ / A ξ := by
  rw [← h.mul,ContinuousMap.mul_apply]
  exact (mul_div_cancel_left₀ _ (h.positive ξ).ne').symm

theorem reading (H : SmoothFamily F) :
    A = N F (timeForm (F ξ₀) z - t • l.comp (pull (F ξ₀) z))
      (slant z ((F ξ₀).n z) l t) := by
  ext ξ
  rw [H.N_apply _ h.patch]
  exact h.speed ξ

theorem mixed (hz : z ∈ Multi.common F) (η ξ : Ω) :
    (l.comp (pull (F ξ₀) z)) (fderiv ℝ (F ξ).n (slant z ((F ξ₀).n z) l t)
      (0,l.smulRight ((F η).n (slant z ((F ξ₀).n z) l t)))) = A η * B ξ := by
  have ha := normal_adapted (hz ξ₀) rfl
  rw [Sample.Binary.mixed_normal (h.patch ξ),ContinuousLinearMap.comp_apply,ha.proj_slant]
  let Z := slant z ((F ξ₀).n z) l t
  change l (Sample.Binary.ratio (F ξ) (F η) Z • (F ξ).up Z l) = A η * B ξ
  rw [map_smul,smul_eq_mul,slant_ratio ha (h.patch ξ),h.quotient,h.raised,h.speed,h.speed]
  ring

theorem right (hz : z ∈ Multi.common F) (ξ : Ω) :
    (l.comp (pull (F ξ₀) z)) ((slant z ((F ξ₀).n z) l t).2
      ((F ξ).up (slant z ((F ξ₀).n z) l t) l)) = (A * B) ξ := by
  have ha := normal_adapted (hz ξ₀) rfl
  rw [ContinuousLinearMap.comp_apply,ha.proj_slant,h.mul,h.raised]

end GeometricRows

variable (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)
  (hr : ∀ ξ, 0 < timeForm (F ξ₀) z ((F ξ).n z)) (hl : l ≠ 0)
variable [CompactSpace Ω]

theorem geometry_rows : ∀ᶠ t in 𝓝 (0:ℝ), ∀ A B C : C(Ω,ℝ),
    (geometry H hz ξ₀ hr hl).Rows t A B C → GeometricRows F z ξ₀ l t A B C := by
  filter_upwards [geometry_window H hz ξ₀ hr l,
    (geometry H hz ξ₀ hr hl).positive_near] with t ht hq A B C h
  have he (ξ : Ω) := slant_values (normal_adapted (hz ξ₀) rfl) (hz ξ) (ht.1 ξ)
    (hr ξ) (ht.2 ξ)
  refine ⟨ht.1,?_,?_,?_,Band.rows_mul (p:=geometry H hz ξ₀ hr hl) h hq⟩
  · intro ξ
    rw [h.1]
    exact mul_pos (hr ξ) (Real.sqrt_pos.mpr (hq ξ))
  · intro ξ
    rw [h.1]
    exact (he ξ).1
  · intro ξ
    rw [h.2.2]
    exact (he ξ).2

theorem geometry_exists : ∀ᶠ t in 𝓝 (0:ℝ), ∃ A B C : C(Ω,ℝ),
    (geometry H hz ξ₀ hr hl).Rows t A B C ∧ GeometricRows F z ξ₀ l t A B C := by
  filter_upwards [(geometry H hz ξ₀ hr hl).row_exists,geometry_rows H hz ξ₀ hr hl]
    with t ht he
  obtain ⟨A,B,C,h⟩ := ht
  exact ⟨A,B,C,h,he A B C h⟩

theorem geometry_reading : ∀ᶠ t in 𝓝 (0:ℝ),
    (geometry H hz ξ₀ hr hl).root t =
      N F (timeForm (F ξ₀) z - t • l.comp (pull (F ξ₀) z))
        (slant z ((F ξ₀).n z) l t) := by
  filter_upwards [geometry_exists H hz ξ₀ hr hl] with t ht
  obtain ⟨A,_,_,h,hg⟩ := ht
  exact (ContinuousMap.ext fun ξ => (h.1 ξ).symm).trans (hg.reading H)

#print axioms GeometricRows.mixed
#print axioms geometry_rows
#print axioms geometry_exists
#print axioms geometry_reading
end ADM.Slice.Endpoint
