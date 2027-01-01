import SliceSignedTransform

/-! # Realization of continuous determinant rows by signed Hessians -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (p : Plane Ω) (m : Mean Ω)

/-- Continuous witnesses from the C³ calculation. These need not have
the normalized speeds away from the support. -/
theorem Plane.measured_rows (hl : p.Law m) (v w : ℝ × ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ G X Y Z T : C(Ω,ℝ),
    (∀ ξ, X ξ = p.H (t • v) v v ξ) ∧
    (∀ ξ, Y ξ = p.H (t • v) v w ξ) ∧
    (∀ ξ, Z ξ = p.H (t • v) w w ξ) ∧
    (∀ ξ, G ξ = X ξ / p.d (t • v) ξ) ∧
    (∀ ξ, T ξ = (X ξ * Z ξ - (Y ξ)^2)/(p.d (t • v) ξ)^2) ∧
    m.avg (p.d (t • v))*m.avg G = m.avg X ∧
    (m.avg (p.d (t • v)))^2*m.avg T = m.avg X*m.avg Z - (m.avg Y)^2 := by
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • v) by fun_prop).tendsto 0
  filter_upwards [ht.eventually p.second_d, ht.eventually p.second_div,
    ht.eventually p.Q_pos,ht.eventually hl,ht.eventually (p.det_law m hl)]
    with t h h₁ hq h₂ h₃
  let d := p.d (t • v)
  let g (x y : ℝ × ℝ) := -fderiv ℝ (fderiv ℝ p.d) (t • v) x y
  let R (x y : ℝ × ℝ) := d * g x y
  let T := g v v * g w w - (g v w)^2
  have hr (x y : ℝ × ℝ) (ξ : Ω) : R x y ξ = p.H (t • v) x y ξ := by
    change p.d (t • v) ξ * (-fderiv ℝ (fderiv ℝ p.d) (t • v) x y ξ) = _
    rw [mul_neg,h x y ξ,neg_neg]
  have hh (ξ : Ω) : T ξ = (R v v ξ * R w w ξ - (R v w ξ)^2)/(d ξ)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 (p.d_ne _ ξ (hq ξ)))).mpr
    simp only [T,R,ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.pow_apply]
    ring
  exact ⟨g v v,R v v,R v w,R w w,T,hr _ _,hr _ _,hr _ _,
    fun ξ => by rw [hr]; exact h₁ v v ξ,
    hh,h₂ v v _ _ (h₁ v v) (hr v v),
    h₃ v w _ _ _ _ (hr v v) (hr v w) (hr w w) hh⟩
#print axioms Plane.measured_rows

end Signed

end ADM.Slice
