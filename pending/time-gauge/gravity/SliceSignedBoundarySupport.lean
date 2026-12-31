import SliceSignedBoundarySecant

/-! # Radial saturation places the leading endpoint at one on the whole support -/
noncomputable section
namespace ADM.Slice.Signed.Band
open Filter Set
open Endpoint (Mean q halfSq)
open scoped Topology
set_option maxHeartbeats 1100000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]

variable (p : Band Ω) (m : Mean Ω) (pk : Peak m p.a)

namespace Boundary

private theorem radial_cancel {F X Y A d : ℝ} (hx : 0 < X) (he : F*Y=X)
    (hb : (2*d*Y)^2 ≤ X*A) : 4*d^2*X ≤ F^2*A := by
  apply le_of_mul_le_mul_left _ hx
  calc
    X*(4*d^2*X) = 4*d^2*(F*Y)^2 := by rw [he]; ring
    _ = F^2 * (2*d*Y)^2 := by ring
    _ ≤ F^2 * (X*A) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = X*(F^2*A) := by ring

include pk in
theorem radial_mean (hb : ∀ ξ, 0 < p.b ξ) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {Y Z : C(Ω,ℝ)} (hr : p.Rows t (p.root t) Y Z)
    (he : m.avg (p.root t) * m.avg Y = m.avg Z) :
    4*(1-t)^2*m.avg Z ≤ (m.avg (p.root t))^2 * (1-t*m.avg (1-p.a)) := by
  have hz (ξ : Ω) : 0 < Z ξ := by
    rw [hr.2.2]
    exact mul_pos (sq_pos_of_ne_zero (p.ne ξ))
      (div_pos (sq_pos_of_pos (half_pos (sub_pos.mpr (p.gap ξ))))
        (q_positive (hb ξ) (p.gap ξ) (pk.le ξ) ht ht₁))
  obtain ⟨ξ,hξ⟩ := m.nonempty
  have hp := m.strict (fun η => (hz η).le) hξ (hz ξ)
  have hc := cauchy m (Y:=(2*(1-t)) • Y) (Z:=1-t • (1-p.a)) hz (by
    intro η
    simp only [ContinuousMap.smul_apply,ContinuousMap.one_apply,ContinuousMap.sub_apply,
      smul_eq_mul,hr.2.1,hr.2.2]
    exact radial_point (p.r η) (hb η) (p.gap η) (pk.le η) ht ht₁)
  rw [map_smul,smul_eq_mul,map_sub,m.one,map_smul,smul_eq_mul] at hc
  exact radial_cancel hp he hc

/-- The regular remainder in the secant comparison. -/
def remainder : C(Ω,ℝ) :=
  ⟨fun ξ => 4*(p.r ξ)^2/(1-p.b ξ), (continuous_const.mul (p.r.continuous.pow 2)).div
    (continuous_const.sub p.b.continuous)
    (fun ξ => (sub_pos.mpr ((p.gap ξ).trans_le (pk.le ξ))).ne')⟩

theorem secant_mean (hb : ∀ ξ, 0 < p.b ξ) (hedge : m.avg (p.root 1)=0)
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {Y Z : C(Ω,ℝ)} (hr : p.Rows t (p.root t) Y Z) :
    (m.avg (p.root t))^2 ≤ 4*(1-t)^2*m.avg Z + (1-t)^2*m.avg (remainder p m pk) := by
  have hv : m.avg ((p.root t-p.root 1)^2) ≤
      m.avg ((4*(1-t)^2) • Z + ((1-t)^2) • remainder p m pk) := by
    apply m.mono
    intro ξ
    rw [ContinuousMap.pow_apply,ContinuousMap.sub_apply,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul,hr.2.2]
    exact root_point (p.r ξ) (hb ξ) (p.gap ξ) (pk.le ξ) ht ht₁
  have hh := (mean_sq m (p.root t-p.root 1)).trans hv
  rwa [map_sub,hedge,sub_zero,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh

private theorem loss_bound {c d F X R A t : ℝ} (hd : 0 < d)
    (ha : 0 ≤ A) (ht : 0 ≤ t) (hl : c*d ≤ F^2)
    (h₁ : 4*d^2*X ≤ F^2*(1-t*A))
    (h₂ : F^2 ≤ 4*d^2*X+d^2*R) : c*t*A ≤ d*R := by
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg ht ha),h₁,h₂]

end Boundary

include pk in
theorem endpoint_support (hb : ∀ ξ, 0 < p.b ξ)
    (hedge : m.avg (p.root 1) = 0)
    (hlow : ∃ c > 0, ∀ t : ℝ, 0 < t → t < 1 → c*(1-t) ≤ (m.avg (p.root t))^2)
    (hrad : ∀ t : ℝ, 0 < t → t < 1 → ∃ Y Z, p.Rows t (p.root t) Y Z ∧
      m.avg (p.root t)*m.avg Y = m.avg Z) :
    ∀ ξ ∈ m.support, p.a ξ = 1 := by
  obtain ⟨c,hc,hl⟩ := hlow
  let R := m.avg (Boundary.remainder p m pk)
  let A := m.avg (1-p.a)
  have ha (ξ : Ω) : 0 ≤ (1-p.a) ξ := sub_nonneg.mpr (pk.le ξ)
  have hn : 0 ≤ A := m.pos _ ha
  have hi : c*1*A ≤ (1-1)*R := by
    have hf : Continuous (fun t : ℝ => c*t*A) := by fun_prop
    have hg : Continuous (fun t : ℝ => (1-t)*R) := by fun_prop
    refine le_of_tendsto_of_tendsto (hf.continuousWithinAt (s:=Iio 1) (x:=1))
      (hg.continuousWithinAt (s:=Iio 1) (x:=1)) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 from zero_lt_one)] with t ht
    obtain ⟨Y,Z,hr,he⟩ := hrad t ht.1 ht.2
    exact Boundary.loss_bound (sub_pos.mpr ht.2) hn ht.1.le (hl t ht.1 ht.2)
      (Boundary.radial_mean p m pk hb ht.1 ht.2 hr he)
      (Boundary.secant_mean p m pk hb hedge ht.1 ht.2 hr)
  have hz : A = 0 := le_antisymm (le_of_mul_le_mul_left (by linarith only [hi]) hc) hn
  intro ξ hξ
  have he := m.on_support ha hz hξ
  exact (sub_eq_zero.mp he).symm

#print axioms Boundary.radial_mean
#print axioms Boundary.secant_mean
#print axioms endpoint_support
end ADM.Slice.Signed.Band
