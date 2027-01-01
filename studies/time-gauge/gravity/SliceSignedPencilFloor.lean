import SliceSignedPencilRows
import SliceSignedBoundaryCauchy

/-! # Nondegenerate transverse metric controls the averaged rate -/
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
variable (p : Pencil Ω)

theorem Pencil.transverse (m : Mean Ω) {t : ℝ} (ht : |t| < 1)
    {G X Y Z T : C(Ω,ℝ)} (h : p.Rows t G X Y Z T) :
    m.avg X * m.avg p.trans ≤ m.avg X * m.avg Z - (m.avg Y)^2 := by
  have hh : (m.avg Y)^2 ≤ m.avg X * m.avg (Z-p.trans) := by
    apply Band.cauchy m
    · intro ξ
      rw [h.xx]
      exact div_pos (p.long_pos ξ) (p.rad_pos ht ξ)
    · intro ξ
      rw [h.xx,h.xy,ContinuousMap.sub_apply,h.yy,add_sub_cancel_left]
      apply le_of_eq
      have hp := p.long_pos ξ
      have hq := p.rad_pos ht ξ
      field_simp
  rw [map_sub] at hh
  linarith only [hh]

theorem Pencil.lower_aux {a b X T C D Q t : ℝ} (ht : 0 < t) (h1 : t < 1)
    (ha : a ≤ 1) (hb : 0 < b) (hb₁ : b < 1) (hx : 0 < X)
    (hq : Q = (1-a*t)*(1-b*t)) (he : T*Q = X*C)
    (hd : 0 < D) (hc : C / (1-b) ≤ D) : (1-t)*T ≤ D*X := by
  have he₁ : 1-t ≤ 1-a*t := sub_le_sub_left (mul_le_of_le_one_left ht.le ha) _
  have he₂ : 1-b ≤ 1-b*t := sub_le_sub_left (mul_le_of_le_one_right hb.le h1.le) _
  have hm : (1-t)*(1-b) ≤ Q := hq.symm ▸
    mul_le_mul he₁ he₂ (by linarith) (by linarith)
  have hp : 0 < Q := lt_of_lt_of_le (mul_pos (sub_pos.mpr h1) (sub_pos.mpr hb₁)) hm
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,he]
  calc
    _ ≤ (1-t)*(X*(D*(1-b))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (sub_pos.mpr hb₁)).mp hc) hx.le) (sub_nonneg.mpr h1.le)
    _ = D*X*((1-t)*(1-b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (mul_pos hd hx).le

theorem Pencil.uniform_gain :
    ∃ D : ℝ, 0 < D ∧ ∀ ξ, p.weight ξ / (1-p.band.b ξ) ≤ D := by
  let f : C(Ω,ℝ) := ⟨fun ξ => p.weight ξ / (1-p.band.b ξ),
    p.weight.continuous.div (continuous_const.sub p.band.b.continuous)
    fun ξ => (sub_pos.mpr ((p.band.gap ξ).trans_le (p.cap ξ))).ne'⟩
  refine ⟨‖f‖+1,by positivity,fun ξ => ?_⟩
  change f ξ ≤ _
  exact (le_abs_self _).trans ((f.norm_coe_le_norm ξ).trans (by linarith))

#print axioms Pencil.transverse
#print axioms Pencil.lower_aux
#print axioms Pencil.uniform_gain

end Signed

end ADM.Slice
