import WeightEigen
import WeightTrace
import WeightProjectionBase

/-! # A single normal kills every nonzero dilation weight

This implication uses positivity only on algebraic squares. Neither
spatial symmetry nor a measure on the configuration space is needed. -/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ OrderTest
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

variable {G : L → Prop} {u : Interaction} {Λ : ℝ} {c : ℂ}
  {ℓ : ↥(domain G) →ₗ[ℂ] ℂ}

theorem label_square_val {a : L} (ha : G a) :
    (square (label ha)).val = mult a (atom a) := by
  rw [square,adj_label]
  exact waveMul_atom _ _

theorem insert_times {a : L} (ha : G a) (p : domain G) :
    times (label ha) p = insert ha p := Subtype.ext (waveMul_atom _ _)

theorem SquarePositive.insert_zero (hs : SquarePositive ℓ) {a : L} (ha : G a)
    (he : ℓ (square (label ha)) = 0) (p : domain G) : ℓ (insert ha p) = 0 := by
  have e := hs.radical he p
  rwa [adj_label,insert_times] at e

namespace Solves
variable (h : Solves ℓ u Λ 1 c) (hs : SquarePositive ℓ) (hv : G metric.v)
include h hs hv

theorem volume_null : ℓ (square (label hv)) = 0 := by
  obtain ⟨hp,he⟩ := h.kinetic hs (insert hv (square (label hv)))
  have e : (⟨_,hp⟩ : domain G) = (9/4:ℂ) • square (label hv) := by
    apply Subtype.ext
    change gravK 1 (insert hv _).val = _
    rw [insert_val,Submodule.coe_smul_of_tower,label_square_val,volume_cube]
  rw [e,map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem trace_null (p : domain G) :
    ∃ hp : traceOp p.val ∈ domain G, ℓ ⟨_,hp⟩ = 0 := by
  obtain ⟨hp,_⟩ := h.kinetic hs p
  obtain ⟨hq,hqz⟩ := h.kinetic hs (insert hv p)
  let q : domain G := ⟨_,hq⟩
  let t : domain G := ⟨_,hp⟩
  have e : traceOp p.val = (q - insert hv t).val := rfl
  rw [e]
  refine ⟨(q-insert hv t).property,?_⟩
  change ℓ (q-insert hv t) = 0
  rw [map_difference,hs.insert_zero hv (h.volume_null hs hv),sub_zero]
  exact hqz

theorem active_null {a : L} (ha : G a) (ea : Active a) :
    ℓ (square (label ha)) = 0 := by
  obtain ⟨d,hd,e⟩ := ea
  obtain ⟨hp,he⟩ := h.trace_null hs hv (square (label ha))
  have f : (⟨_,hp⟩ : domain G) = (d:ℂ) • square (label ha) := by
    apply Subtype.ext
    change traceOp (square _).val = _
    rw [Submodule.coe_smul_of_tower,label_square_val,trace_square e]
  rw [f,map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr hd)

theorem active_ideal {a : L} (ha : G a) (ea : Active a) (p : domain G) :
    ℓ (insert ha p) = 0 := hs.insert_zero ha (h.active_null hs hv ha ea) p

#print axioms volume_null
#print axioms trace_null
#print axioms active_null
#print axioms active_ideal
end Solves
end ADM.Quantum.Weight
