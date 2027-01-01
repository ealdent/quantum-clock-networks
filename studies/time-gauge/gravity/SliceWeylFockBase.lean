import SliceWeylScalar
import SliceWaveSharpEnergy

/-! # Two-polarization free fields on a common finite-particle domain -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

abbrev Mode := Momentum × Fin 2
abbrev H := Particles.H
abbrev D := Particles.D
abbrev Op := Particles.Op
abbrev Occ := Particles.Occ
abbrev j := Particles.j
abbrev vacuum := Particles.vacuum

/-- Enumeration only. Neither energy nor momentum is read from the encoded index. -/
opaque code : Mode ≃ Momentum := by
  letI : Encodable Mode := Encodable.ofCountable Mode
  letI : Encodable Momentum := Encodable.ofCountable Momentum
  letI : Denumerable Mode := Denumerable.ofEncodableOfInfinite Mode
  letI : Denumerable Momentum := Denumerable.ofEncodableOfInfinite Momentum
  exact (Denumerable.eqv Mode).trans (Denumerable.eqv Momentum).symm

def reindex (a : Mode → ℂ) (k : Momentum) : ℂ := a (code.symm k)

variable {a b : Mode → ℂ}

theorem reindex_sum (ha : Summable (fun k => ‖a k‖^2)) :
    Summable (fun k => ‖reindex a k‖^2) := by
  simpa only [Function.comp_def,reindex] using code.symm.summable_iff.mpr ha

def field (a : Mode → ℂ) (ha : Summable (fun k => ‖a k‖^2)) : Op :=
  Particles.field (reindex a) (reindex_sum ha)

theorem dense : DenseRange j := Particles.dense

theorem vacuum_norm : ‖j vacuum‖ = 1 := Particles.vacuum_norm

theorem field_sym (ha : Summable (fun k => ‖a k‖^2)) (x y : D) :
    ⟪j (field a ha x),j y⟫_ℂ = ⟪j x,j (field a ha y)⟫_ℂ :=
  Particles.field_sym (reindex_sum ha) x y

theorem vac_sq (a : Mode → ℂ) (ha : Summable (fun k => ‖a k‖^2)) :
    ‖j (field a ha vacuum)‖^2 = ∑' k, ‖a k‖^2 :=
  (Particles.vac_sq _ (reindex_sum ha)).trans (code.symm.tsum_eq fun k => ‖a k‖^2)

theorem field_norm {N : ℕ} {x : D} (ha : Summable (fun k => ‖a k‖^2))
    (hx : Particles.Below N (j x)) :
    ‖j (field a ha x)‖^2 ≤ (∑' k, ‖a k‖^2) * Particles.toll N x := by
  rw [← code.symm.tsum_eq (fun k => ‖a k‖^2)]
  exact Particles.field_norm (reindex_sum ha) hx

theorem field_comm (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2))
    {d : ℂ} (hd : HasSum (fun k => conj (a k) * b k - conj (b k) * a k) d) :
    field a ha * field b hb - field b hb * field a ha = d • (1:Op) :=
  Particles.field_comm (reindex_sum ha) (reindex_sum hb) (code.symm.hasSum_iff.mpr hd)

theorem overlap_sum (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2)) :
    Summable fun k => conj (a k) * b k := by
  apply Summable.of_norm_bounded (ha.add hb)
  intro k
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖a k‖-‖b k‖),sq_nonneg ‖a k‖,sq_nonneg ‖b k‖]

theorem skew_sum (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2)) :
    HasSum (fun k => conj (a k) * b k - conj (b k) * a k)
      ((∑' k, conj (a k) * b k) - conj (∑' k, conj (a k) * b k)) := by
  have hs := (overlap_sum ha hb).hasSum
  refine (hs.sub hs.star).congr_fun fun k => ?_
  simp [mul_comm]

theorem commute_iff (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2)) :
    Commute (field a ha) (field b hb) ↔
      HasSum (fun k => conj (a k) * b k - conj (b k) * a k) 0 := by
  constructor
  · intro hc
    have hs := skew_sum ha hb
    have he := field_comm ha hb hs
    rw [hc.eq,sub_self] at he
    have hz := congrArg (fun T : Op => ‖j (T vacuum)‖) he
    simp only [LinearMap.zero_apply,map_zero,norm_zero,LinearMap.smul_apply,Module.End.one_apply,
      map_smul,norm_smul,vacuum_norm,mul_one,eq_comm (a:= (0:ℝ)),norm_eq_zero] at hz
    exact hz ▸ hs
  · intro he
    have h := field_comm ha hb he
    rw [zero_smul,sub_eq_zero] at h
    exact h

theorem commute_iff_real (ha : Summable (fun k => ‖a k‖^2))
    (hb : Summable (fun k => ‖b k‖^2)) :
    Commute (field a ha) (field b hb) ↔ (∑' k, conj (a k) * b k).im = 0 := by
  rw [commute_iff ha hb,← Complex.conj_eq_iff_im,eq_comm,← sub_eq_zero]
  exact ⟨fun h => (skew_sum ha hb).unique h,fun h => h ▸ skew_sum ha hb⟩

#print axioms field_comm
#print axioms commute_iff_real
#print axioms vac_sq
#print axioms dense
end ADM.Slice.Tidal.Fock
