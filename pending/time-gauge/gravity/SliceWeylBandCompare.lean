import SliceWeylBandMatrix

/-! # Reference energy spoils exact separated commutation on a neutral domain. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Recoil
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm lineFreq)
open Scalar (omega sincTime)
open Smear (Profile)
open Slot
open Fock (Mode)
open scoped InnerProduct Real
variable {δ ε t r x y : ℝ} {p : Profile δ} {q : Profile ε} {k : Momentum}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open Fock (PCore port payloadGround pricedFlow priced_ground priced_core priced_law
  encodeCore imageCore)
set_option synthInstance.maxSize 4500
set_option synthInstance.maxHeartbeats 370000

theorem benchmark (p : Profile δ) (q : Profile ε)
    (h : δ + ε + |t| / 2 < |Real.sin (x/2)|) :
    Commute (actual p 0 x) (encodeCore.conj (detector q t 0)) := by
  have he : moving p 0 x = detector p 0 x := by
    apply LinearMap.ext
    intro a
    rw [moving_apply,neg_zero,step_zero,step_zero]
  rw [actual,he]
  have hf := free_commute p q (r:=0) (t:=t) (x:=x) (y:=0) (by simpa only [sub_zero] using h)
  refine LinearMap.ext fun v => ?_
  obtain ⟨a,rfl⟩ := encodeCore.surjective v
  simp only [Module.End.mul_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  exact congrArg encodeCore (DFunLike.congr_fun hf.eq a)

theorem noncommute (p : Profile δ) (q : Profile ε)
    (ht : (commutator p q x y t).im ≠ 0) :
    ¬Commute (actual p 0 x) (actual q t y) := by
  intro h
  apply ht
  have he := DFunLike.congr_fun h.eq (encodeCore payloadGround)
  simp only [Module.End.mul_apply] at he
  rw [commutator,he,sub_self,Submodule.coe_zero,inner_zero_right,Complex.zero_im]

theorem response (p : Profile δ) (q : Profile ε) (hx : δ + ε < |Real.sin (x/2)|)
    (h0 : height < initial (p.combine q) x) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, δ + ε + |t| / 2 < |Real.sin (x/2)| ∧
      Commute (actual p 0 x) (encodeCore.conj (detector q t 0)) ∧
      2 * gain (p.combine q) * height < (commutator p q x 0 t).im / t ∧
      ¬Commute (actual p 0 x) (actual q t 0) := by
  have hh : ∀ᶠ t : ℝ in 𝓝 0, δ + ε + |t|/2 < |Real.sin (x/2)| := by
    exact (show ContinuousAt (fun t : ℝ => δ + ε + |t|/2) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hx))
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,exterior_response _ hx h0] with t ht hr
  have hm := mul_pos zero_lt_two (gain_pos (p.combine q))
  have hj := mul_lt_mul_of_pos_left hr hm
  rw [← mul_div_assoc,← show (commutator p q x 0 t).im =
      2 * gain (p.combine q) * costPulse (p.combine q) x t by rw [commutator_eq,sub_zero]] at hj
  refine ⟨ht,benchmark p q ht,hj,noncommute p q ?_⟩
  intro he
  rw [he,zero_div] at hj
  exact (mul_pos hm height_pos).not_gt hj
#print axioms benchmark
#print axioms noncommute
#print axioms response

end Tidal.Recoil

end ADM.Slice
