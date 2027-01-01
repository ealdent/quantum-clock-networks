import EscapeLimits

/-! # Closure under both spatial derivatives and kinetic contraction -/
noncomputable section
namespace ADM.Quantum.Escape
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

variable {B : Set ℝ} {c : ℝ} (hc : c ∈ B)
include hc

theorem shift (X : Vec R) (a : L) (ha : Allowed B a) :
    Killed (Allowed B) (assignment c) ((tangent X).S a) := by
  have transport {d : ℝ} (e : Eigen a d) : Eigen ((tangent X).S a) d := by
    simpa only [sub_zero] using e.direction (tangent X) 0
      (fun z => by rw [dilation_tangent_bracket,zero_smul])
  cases ha with
  | negative e hd => exact kill_neg B c (transport e) hd
  | level e h => exact kill_level hc (transport e) (h.shift X)
  | shape e h => exact kill_shape hc (transport e) (h.shift X)
  | critical e h => exact kill_top hc (transport e) (h.shift X)

theorem metricShift (N M : R) (a : L) (ha : Allowed B a) :
    Killed (Allowed B) (assignment c) ((deform N M).S a) := by
  have transport {d : ℝ} (e : Eigen a d) : Eigen ((deform N M).S a) (d-1) :=
    e.direction _ 1 (fun z => by rw [dilation_deform_bracket,one_smul])
  cases ha with
  | negative e hd => exact kill_neg B c (transport e) (by linarith)
  | level e _ => exact kill_neg B c (transport e) (by norm_num)
  | shape e _ => exact kill_neg B c (transport e) (by norm_num)
  | critical e h =>
    exact kill_shape hc (by convert transport e using 1; norm_num) (h.deform N M).shape

omit hc in
private theorem view {a : L} (ha : Allowed B a) :
    (∃ d, Eigen a d ∧ (d < 0 ∨ d = 0 ∨ d = 1/2)) ∨ (Eigen a (3/2) ∧ Critical B a) := by
  cases ha with
  | negative e hd => exact .inl ⟨_,e,.inl hd⟩
  | level e _ => exact .inl ⟨_,e,.inr (.inl rfl)⟩
  | shape e _ => exact .inl ⟨_,e,.inr (.inr rfl)⟩
  | critical e h => exact .inr ⟨e,h⟩

private theorem kill_low {a : L} {d : ℝ} (e : Eigen a d) (hd : d < 0 ∨ d = 0 ∨ d = 1/2)
    (h : Quiet B a) : Killed (Allowed B) (assignment c) a := by
  rcases hd with hn | rfl | rfl
  · exact kill_neg B c e hn
  · exact kill_level hc e h
  · exact kill_shape hc e h.shape

theorem contraction (N : R) (a b : L) (ha : Allowed B a) (hb : Allowed B b) :
    Killed (Allowed B) (assignment c) (γ N a b) := by
  rcases view ha with ⟨d,e,hd⟩ | ⟨e,h⟩ <;> rcases view hb with ⟨f,g,hf⟩ | ⟨g,k⟩
  · have le {t : ℝ} (ht : t < 0 ∨ t = 0 ∨ t = 1/2) : t ≤ 1/2 := by
      rcases ht with h | h | h <;> linarith
    exact kill_neg B c (e.contract N g) (by linarith [le hd,le hf])
  · exact kill_low hc (by simpa only [add_sub_cancel_right] using e.contract N g) hd (k.right N a)
  · exact kill_low hc (by simpa only [add_sub_cancel_left] using e.contract N g) hf (h.left N b)
  · exact kill_top hc (by simpa only [add_sub_cancel_right] using e.contract N g) (h.contract k N)

#print axioms shift
#print axioms metricShift
#print axioms contraction
end ADM.Quantum.Escape
