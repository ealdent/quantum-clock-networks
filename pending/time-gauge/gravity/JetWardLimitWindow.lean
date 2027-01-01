import JetWardLimitHD

/-! # Smooth cutoffs for separating any finite list of test profiles -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Ordered
open TorusSpace Filter
open scoped ContDiff Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1350000

/-- b need not be a projection. The only important values are zero and one. -/
def shrink (k : ℕ) (b : R) : R :=
  ⟨fun x => Real.smoothTransition (4*eval x b - k),
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (smooth b)).sub contDiff_const),
    fun i x => congrArg (fun y => Real.smoothTransition (4*y-k)) (periodic b i x)⟩

theorem shrink_eval (k : ℕ) (b : R) (x : Point) :
    eval x (shrink k b) = Real.smoothTransition (4*eval x b - k) := rfl

theorem shrink_fix {b f : R} (hb : b*f = f) {k : ℕ} (hk : k ≤ 3) :
    shrink k b * f = f := by
  apply eval_ext
  intro x
  rw [map_mul,shrink_eval]
  by_cases he : eval x f = 0
  · rw [he,mul_zero]
  have h : eval x b = 1 := by
    apply mul_right_cancel₀ he
    rw [← map_mul,hb,one_mul]
  rw [h,Real.smoothTransition.one_of_one_le (by
    have : (k:ℝ) ≤ 3 := by exact_mod_cast hk
    linarith),one_mul]

theorem shrink_zero {b f : R} (hb : b*f = 0) (k : ℕ) :
    shrink k b * f = 0 := by
  apply eval_ext
  intro x
  rw [map_mul,shrink_eval,map_zero]
  by_cases he : eval x f = 0
  · rw [he,mul_zero]
  have h : eval x b = 0 := by
    have ht := congrArg (eval x) hb
    rw [map_mul,map_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_right he
  rw [h,Real.smoothTransition.zero_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) k]),
    zero_mul]

theorem shrink_next (k : ℕ) (b : R) : shrink k b * shrink (k+1) b = shrink (k+1) b := by
  apply eval_ext
  intro x
  rw [map_mul,shrink_eval,shrink_eval]
  by_cases he : 1 ≤ 4*eval x b - (k:ℝ)
  · rw [Real.smoothTransition.one_of_one_le he,one_mul]
  · rw [Real.smoothTransition.zero_of_nonpos
      (show 4*eval x b - ((k+1:ℕ):ℝ) ≤ 0 by push_cast; linarith),mul_zero]

def Near (u : R) (r : ℝ) (f : R) := ∀ x, eval x f ≠ 0 → |eval x u| ≤ r
def Far (u : R) (r : ℝ) (f : R) := ∀ x, eval x f ≠ 0 → r ≤ |eval x u|

variable {u f : R} {r t : ℝ}

theorem Near.mono (hn : Near u r f) (h : r ≤ t) : Near u t f :=
  fun x hx => (hn x hx).trans h

theorem Far.mono (hn : Far u t f) (h : r ≤ t) : Far u r f :=
  fun x hx => h.trans (hn x hx)

theorem Near.mul (hn : Near u r f) (a : R) : Near u r (f*a) :=
  fun x hx => hn x (left_ne_zero_of_mul (by rwa [← map_mul] : eval x f * eval x a ≠ 0))

theorem Far.mul (hn : Far u r f) (a : R) : Far u r (f*a) :=
  fun x hx => hn x (left_ne_zero_of_mul (by rwa [← map_mul] : eval x f * eval x a ≠ 0))

def gate (u : R) (r t : ℝ) : R :=
  ⟨fun x => Real.smoothTransition ((t^2-(eval x u)^2) / (t^2-r^2)),
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((smooth u).pow 2)).div_const (t^2-r^2)),
    fun i x => congrArg (fun y => Real.smoothTransition ((t^2-y^2)/(t^2-r^2))) (periodic u i x)⟩

theorem gate_eval (u : R) (r t : ℝ) (x : Point) :
    eval x (gate u r t) = Real.smoothTransition ((t^2 - (eval x u)^2) / (t^2-r^2)) := rfl

theorem gate_in (hr : 0 ≤ r) (h : r < t) {x : Point} (hx : |eval x u| ≤ r) :
    eval x (gate u r t) = 1 := by
  rw [gate_eval]
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by nlinarith : 0 < t^2-r^2)]
  nlinarith [sq_abs (eval x u),abs_nonneg (eval x u)]

theorem gate_out (hr : 0 ≤ r) (h : r < t) {x : Point} (hx : t ≤ |eval x u|) :
    eval x (gate u r t) = 0 := by
  rw [gate_eval]
  apply Real.smoothTransition.zero_of_nonpos
  rw [div_le_iff₀ (by nlinarith : 0 < t^2-r^2)]
  nlinarith [sq_abs (eval x u)]

theorem gate_near (hr : 0 ≤ r) (h : r < t) (u f : R) : Near u t (gate u r t * f) := by
  intro x hx
  by_contra! he
  rw [map_mul,gate_out hr h he.le,zero_mul] at hx
  exact hx rfl

theorem gate_far (hr : 0 ≤ r) (h : r < t) (u f : R) : Far u r (f - gate u r t * f) := by
  intro x hx
  by_contra! he
  rw [map_sub,map_mul,gate_in hr h he.le,one_mul,sub_self] at hx
  exact hx rfl

theorem Near.fixed (hn : Near u r f) (hr : 0 ≤ r) (h : r < t) :
    gate u r t * f = f := by
  apply eval_ext
  intro x
  rw [map_mul]
  by_cases hx : eval x f = 0
  · rw [hx,mul_zero]
  rw [gate_in hr h (hn x hx),one_mul]

theorem Far.zero (hn : Far u t f) (hr : 0 ≤ r) (h : r < t) :
    gate u r t * f = 0 := by
  apply eval_ext
  intro x
  rw [map_mul,map_zero]
  by_cases hx : eval x f = 0
  · rw [hx,mul_zero]
  rw [gate_out hr h (hn x hx),zero_mul]

#print axioms shrink_next
#print axioms gate_far
end ADM.Quantum.JetWard.Regulated.Ordered
