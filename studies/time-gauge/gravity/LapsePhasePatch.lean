import LapsePhaseCut

/-! # A signed contact survives on a single common patch -/
noncomputable section
namespace ADM.LapseShell.Phase
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3400

/-- The window sees a definite sign of the primary lapse and multiplies
the smooth ratio into the other lapse exactly. -/
structure Patch (l m : R) where
  b : R
  i : Fin 3
  e : R
  c : ℝ
  x : Point
  eq : l * b * window (rotor b) i e = m * window (rotor b) i e
  sign : ∀ y, eval y (window (rotor b) i e) ≠ 0 → 0 < c * eval y l
  sees : eval x (window (rotor b) i e) ≠ 0
  varies : b ≠ 1

theorem locate {l m : R} {i : Fin 3} {x : Point} (hv : nonparallel l m i x)
    (hl : eval x l ≠ 0) : Nonempty (Patch l m) := by
  let c := (eval x l)⁻¹
  let b := ratio l m c
  let e := cut l c
  have he : eval x e ≠ 0 := by
    have hr : c * eval x l = 1 := inv_mul_cancel₀ hl
    rw [show e = cut l c by rfl,cut_eval,
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*c*eval x l - 1)]
    exact one_ne_zero
  have eq : l*b*e = m*e := cut_ratio l m c
  have hd := ratio_rate b i hv he eq
  refine ⟨⟨b,i,e,c,x,?_,?_,?_,?_⟩⟩
  · unfold window
    rw [mul_left_comm _ _ e,eq, mul_left_comm m _ e]
  · intro y hy
    rw [window,map_mul] at hy
    exact cut_sign (right_ne_zero_of_mul hy)
  · rw [window,map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero 2 (speed_ne b i x hd)) he
  · intro h
    rw [h,Derivation.map_one_eq_zero,map_zero] at hd
    exact hd rfl

variable {l m : R} (P : Patch l m)

def Patch.w := window (rotor P.b) P.i P.e
def Patch.turn := model P.b

theorem Patch.align (p : R) : m * (P.w * p) = l * (P.w * (P.b * p)) := by
  calc
    _ = m * P.w * p := (mul_assoc _ _ _).symm
    _ = l * P.b * P.w * p := congrArg (· * p) P.eq.symm
    _ = _ := by ring

theorem Patch.sign_at : 0 < P.c * eval P.x l := P.sign _ P.sees

theorem Patch.positive {v : R} (hv : ∀ y, 0 < eval y v) :
    0 < P.c * avg (l * P.w * P.w * v) := by
  rw [← smul_eq_mul,← map_smul]
  refine avg_pos_of_point _ (fun y => ?_) P.x ?_
  · simp only [map_smul,smul_eq_mul,map_mul]
    by_cases h : eval y P.w = 0
    · simp [h]
    have he := P.sign y h
    rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc (P.c * eval y l)]
    exact mul_nonneg (mul_nonneg he.le (mul_self_nonneg _)) (hv y).le
  · simp only [map_smul,smul_eq_mul,map_mul]
    rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc (P.c * eval P.x l)]
    exact mul_pos (mul_pos P.sign_at (mul_self_pos.mpr P.sees)) (hv _)
#print axioms locate
#print axioms Patch.align
#print axioms Patch.sign_at
#print axioms Patch.positive

end ADM.LapseShell.Phase
