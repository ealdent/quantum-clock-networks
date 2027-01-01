import GroundCubicGap

/-! # Ground-state cubic coefficient in the actual lifted series

Only two successive pure relative grades and the unit-lapse error through
grade three are required. The conclusion is an equality of the original
polynomial waves at the ground specialization. -/
noncomputable section
namespace ADM.Quantum.Response.Order.Family
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000
variable {B : Theory}

private theorem sum_residual (T : End) (x y z a b : E) :
    T x - a - b = (T (x-y)-a) + (T (y-z)-b) + T z := by
  rw [map_sub T x y,map_sub T y z]
  abel

private theorem sum_cancellation (T : End) (x y z a : E) :
    T (x+y) = (T x-a) + (a-z) + (T y+z) := by
  rw [map_add T]
  abel

private theorem ground_inj_three {x : E} (h : Block (ground B) 3 x)
    (t : Small (ground B) 4 (U[B] x)) : x 0 = 0 := by
  apply (ground_null_iff B x).mp
  apply Block.injective h (by norm_num)
  rw [show (3:ℤ) + 1 = 4 by norm_num]
  exact t

private theorem finish_correction {x y z : Wave} (h : x - y + z = 0) : y-x=z := by
  calc
    _ = y-x+(x-y+z) := by rw [h,add_zero]
    _ = _ := by abel

/-- The first cubic correction is fixed even by a finite jet of the solution. -/
theorem ground_cubic_of_error {p q : E}
    (h₂ : Block (ground B) 2 (constantWave seed - p))
    (h₃ : Block (ground B) 3 (p-q))
    (r : Small (ground B) 4 (U[B] q)) :
    q 0 - p 0 = cubicCoeff B • cubicWave := by
  obtain ⟨u,hu,eu⟩ := h₂.descend
  obtain ⟨v,hv,ev⟩ := h₃.descend
  have e₃ := ev.weaken (by norm_num : (4:ℤ) ≤ 3+2)
  have e : Small (ground B) 4 (U[B] (constantWave seed) - u - v) := by
    exact Eq.mpr (congrArg (Small (ground B) 4)
      (sum_residual U[B] (constantWave seed) p q u v)) ((eu.add e₃).add r)
  have c : Small (ground B) 4 (v - ((B.b:ℂ)/6) • constantWave cubicWave) := by
    exact .discard ((ground_null_iff B _).mpr (sub_eq_zero.mpr (grade_three_source hu hv e)))
  have t : Small (ground B) 4 (U[B] ((p-q) + cubicCoeff B • constantWave cubicWave)) := by
    exact Eq.mpr (congrArg (Small (ground B) 4)
      (sum_cancellation U[B] (p-q) (cubicCoeff B • constantWave cubicWave)
        (((B.b:ℂ)/6) • constantWave cubicWave) v)) ((e₃.add c).add (cubic_inverse B))
  have b : Block (ground B) 3 ((p-q) + cubicCoeff B • constantWave cubicWave) :=
    h₃.add ((cubic_pure B).block.scale (cubicCoeff B))
  have z := ground_inj_three (x := (p-q) + cubicCoeff B • constantWave cubicWave) b t
  exact finish_correction z

theorem Series.ground_cubic {f : ℕ → E} (s : Series (ground B) (constantWave seed) f) :
    f 2 0 - f 1 0 = cubicCoeff B • atom (metric.v * scalar^3) := by
  have e := (s.step 0).toBlock
  rw [s.origin] at e
  exact ground_cubic_of_error e (s.step 1).toBlock ((s.solves 2).error 1)

/-- Before choosing the Gaussian amplitude the identity holds at every real scale. -/
theorem cubic_fixed (z : Q) (a : ℝ) (h : R) :
    cubicWave.val (Retarded.fixed z (a • (nu z * h))) =
      (a:ℂ)^3 * (avg (nu z * h^3):ℂ) := by
  have e : (g z).v * (nu z * h)^3 = nu z * h^3 := by
    calc
      _ = ((g z).v * nu z^2) * (nu z * h^3) := by ring
      _ = _ := by rw [nu_sq,(g z).volume,one_mul]
  rw [cubic_at]
  change (avg ((g z).v * (a • (nu z * h))^3):ℂ) = _
  rw [smul_pow,mul_smul_comm,e,map_smul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]

def cubicFactor (B : Theory) : ℂ :=
  cubicCoeff B * (HalfFock.Oscillator.amp B.m : ℂ)^3

theorem cubicFactor_ne (B : Theory) (hm : 0 < B.m) (hb : B.b ≠ 0) :
    cubicFactor B ≠ 0 := by
  have a : 0 < HalfFock.Oscillator.amp B.m :=
    Real.sqrt_pos.mpr (HalfFock.Oscillator.floor_pos hm)
  exact mul_ne_zero (cubicCoeff_ne B hb) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr a.ne'))

theorem Lifted.low_cubic_at (P : Lifted B) (z : Q) :
    P.low 2 z - P.low 1 z = cubicCoeff B * cubicWave.val z := by
  change (P.f 2 0 - P.f 1 0).val z = _
  rw [P.base.ground_cubic,w_smul]
  rfl

theorem Lifted.low_cubic (P : Lifted B) (z : Q) (h : R) :
    P.low 2 (Retarded.fixed z (HalfFock.Oscillator.amp B.m • (nu z*h))) -
    P.low 1 (Retarded.fixed z (HalfFock.Oscillator.amp B.m • (nu z*h))) =
      cubicFactor B * (avg (nu z * h^3):ℂ) := by
  rw [P.low_cubic_at,cubic_fixed,cubicFactor,mul_assoc]

/-- The constant half-density test detects the correction over every metric. -/
theorem Lifted.low_cubic_ne (P : Lifted B) (z : Q) (hm : 0 < B.m) (hb : B.b ≠ 0) :
    P.low 2 (Retarded.fixed z (HalfFock.Oscillator.amp B.m • nu z)) ≠
      P.low 1 (Retarded.fixed z (HalfFock.Oscillator.amp B.m • nu z)) := by
  have e := P.low_cubic z 1
  simp only [one_pow,mul_one] at e
  apply sub_ne_zero.mp
  rw [e]
  exact mul_ne_zero (cubicFactor_ne B hm hb)
    (Complex.ofReal_ne_zero.mpr (avg_pos (nu z) (Half.factor_pos z)).ne')

#print axioms Lifted.low_cubic_ne
#print axioms ground_cubic_of_error
#print axioms Series.ground_cubic
#print axioms cubic_fixed
#print axioms cubicFactor_ne
#print axioms Lifted.low_cubic_at
#print axioms Lifted.low_cubic

end ADM.Quantum.Response.Order.Family
