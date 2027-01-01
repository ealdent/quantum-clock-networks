import Atomlight
import Truecounts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/- **Which parts of a state of light act as an outside force?** An unchanging state of light is a mixture of histories in which the hands of the waves are sharp. A mixture can be divided in many ways, so why this one? Here is the reason. Put an atom with two levels beside the light. Under an outside force the atom always has a state of its own. If the light does this to the atom, up to a small error and at one single time, then the hand of the wave that drives the atom is nearly sharp (`only_waves`, `own_state`). The reverse holds as well, for ever and for every start of the atom (`waves_do`, `once_always`, `sharp_own`). A state of light that never changes does not do this (`still_light_entangles`). And two divisions into such parts have the same chances for the positions of the waves (`one_division`, `two_divisions`). -/
namespace Onlywaves

section partA
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap

section abstract_
variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- **Two solutions of one law are the same.** If a path `y` starts where the law starts, and obeys the equation of the law, it is what the law does. -/
theorem path {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {H : ℝ → V →L[ℂ] V} (hU : Evolves U₀ U H) {y : ℝ → V} {x : V} (start : y 0 = x) (moves : ∀ t, HasDerivAt y (-Complex.I • (U₀ t).symm (H t (U₀ t (y t)))) t) (t : ℝ) : U t x = U₀ t (y t) := by
  have key : ∀ z, ⟪U t z, U₀ t (y t)⟫_ℂ = ⟪z, x⟫_ℂ := fun z => by
    set F : ℝ → ℂ := fun t => ⟪(U₀ t).symm (U t z), y t⟫_ℂ with hF
    have d : ∀ s, HasDerivAt F 0 s := fun s => by
      refine ((hU.moves z s).inner ℂ (moves s)).congr_deriv ?_
      have sym : ⟪H s (U s z), U₀ s (y s)⟫_ℂ = ⟪U s z, H s (U₀ s (y s))⟫_ℂ := by
        nth_rw 1 [← hU.sym s]
        rw [adjoint_inner_left]
      have e1 : ⟪(U₀ s).symm (U s z), (U₀ s).symm (H s (U₀ s (y s)))⟫_ℂ = ⟪U s z, H s (U₀ s (y s))⟫_ℂ := LinearIsometryEquiv.inner_map_map _ _ _
      have e2 : ⟪(U₀ s).symm (H s (U s z)), y s⟫_ℂ = ⟪H s (U s z), U₀ s (y s)⟫_ℂ := by
        rw [← LinearIsometryEquiv.inner_map_map (U₀ s), LinearIsometryEquiv.apply_symm_apply]
      rw [inner_smul_right, inner_smul_left, e1, e2, sym, map_neg, Complex.conj_I]
      ring
    have c := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
    have a : F t = ⟪U t z, U₀ t (y t)⟫_ℂ := by
      rw [hF]
      show ⟪(U₀ t).symm (U t z), y t⟫_ℂ = _
      rw [← LinearIsometryEquiv.inner_map_map (U₀ t), LinearIsometryEquiv.apply_symm_apply]
    have b : F 0 = ⟪z, x⟫_ℂ := by
      rw [hF]
      show ⟪(U₀ 0).symm (U 0 z), y 0⟫_ℂ = _
      rw [hU.start, LinearIsometryEquiv.symm_apply_apply, start]
    rw [← a, c, b]
  refine ext_inner_left ℂ fun v => ?_
  obtain ⟨z, rfl⟩ := (U t).surjective v
  rw [key, LinearIsometryEquiv.inner_map_map]

/-- The frequency at which atom and wave exchange their quantum. `a` is the strength, and `θ` says how far the wave is out of tune with the atom. -/
noncomputable def pace (a θ : ℝ) : ℝ := √(a ^ 2 + θ ^ 2 / 4)

/-- What stays where it was, up to its phase. -/
noncomputable def stay (a θ t : ℝ) : ℂ := turn (θ / 2 * t) * (Real.cos (pace a θ * t) - Complex.I * (θ / (2 * pace a θ) * Real.sin (pace a θ * t) : ℝ))

/-- What has gone to the other level. -/
noncomputable def cross (a θ t : ℝ) : ℂ := turn (θ / 2 * t) * (-Complex.I * (a / pace a θ * Real.sin (pace a θ * t) : ℝ))

theorem pace_pos {a : ℝ} (a0 : a ≠ 0) (θ : ℝ) : 0 < pace a θ := Real.sqrt_pos.mpr (by positivity)

theorem pace_sq (a θ : ℝ) : pace a θ ^ 2 = a ^ 2 + θ ^ 2 / 4 := Real.sq_sqrt (by positivity)

theorem stay_zero (a θ : ℝ) : stay a θ 0 = 1 := by simp [stay, turn]

theorem cross_zero (a θ : ℝ) : cross a θ 0 = 0 := by simp [cross]

theorem pace_neg (a θ : ℝ) : pace a (-θ) = pace a θ := by simp [pace]

/-- What has gone to the other level grows with what is still there. -/
theorem cross_moves {a : ℝ} (a0 : a ≠ 0) (θ t : ℝ) : HasDerivAt (cross a θ) (-Complex.I * a * turn (θ * t) * stay a (-θ) t) t := by
  have p0 : (pace a θ : ℂ) ≠ 0 := by exact_mod_cast (pace_pos a0 θ).ne'
  have s := ((((hasDerivAt_id t).const_mul (pace a θ)).sin.const_mul (a / pace a θ)).ofReal_comp).const_mul (-Complex.I)
  refine ((Anyroom.turn_moves (θ / 2) t).mul s).congr_deriv ?_
  have tt : turn (θ * t) * turn (-θ / 2 * t) = turn (θ / 2 * t) := by
    rw [← turn_add]
    congr 1
    ring
  rw [stay, pace_neg, mul_assoc (-Complex.I * a), ← mul_assoc (turn (θ * t)), tt]
  simp only [id, mul_one]
  push_cast
  field_simp
  ring

/-- What is still there gets less by what comes back. -/
theorem stay_moves {a : ℝ} (a0 : a ≠ 0) (θ t : ℝ) : HasDerivAt (stay a θ) (-Complex.I * a * turn (θ * t) * cross a (-θ) t) t := by
  have p0 : (pace a θ : ℂ) ≠ 0 := by exact_mod_cast (pace_pos a0 θ).ne'
  have q : (pace a θ : ℂ) ^ 2 = a ^ 2 + θ ^ 2 / 4 := by exact_mod_cast pace_sq a θ
  have c := (((hasDerivAt_id t).const_mul (pace a θ)).cos).ofReal_comp
  have s := ((((hasDerivAt_id t).const_mul (pace a θ)).sin.const_mul (θ / (2 * pace a θ))).ofReal_comp).const_mul Complex.I
  refine ((Anyroom.turn_moves (θ / 2) t).mul (c.sub s)).congr_deriv ?_
  have tt : turn (θ * t) * turn (-θ / 2 * t) = turn (θ / 2 * t) := by
    rw [← turn_add]
    congr 1
    ring
  rw [cross, pace_neg, mul_assoc (-Complex.I * a), ← mul_assoc (turn (θ * t)), tt]
  simp only [id, mul_one, Pi.sub_apply]
  have i2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp
  ring_nf
  simp only [i2, q]
  ring

/-- Nothing is lost. -/
theorem all_there {a : ℝ} (a0 : a ≠ 0) (θ t : ℝ) : ‖stay a θ t‖ ^ 2 + ‖cross a θ t‖ ^ 2 = 1 := by
  have p := pace_pos a0 θ
  have r : ∀ c d : ℝ, ‖(c : ℂ) - Complex.I * (d : ℂ)‖ ^ 2 = c ^ 2 + d ^ 2 := fun c d => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have e1 : ‖stay a θ t‖ ^ 2 = Real.cos (pace a θ * t) ^ 2 + (θ / (2 * pace a θ) * Real.sin (pace a θ * t)) ^ 2 := by
    rw [stay, norm_mul, turn_norm, one_mul, r]
  have e2 : ‖cross a θ t‖ ^ 2 = (a / pace a θ * Real.sin (pace a θ * t)) ^ 2 := by
    rw [cross, norm_mul, turn_norm, one_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have q := pace_sq a θ
  have c := Real.sin_sq_add_cos_sq (pace a θ * t)
  have k : (θ / (2 * pace a θ)) ^ 2 + (a / pace a θ) ^ 2 = 1 := by
    field_simp
    rw [q]; ring
  rw [e1, e2, mul_pow, mul_pow]
  linear_combination c + Real.sin (pace a θ * t) ^ 2 * k

theorem cross_norm (a θ t : ℝ) : ‖cross a θ t‖ = |a / pace a θ * Real.sin (pace a θ * t)| := by
  rw [cross, norm_mul, turn_norm, one_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

end abstract_

end partA

section partB
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap

section atom
variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- **An atom with two levels beside a wave.** `X` is the space of the light, with anything else that does not touch the atom. `V` is the space of light and atom. The maps `up` and `low` put the atom beside the light, in its upper or in its lower level. The hand `b` takes one quantum out of the wave. The energy `K` exchanges one quantum with the strength `a`: the atom goes up and a quantum goes out of the wave, or the reverse. The law without this exchange is `F` for the light and `U₀` for both. The levels have the energies `p` and `q`, and `f` is the frequency of the wave. -/
structure Beside (up low : X →L[ℂ] V) (b : X →L[ℂ] X) (K : V →L[ℂ] V) (a : ℝ) (F : ℝ → X ≃ₗᵢ[ℂ] X) (U₀ : ℝ → V ≃ₗᵢ[ℂ] V) (p q f : ℝ) : Prop where
  up_long : ∀ x, ‖up x‖ = ‖x‖
  low_long : ∀ x, ‖low x‖ = ‖x‖
  apart : ∀ x y, ⟪up x, low y⟫_ℂ = 0
  falls : ∀ x, K (up x) = (a : ℂ) • low (adjoint b x)
  climbs : ∀ x, K (low x) = (a : ℂ) • up (b x)
  up_free : ∀ t x, U₀ t (up x) = turn (-p * t) • up (F t x)
  low_free : ∀ t x, U₀ t (low x) = turn (-q * t) • low (F t x)
  ticks : ∀ t x, b (F t x) = turn (-f * t) • F t (b x)

variable {up low : X →L[ℂ] V} {b : X →L[ℂ] X} {K : V →L[ℂ] V} {a : ℝ} {F : ℝ → X ≃ₗᵢ[ℂ] X} {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {p q f : ℝ}

omit [CompleteSpace V] in
theorem back_eq (Q : V ≃ₗᵢ[ℂ] V) (y z : V) : Q.symm y = z ↔ y = Q z := Q.toEquiv.symm_apply_eq

theorem turn_one (s : ℝ) : turn (-s) * turn s = 1 := by rw [← turn_add]; simp [turn]

omit [CompleteSpace V] in
theorem Beside.length (h : Beside up low b K a F U₀ p q f) (x y : X) : ‖up x + low y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [@norm_add_sq ℂ, h.apart, h.up_long, h.low_long]
  simp

omit [CompleteSpace V] in
theorem Beside.back_ticks (h : Beside up low b K a F U₀ p q f) (t : ℝ) (x : X) : adjoint b (F t x) = turn (f * t) • F t (adjoint b x) := by
  rw [turned_star (turn_norm _) (h.ticks t), Anyroom.turn_conj, neg_mul, neg_neg]

omit [CompleteSpace V] in
/-- The exchange for the atom in its lower level, seen from the free law. -/
theorem Beside.climbs_seen (h : Beside up low b K a F U₀ p q f) (t : ℝ) (x : X) : (U₀ t).symm (K (U₀ t (low x))) = (a * turn ((p - q - f) * t)) • up (b x) := by
  rw [back_eq, map_smul, h.up_free, h.low_free, map_smul, h.climbs, h.ticks, map_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have e : turn (-q * t) * turn (-f * t) = turn ((p - q - f) * t) * turn (-p * t) := by
    rw [← turn_add, ← turn_add]; congr 1; ring
  linear_combination (a : ℂ) * e

omit [CompleteSpace V] in
/-- The exchange for the atom in its upper level, seen from the free law. -/
theorem Beside.falls_seen (h : Beside up low b K a F U₀ p q f) (t : ℝ) (x : X) : (U₀ t).symm (K (U₀ t (up x))) = (a * turn (-(p - q - f) * t)) • low (adjoint b x) := by
  rw [back_eq, map_smul, h.up_free, h.low_free, map_smul, h.falls, h.back_ticks, map_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have e : turn (-p * t) * turn (f * t) = turn (-(p - q - f) * t) * turn (-q * t) := by
    rw [← turn_add, ← turn_add]; congr 1; ring
  linear_combination (a : ℂ) * e

/-- **What happens if the atom starts up, exactly.** Atom and light share a quantum: with `stay` the atom is still up and the light is as before, and with `cross` the atom is low and the light has one quantum more. -/
theorem Beside.from_up (h : Beside up low b K a F U₀ p q f) (full : b * adjoint b = 1) (a0 : a ≠ 0) (hU : Evolves U₀ U fun _ => K) (t : ℝ) (x : X) :
    U t (up x) = U₀ t (stay a (p - q - f) t • up x + cross a (-(p - q - f)) t • low (adjoint b x)) := by
  set θ := p - q - f with hθ
  refine path hU (y := fun t => stay a θ t • up x + cross a (-θ) t • low (adjoint b x)) (by simp only [stay_zero, cross_zero, one_smul, zero_smul, add_zero]) (fun t => ?_) t
  have bb : b (adjoint b x) = x := by rw [← ContinuousLinearMap.mul_apply, full, ContinuousLinearMap.one_apply]
  refine (((stay_moves a0 θ t).smul_const (up x)).add ((cross_moves a0 (-θ) t).smul_const (low (adjoint b x)))).congr_deriv ?_
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, h.falls_seen, h.climbs_seen, bb, ← hθ, neg_neg, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
  congr 2 <;> ring

/-- **What happens if the atom starts low, exactly.** With `cross` the atom is up and one quantum is missing. If the wave was empty, nothing happens. -/
theorem Beside.from_low (h : Beside up low b K a F U₀ p q f) (full : b * adjoint b = 1) (a0 : a ≠ 0) (hU : Evolves U₀ U fun _ => K) (t : ℝ) (x : X) :
    U t (low x) = U₀ t (cross a (p - q - f) t • up (b x) + (stay a (-(p - q - f)) t • low (adjoint b (b x)) + low (x - adjoint b (b x)))) := by
  set θ := p - q - f with hθ
  refine path hU (y := fun t => cross a θ t • up (b x) + (stay a (-θ) t • low (adjoint b (b x)) + low (x - adjoint b (b x)))) (by simp only [stay_zero, cross_zero, one_smul, zero_smul, zero_add]; rw [← map_add]; congr 1; abel) (fun t => ?_) t
  have bb : b (adjoint b (b x)) = b x := by rw [← ContinuousLinearMap.mul_apply, full, ContinuousLinearMap.one_apply]
  have z : b (x - adjoint b (b x)) = 0 := by rw [map_sub, bb, sub_self]
  refine (((cross_moves a0 θ t).smul_const (up (b x))).add (((stay_moves a0 (-θ) t).smul_const (low (adjoint b (b x)))).add_const _)).congr_deriv ?_
  rw [map_add, map_add, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, h.falls_seen, h.climbs_seen, h.climbs_seen, bb, z, map_zero, smul_zero, add_zero, ← hθ, neg_neg, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
  congr 2 <;> ring

/-- The force of a classical wave on the atom. The hand `b` is replaced by the number `w`, which turns with the frequency of the wave. The light itself is left alone. -/
structure Driven (up low : X →L[ℂ] V) (D : ℝ → V →L[ℂ] V) (a : ℝ) (w : ℂ) (f : ℝ) : Prop where
  falls : ∀ t x, D t (up x) = (a * conj (w * turn (-f * t))) • low x
  climbs : ∀ t x, D t (low x) = (a * (w * turn (-f * t))) • up x

variable {D : ℝ → V →L[ℂ] V} {M : ℝ → V ≃ₗᵢ[ℂ] V} {w : ℂ}

omit [CompleteSpace V] [CompleteSpace X] in
theorem Driven.climbs_seen (d : Driven up low D a w f) (h : ∀ t x, U₀ t (up x) = turn (-p * t) • up (F t x)) (h' : ∀ t x, U₀ t (low x) = turn (-q * t) • low (F t x)) (t : ℝ) (x : X) : (U₀ t).symm (D t (U₀ t (low x))) = (a * w * turn ((p - q - f) * t)) • up x := by
  rw [back_eq, map_smul, h, h', map_smul, d.climbs, smul_smul, smul_smul]
  congr 1
  have e : turn (-q * t) * turn (-f * t) = turn ((p - q - f) * t) * turn (-p * t) := by
    rw [← turn_add, ← turn_add]; congr 1; ring
  linear_combination (a : ℂ) * w * e

omit [CompleteSpace V] [CompleteSpace X] in
theorem Driven.falls_seen (d : Driven up low D a w f) (h : ∀ t x, U₀ t (up x) = turn (-p * t) • up (F t x)) (h' : ∀ t x, U₀ t (low x) = turn (-q * t) • low (F t x)) (t : ℝ) (x : X) : (U₀ t).symm (D t (U₀ t (up x))) = (a * conj w * turn (-(p - q - f) * t)) • low x := by
  rw [back_eq, map_smul, h, h', map_smul, d.falls, smul_smul, smul_smul, map_mul, Anyroom.turn_conj]
  congr 1
  have e : turn (-p * t) * turn (-(-f * t)) = turn (-(p - q - f) * t) * turn (-q * t) := by
    rw [← turn_add, ← turn_add]; congr 1; ring
  linear_combination (a : ℂ) * conj w * e

theorem unit_mul {w : ℂ} (w1 : ‖w‖ = 1) : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, w1]; simp

/-- The state of the atom at the time `t` in the classical wave `w`, seen from the free law, if it started with the numbers `c`. -/
noncomputable def moved (a θ : ℝ) (w : ℂ) (t : ℝ) (c : ℂ × ℂ) : ℂ × ℂ := (c.1 * stay a θ t + c.2 * (w * cross a θ t), c.1 * (conj w * cross a (-θ) t) + c.2 * stay a (-θ) t)

omit [CompleteSpace X] in
/-- **The classical law, exactly.** The atom goes up and down, and the light stays as it is. -/
theorem driven_moves (d : Driven up low D a w f) (h : ∀ t x, U₀ t (up x) = turn (-p * t) • up (F t x)) (h' : ∀ t x, U₀ t (low x) = turn (-q * t) • low (F t x)) (a0 : a ≠ 0) (w1 : ‖w‖ = 1) (hM : Evolves U₀ M D) (t : ℝ) (x : X) (c : ℂ × ℂ) :
    M t (c.1 • up x + c.2 • low x) = U₀ t ((moved a (p - q - f) w t c).1 • up x + (moved a (p - q - f) w t c).2 • low x) := by
  set θ := p - q - f with hθ
  have ww := unit_mul w1
  refine path hM (y := fun t => (moved a θ w t c).1 • up x + (moved a θ w t c).2 • low x) (by simp [moved, stay_zero, cross_zero]) (fun t => ?_) t
  have d1 := ((stay_moves a0 θ t).const_mul c.1).add (((cross_moves a0 θ t).const_mul w).const_mul c.2)
  have d2 := (((cross_moves a0 (-θ) t).const_mul (conj w)).const_mul c.1).add ((stay_moves a0 (-θ) t).const_mul c.2)
  refine ((d1.smul_const (up x)).add (d2.smul_const (low x))).congr_deriv ?_
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, d.falls_seen h h', d.climbs_seen h h', ← hθ, neg_neg, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
  simp only [moved]
  congr 2
  · linear_combination Complex.I * a * turn (-θ * t) * c.2 * cross a θ t * ww
  · linear_combination Complex.I * a * turn (θ * t) * c.1 * cross a (-θ) t * ww

end atom

end partB

section partC
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap

section near
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

omit [InnerProductSpace ℂ X] in
/-- If a state `y` is nearly a multiple of a state `x` of the same length, the number can be taken of length one. -/
theorem unit_near [NormedSpace ℂ X] {x y : X} (long : ‖y‖ = ‖x‖) {w : ℂ} {δ : ℝ} (near : ‖y - w • x‖ ≤ δ) : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖y - conj u • x‖ ≤ 2 * δ := by
  by_cases w0 : w = 0
  · refine ⟨1, norm_one, ?_⟩
    rw [w0, zero_smul, sub_zero] at near
    rw [map_one, one_smul]
    linarith [norm_sub_le y x]
  · have n0 : 0 < ‖w‖ := norm_pos_iff.mpr w0
    have nc : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
    refine ⟨conj (w / ‖w‖), by rw [RCLike.norm_conj, norm_div, Complex.norm_real, norm_norm, div_self n0.ne'], ?_⟩
    rw [Complex.conj_conj]
    have a : ‖w • x - (w / ‖w‖) • x‖ ≤ δ := by
      have e : w • x - (w / ‖w‖) • x = (((‖w‖ - 1 : ℝ) : ℂ) * (w / ‖w‖)) • x := by
        rw [← sub_smul]; congr 1; push_cast; field_simp
      rw [e, norm_smul, norm_mul, Complex.norm_real, norm_div, Complex.norm_real, norm_norm, div_self n0.ne', mul_one, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg x), ← abs_mul, sub_mul, one_mul, ← norm_smul, ← long]
      exact (abs_norm_sub_norm_le _ _).trans (by rwa [norm_sub_rev])
    calc ‖y - (w / ‖w‖) • x‖ = ‖(y - w • x) + (w • x - (w / ‖w‖) • x)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- Two states that are nearly multiples of one state are nearly multiples of each other. -/
theorem crossed (c d : ℂ) (x y l : X) : ‖d • x - c • y‖ ^ 2 ≤ (‖c‖ ^ 2 + ‖d‖ ^ 2) * (‖x - c • l‖ ^ 2 + ‖y - d • l‖ ^ 2) := by
  have e : d • x - c • y = d • (x - c • l) - c • (y - d • l) := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm]; abel
  have n : ‖d • x - c • y‖ ≤ ‖d‖ * ‖x - c • l‖ + ‖c‖ * ‖y - d • l‖ := by
    rw [e]; exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul])
  refine (pow_le_pow_left₀ (norm_nonneg _) n 2).trans ?_
  nlinarith [sq_nonneg (‖c‖ * ‖x - c • l‖ - ‖d‖ * ‖y - d • l‖)]

/-- Two pairs of numbers, one of them of length `N` and one of length one. If they have nearly the same direction, the first number of the first pair is not small. -/
theorem angle {c d y z N : ℝ} (c0 : 0 ≤ c) (d0 : 0 ≤ d) (z0 : 0 ≤ z) (Np : 0 < N) (N2 : N ^ 2 = c ^ 2 + d ^ 2) (one : z ^ 2 + y ^ 2 = 1) (near : d * z - c * y ≤ N * z / 2) : N * z / 2 ≤ c := by
  have dN : d ≤ N := le_of_sq_le_sq (by rw [N2]; linarith [sq_nonneg c]) Np.le
  have A : c * z + d * y ≤ N := by
    refine le_of_sq_le_sq ?_ Np.le
    have : N ^ 2 = (c * z + d * y) ^ 2 + (c * y - d * z) ^ 2 := by rw [N2]; linear_combination (-(c ^ 2 + d ^ 2)) * one
    rw [this]
    linarith [sq_nonneg (c * y - d * z)]
  have e : N * (N * z) = c * (c * z + d * y) + d * (d * z - c * y) := by linear_combination z * N2
  have p1 := mul_le_mul_of_nonneg_left A c0
  have p2 := mul_le_mul_of_nonneg_left near d0
  have p3 := mul_le_mul_of_nonneg_right dN (show 0 ≤ N * z / 2 by positivity)
  have B : N * (N * z) ≤ N * (c + N * z / 2) := by rw [e]; linarith
  linarith [le_of_mul_le_mul_left B Np]

/-- Two states `x` and `m` of the same length belong to the two levels of the atom. If both are nearly multiples of one state `l`, then `m` is nearly a multiple of `x`. -/
theorem side_by_side {x m l : X} (long : ‖m‖ = ‖x‖) {y z c d : ℂ} {ε : ℝ} (one : ‖z‖ ^ 2 + ‖y‖ ^ 2 = 1) (e0 : 0 ≤ ε) (s : ‖z • x - c • l‖ ^ 2 + ‖y • m - d • l‖ ^ 2 ≤ ε ^ 2) (runs : 0 < ‖z‖ * ‖y‖) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖m - conj w • x‖ ≤ 4 * (ε / (‖z‖ * ‖y‖)) := by
  have ρ0 : 0 < ‖z‖ := pos_of_mul_pos_left runs (norm_nonneg _)
  have σ0 : 0 < ‖y‖ := pos_of_mul_pos_right runs (norm_nonneg _)
  have σ1 : ‖y‖ ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
  have lb : 0 ≤ ‖x‖ := norm_nonneg x
  have trivial : ‖m - conj (1 : ℂ) • x‖ ≤ 2 * ‖x‖ := by
    rw [map_one, one_smul]
    exact (norm_sub_le _ _).trans_eq (by rw [long, ← two_mul])
  rcases le_or_gt ε (‖z‖ * ‖x‖ / 2) with small | big
  · by_cases x0 : ‖x‖ = 0
    · refine ⟨1, norm_one, trivial.trans ?_⟩
      rw [x0, mul_zero]
      positivity
    have xp : 0 < ‖x‖ := lt_of_le_of_ne lb (Ne.symm x0)
    obtain ⟨N, N0, N2⟩ : ∃ N : ℝ, 0 ≤ N ∧ N ^ 2 = ‖c‖ ^ 2 + ‖d‖ ^ 2 := ⟨√(‖c‖ ^ 2 + ‖d‖ ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
    have k : ‖d • (z • x) - c • (y • m)‖ ≤ N * ε := by
      refine le_of_sq_le_sq ((crossed c d (z • x) (y • m) l).trans ?_) (mul_nonneg N0 e0)
      rw [mul_pow, N2]
      exact mul_le_mul_of_nonneg_left s (by positivity)
    have Np : 0 < N := by
      refine lt_of_le_of_ne N0 fun n0 => ?_
      rw [← n0] at N2
      have c1 : c = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by linarith [sq_nonneg ‖c‖, sq_nonneg ‖d‖]))
      rw [c1, zero_smul, sub_zero, norm_smul] at s
      have : ‖z‖ * ‖x‖ ≤ ε := le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans s) e0
      have := mul_pos ρ0 xp
      linarith
    have cN : N * ‖z‖ / 2 ≤ ‖c‖ := by
      refine angle (norm_nonneg c) (norm_nonneg d) ρ0.le Np N2 one ?_
      have diff := (abs_norm_sub_norm_le (d • (z • x)) (c • (y • m))).trans k
      rw [norm_smul, norm_smul, norm_smul, norm_smul, long, ← mul_assoc, ← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg lb] at diff
      have D1 := ((mul_le_mul_of_nonneg_right (le_abs_self (‖d‖ * ‖z‖ - ‖c‖ * ‖y‖)) lb).trans diff).trans (mul_le_mul_of_nonneg_left small N0)
      exact le_of_mul_le_mul_right (by linarith) xp
    have cp : 0 < ‖c‖ := lt_of_lt_of_le (by positivity) cN
    have c0 : c * y ≠ 0 := norm_pos_iff.mp (by rw [norm_mul]; positivity)
    have e : m - ((c * y)⁻¹ * (d * z)) • x = -((c * y)⁻¹ • (d • (z • x) - c • (y • m))) := by
      rw [smul_sub, smul_smul c, smul_smul (c * y)⁻¹ (c * y), inv_mul_cancel₀ c0, one_smul, smul_smul, smul_smul, neg_sub, mul_assoc]
    have n : ‖m - ((c * y)⁻¹ * (d * z)) • x‖ ≤ 2 * (ε / (‖z‖ * ‖y‖)) := by
      rw [e, norm_neg, norm_smul, norm_inv, norm_mul]
      refine (mul_le_mul_of_nonneg_left k (by positivity)).trans ?_
      rw [inv_mul_le_iff₀ (by positivity)]
      have : ‖c‖ * ‖y‖ * (2 * (ε / (‖z‖ * ‖y‖))) = (2 * ‖c‖ / ‖z‖) * ε := by field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ e0
      rw [le_div_iff₀ ρ0]
      linarith
    obtain ⟨u, u1, hu⟩ := unit_near long n
    exact ⟨u, u1, hu.trans_eq (by ring)⟩
  · refine ⟨1, norm_one, trivial.trans ?_⟩
    rw [← mul_div_assoc, le_div_iff₀ runs]
    have : 2 * ‖x‖ * (‖z‖ * ‖y‖) ≤ 2 * ‖x‖ * (‖z‖ * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left σ1 ρ0.le) (by positivity)
    linarith

variable [CompleteSpace X] {b : X →L[ℂ] X}

theorem put_long (full : b * adjoint b = 1) (x : X) : ‖adjoint b x‖ = ‖x‖ := by
  have e : ⟪adjoint b x, adjoint b x⟫_ℂ = ⟪x, x⟫_ℂ := by rw [adjoint_inner_left, ← ContinuousLinearMap.mul_apply, full, ContinuousLinearMap.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖adjoint b x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e'

theorem put_take_one (full : b * adjoint b = 1) (x : X) : b (adjoint b x) = x := by rw [← ContinuousLinearMap.mul_apply, full, ContinuousLinearMap.one_apply]

/-- The part of a state in which the wave is empty is not longer than the state. -/
theorem empty_small (full : b * adjoint b = 1) (x : X) : ‖x - adjoint b (b x)‖ ≤ ‖x‖ := by
  have o : ⟪adjoint b (b x), x - adjoint b (b x)⟫_ℂ = 0 := by rw [adjoint_inner_left, map_sub, put_take_one full, sub_self, inner_zero_right]
  have s : ‖adjoint b (b x) + (x - adjoint b (b x))‖ ^ 2 = ‖adjoint b (b x)‖ ^ 2 + ‖x - adjoint b (b x)‖ ^ 2 := by
    rw [@norm_add_sq ℂ, o]; simp
  rw [add_sub_cancel] at s
  exact le_of_sq_le_sq (by rw [s]; linarith [sq_nonneg ‖adjoint b (b x)‖]) (norm_nonneg _)

/-- **If the reversed hand is sharp, the wave is hardly ever empty.** -/
theorem seldom_empty (full : b * adjoint b = 1) {w : ℂ} (w1 : ‖w‖ = 1) {x : X} {y : ℝ} (sharp : ‖adjoint b x - conj w • x‖ ≤ y) : ‖x - adjoint b (b x)‖ ≤ y := by
  set r := adjoint b x - conj w • x with hr
  have e : r - adjoint b (b r) = -(conj w • (x - adjoint b (b x))) := by
    rw [hr, map_sub, map_sub, put_take_one full, map_smul, map_smul, smul_sub]; abel
  have n := empty_small full r
  rw [e, norm_neg, norm_smul, RCLike.norm_conj, w1, one_mul] at n
  exact n.trans sharp

/-- If the reversed hand is sharp, the hand is sharp. -/
theorem taken_near (full : b * adjoint b = 1) (small : ‖b‖ ≤ 1) {w : ℂ} (w1 : ‖w‖ = 1) {x : X} {y : ℝ} (sharp : ‖adjoint b x - conj w • x‖ ≤ y) : ‖b x - w • x‖ ≤ y := by
  have := Anyroom.mirror small full x (z := conj w) (by rw [RCLike.norm_conj, w1])
  rw [Complex.conj_conj] at this
  exact this.trans sharp

end near

section atom
variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {up low : X →L[ℂ] V} {b : X →L[ℂ] X} {K : V →L[ℂ] V} {a : ℝ} {F : ℝ → X ≃ₗᵢ[ℂ] X} {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {p q f : ℝ}

omit [CompleteSpace V] in
/-- Light and atom side by side, seen from the free law. -/
theorem Beside.free_pair (h : Beside up low b K a F U₀ p q f) (t : ℝ) (c d : ℂ) (l : X) : c • up l + d • low l = U₀ t ((turn (p * t) * c) • up ((F t).symm l) + (turn (q * t) * d) • low ((F t).symm l)) := by
  have o : ∀ r : ℝ, turn (r * t) * turn (-r * t) = 1 := fun r => by rw [mul_comm, neg_mul]; exact turn_one _
  rw [map_add, map_smul, map_smul, h.up_free, h.low_free, LinearIsometryEquiv.apply_symm_apply, smul_smul, smul_smul]
  congr 2
  · linear_combination -c * o p
  · linear_combination -d * o q

/-- How far the state is from any state in which light and atom are side by side. -/
theorem Beside.far_up (h : Beside up low b K a F U₀ p q f) (full : b * adjoint b = 1) (a0 : a ≠ 0) (hU : Evolves U₀ U fun _ => K) (t : ℝ) (x l : X) (c d : ℂ) :
    ‖U t (up x) - (c • up l + d • low l)‖ ^ 2 = ‖stay a (p - q - f) t • x - (turn (p * t) * c) • (F t).symm l‖ ^ 2 + ‖cross a (-(p - q - f)) t • adjoint b x - (turn (q * t) * d) • (F t).symm l‖ ^ 2 := by
  rw [h.from_up full a0 hU, h.free_pair t, ← map_sub, LinearIsometryEquiv.norm_map, ← h.length]
  congr 2
  rw [map_sub, map_sub, map_smul, map_smul, map_smul, map_smul]
  abel

theorem cross_even (a θ t : ℝ) : ‖cross a (-θ) t‖ = ‖cross a θ t‖ := by rw [cross_norm, cross_norm, pace_neg]

theorem stay_even (a θ t : ℝ) : ‖stay a (-θ) t‖ = ‖stay a θ t‖ := by
  by_cases a0 : a = 0
  · have r : ∀ c d : ℝ, ‖(c : ℂ) - Complex.I * (d : ℂ)‖ ^ 2 = c ^ 2 + d ^ 2 := fun c d => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [stay, stay, norm_mul, norm_mul, turn_norm, turn_norm, one_mul, one_mul, r, r, pace_neg]
    ring
  · have h1 := all_there a0 θ t
    have h2 := all_there a0 (-θ) t
    rw [cross_even] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- **Light that acts as an outside force has a sharp hand.** The atom starts up. At one single time `t` the light is where it would be without the atom, and the atom is in any state of its own, up to `ε`. Then the reversed hand of the wave has a sharp value in the state of the light. -/
theorem Beside.force_sharp (h : Beside up low b K a F U₀ p q f) (full : b * adjoint b = 1) (a0 : a ≠ 0) (hU : Evolves U₀ U fun _ => K) {t ε : ℝ} {x : X} {c d : ℂ} (near : ‖U t (up x) - (c • up (F t x) + d • low (F t x))‖ ≤ ε) (runs : 0 < ‖cross a (p - q - f) t‖) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖adjoint b x - conj w • x‖ ≤ 2 * (ε / ‖cross a (p - q - f) t‖) := by
  have e0 : 0 ≤ ε := (norm_nonneg _).trans near
  have s := pow_le_pow_left₀ (norm_nonneg _) near 2
  rw [h.far_up full a0 hU, LinearIsometryEquiv.symm_apply_apply] at s
  set z := cross a (-(p - q - f)) t with hz
  have nz : ‖z‖ = ‖cross a (p - q - f) t‖ := cross_even _ _ _
  have z0 : z ≠ 0 := norm_pos_iff.mp (by rw [nz]; exact runs)
  have m : ‖z • adjoint b x - (turn (q * t) * d) • x‖ ≤ ε := le_of_sq_le_sq (by linarith [sq_nonneg ‖stay a (p - q - f) t • x - (turn (p * t) * c) • x‖]) e0
  refine unit_near (put_long full x) (w := z⁻¹ * (turn (q * t) * d)) ?_
  have e : adjoint b x - (z⁻¹ * (turn (q * t) * d)) • x = z⁻¹ • (z • adjoint b x - (turn (q * t) * d) • x) := by
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ z0, one_smul]
  rw [e, norm_smul, norm_inv, nz, le_div_iff₀ runs, mul_comm, ← mul_assoc, mul_inv_cancel₀ runs.ne', one_mul]
  exact m

/-- **The same with the atom low at the start.** Then the hand itself is sharp. -/
theorem Beside.force_low (h : Beside up low b K a F U₀ p q f) (full : b * adjoint b = 1) (a0 : a ≠ 0) (hU : Evolves U₀ U fun _ => K) {t ε : ℝ} {x : X} {c d : ℂ} (near : ‖U t (low x) - (c • up (F t x) + d • low (F t x))‖ ≤ ε) (runs : 0 < ‖cross a (p - q - f) t‖) :
    ∃ w : ℂ, ‖b x - w • x‖ ≤ ε / ‖cross a (p - q - f) t‖ := by
  have e0 : 0 ≤ ε := (norm_nonneg _).trans near
  set z := cross a (p - q - f) t with hz
  have z0 : z ≠ 0 := norm_pos_iff.mp runs
  have s := pow_le_pow_left₀ (norm_nonneg _) near 2
  have e : (z • up (b x) + (stay a (-(p - q - f)) t • low (adjoint b (b x)) + low (x - adjoint b (b x)))) - ((turn (p * t) * c) • up x + (turn (q * t) * d) • low x) = up (z • b x - (turn (p * t) * c) • x) + low ((stay a (-(p - q - f)) t • adjoint b (b x) + (x - adjoint b (b x))) - (turn (q * t) * d) • x) := by
    rw [map_sub up, map_sub low _ ((turn (q * t) * d) • x), map_add low, map_smul, map_smul, map_smul, map_smul]
    abel
  rw [h.from_low full a0 hU, h.free_pair t, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.symm_apply_apply, e, h.length] at s
  have m : ‖z • b x - (turn (p * t) * c) • x‖ ≤ ε := le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans s) e0
  refine ⟨z⁻¹ * (turn (p * t) * c), ?_⟩
  have e : b x - (z⁻¹ * (turn (p * t) * c)) • x = z⁻¹ • (z • b x - (turn (p * t) * c) • x) := by
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ z0, one_smul]
  rw [e, norm_smul, norm_inv, le_div_iff₀ runs, mul_comm, ← mul_assoc, mul_inv_cancel₀ runs.ne', one_mul]
  exact m

/-- **It is enough that the atom has a state of its own at one time.** The atom starts up. At the time `t` light and atom are side by side, up to `ε`: the light in any state `l`, the atom in any state. Then the reversed hand of the wave is sharp in the state of the light at the start. -/
theorem Beside.own_sharp (h : Beside up low b K a F U₀ p q f) (full : b * adjoint b = 1) (a0 : a ≠ 0) (hU : Evolves U₀ U fun _ => K) {t ε : ℝ} {x l : X} {c d : ℂ} (near : ‖U t (up x) - (c • up l + d • low l)‖ ≤ ε) (runs : 0 < ‖stay a (p - q - f) t‖ * ‖cross a (p - q - f) t‖) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖adjoint b x - conj w • x‖ ≤ 4 * (ε / (‖stay a (p - q - f) t‖ * ‖cross a (p - q - f) t‖)) := by
  have s := pow_le_pow_left₀ (norm_nonneg _) near 2
  rw [h.far_up full a0 hU] at s
  have one := all_there a0 (p - q - f) t
  rw [← cross_even] at one runs ⊢
  exact side_by_side (put_long full x) one ((norm_nonneg _).trans near) s runs

/-- **Light with a sharp hand acts as an outside force, for ever.** `M` is any law that obeys Schrödinger's equation with the force of the classical wave `w`. Whatever state `c` the atom starts in, light and atom do what `M` says, up to `3 y`, at every time. The error does not grow with the time. -/
theorem Beside.sharp_force (h : Beside up low b K a F U₀ p q f) (full : b * adjoint b = 1) (small : ‖b‖ ≤ 1) (a0 : a ≠ 0) (hU : Evolves U₀ U fun _ => K) {D : ℝ → V →L[ℂ] V} {M : ℝ → V ≃ₗᵢ[ℂ] V} {w : ℂ} (d : Driven up low D a w f) (w1 : ‖w‖ = 1) (hM : Evolves U₀ M D) {x : X} {y : ℝ} (sharp : ‖adjoint b x - conj w • x‖ ≤ y) (t : ℝ) {c : ℂ × ℂ} (hc : ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 ≤ 1) :
    ‖U t (c.1 • up x + c.2 • low x) - M t (c.1 • up x + c.2 • low x)‖ ≤ 3 * y := by
  have y0 : 0 ≤ y := (norm_nonneg _).trans sharp
  rw [driven_moves d h.up_free h.low_free a0 w1 hM, map_add, map_smul, map_smul, h.from_up full a0 hU, h.from_low full a0 hU, ← map_smul (U₀ t), ← map_smul (U₀ t), ← map_add (U₀ t), ← map_sub (U₀ t), LinearIsometryEquiv.norm_map]
  have one := all_there a0 (p - q - f) t
  have ce := cross_even a (p - q - f) t
  have se := stay_even a (p - q - f) t
  rw [moved]
  set θ := p - q - f
  have e : (c.1 • (stay a θ t • up x + cross a (-θ) t • low (adjoint b x)) + c.2 • (cross a θ t • up (b x) + (stay a (-θ) t • low (adjoint b (b x)) + low (x - adjoint b (b x))))) - ((c.1 * stay a θ t + c.2 * (w * cross a θ t)) • up x + (c.1 * (conj w * cross a (-θ) t) + c.2 * stay a (-θ) t) • low x)
      = up ((c.2 * cross a θ t) • (b x - w • x)) + low ((c.1 * cross a (-θ) t) • (adjoint b x - conj w • x) + (c.2 * (1 - stay a (-θ) t)) • (x - adjoint b (b x))) := by
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul, add_smul, mul_sub, sub_smul, mul_one]
    have e1 : c.2 * (w * cross a θ t) = c.2 * cross a θ t * w := by ring
    have e2 : c.1 * (conj w * cross a (-θ) t) = c.1 * cross a (-θ) t * conj w := by ring
    rw [e1, e2]
    abel
  rw [e]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h.length]
  have s1 : ‖stay a (-θ) t‖ ≤ 1 := by rw [se]; nlinarith [sq_nonneg ‖cross a θ t‖, norm_nonneg (stay a θ t)]
  have k1 : ‖cross a θ t‖ ≤ 1 := by nlinarith [sq_nonneg ‖stay a θ t‖, norm_nonneg (cross a θ t)]
  have n1 : ‖(c.2 * cross a θ t) • (b x - w • x)‖ ≤ ‖c.2‖ * y := by
    rw [norm_smul, norm_mul]
    exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) k1) (taken_near full small w1 sharp) (norm_nonneg _) (norm_nonneg _)
  have n2 : ‖(c.1 * cross a (-θ) t) • (adjoint b x - conj w • x) + (c.2 * (1 - stay a (-θ) t)) • (x - adjoint b (b x))‖ ≤ (‖c.1‖ + 2 * ‖c.2‖) * y := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul, norm_mul, ce, add_mul]
    refine add_le_add (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) k1) sharp (norm_nonneg _) (norm_nonneg _)) (mul_le_mul ?_ (seldom_empty full w1 sharp) (norm_nonneg _) (by positivity))
    rw [mul_comm 2]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one]; linarith
  have m1 := pow_le_pow_left₀ (norm_nonneg _) n1 2
  have m2 := pow_le_pow_left₀ (norm_nonneg _) n2 2
  refine (add_le_add m1 m2).trans ?_
  have k : ‖c.2‖ ^ 2 + (‖c.1‖ + 2 * ‖c.2‖) ^ 2 ≤ 9 := by nlinarith [sq_nonneg (‖c.1‖ - ‖c.2‖), sq_nonneg ‖c.1‖, sq_nonneg ‖c.2‖]
  calc _ = (‖c.2‖ ^ 2 + (‖c.1‖ + 2 * ‖c.2‖) ^ 2) * y ^ 2 := by ring
    _ ≤ 9 * y ^ 2 := mul_le_mul_of_nonneg_right k (sq_nonneg _)
    _ = _ := by ring

/-- **A hand that points nowhere ties the atom to the light.** If the hand has the mean zero in the state of the light, then after the time `t` light and atom are far from every state in which they are side by side. -/
theorem Beside.tied (h : Beside up low b K a F U₀ p q f) (full : b * adjoint b = 1) (a0 : a ≠ 0) (hU : Evolves U₀ U fun _ => K) {x : X} (nowhere : ⟪x, b x⟫_ℂ = 0) (t : ℝ) (l : X) (c d : ℂ) :
    min ‖stay a (p - q - f) t‖ ‖cross a (p - q - f) t‖ * ‖x‖ ≤ ‖U t (up x) - (c • up l + d • low l)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h.far_up full a0 hU, ← cross_even a (p - q - f)]
  set z := stay a (p - q - f) t
  set y := cross a (-(p - q - f)) t
  set c' := turn (p * t) * c
  set d' := turn (q * t) * d
  set μ := min ‖z‖ ‖y‖
  have μ0 : 0 ≤ μ := le_min (norm_nonneg _) (norm_nonneg _)
  have μz : μ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ μ0 (min_le_left _ _) 2
  have μy : μ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ μ0 (min_le_right _ _) 2
  have long := put_long full x
  have o : ⟪x, adjoint b x⟫_ℂ = 0 := by rw [adjoint_inner_right, ← inner_conj_symm, nowhere, map_zero]
  have e : ‖d' • (z • x) - c' • (y • adjoint b x)‖ ^ 2 = (‖d'‖ ^ 2 * ‖z‖ ^ 2 + ‖c'‖ ^ 2 * ‖y‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, smul_smul, smul_smul, inner_smul_left, inner_smul_right, o, norm_smul, norm_smul, norm_mul, norm_mul, long]
    simp
    ring
  have k := crossed c' d' (z • x) (y • adjoint b x) ((F t).symm l)
  rw [e] at k
  have x2 := sq_nonneg ‖x‖
  by_cases n : ‖c'‖ ^ 2 + ‖d'‖ ^ 2 = 0
  · have c0 : c' = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg ‖c'‖, sq_nonneg ‖d'‖]))
    rw [c0, zero_smul, sub_zero, norm_smul, mul_pow, mul_pow]
    exact (mul_le_mul_of_nonneg_right μz x2).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have pos : 0 < ‖c'‖ ^ 2 + ‖d'‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm n)
    refine le_of_mul_le_mul_left (le_trans ?_ k) pos
    rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ x2
    nlinarith [mul_le_mul_of_nonneg_left μz (sq_nonneg ‖d'‖), mul_le_mul_of_nonneg_left μy (sq_nonneg ‖c'‖)]

/-- If the light is to be where it would be without the atom, the distance is even larger. -/
theorem Beside.tied_same (h : Beside up low b K a F U₀ p q f) (full : b * adjoint b = 1) (a0 : a ≠ 0) (hU : Evolves U₀ U fun _ => K) {x : X} (nowhere : ⟪x, b x⟫_ℂ = 0) (t : ℝ) (c d : ℂ) :
    ‖cross a (p - q - f) t‖ * ‖x‖ ≤ ‖U t (up x) - (c • up (F t x) + d • low (F t x))‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h.far_up full a0 hU, LinearIsometryEquiv.symm_apply_apply, ← cross_even a (p - q - f)]
  have o : ⟪adjoint b x, x⟫_ℂ = 0 := by rw [adjoint_inner_left, nowhere]
  have e : ‖cross a (-(p - q - f)) t • adjoint b x - (turn (q * t) * d) • x‖ ^ 2 = (‖cross a (-(p - q - f)) t‖ * ‖x‖) ^ 2 + ‖(turn (q * t) * d) • x‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_left, inner_smul_right, o, norm_smul (cross a _ t), put_long full]
    simp
  rw [e]
  linarith [sq_nonneg ‖stay a (p - q - f) t • x - (turn (p * t) * c) • x‖, sq_nonneg ‖(turn (q * t) * d) • x‖]

end atom

end partC

section partD
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap
open Stored Waveclocks Travels Anyroom MeasureTheory Atomlight
open Counters (poor poor_norm poor_sub hand_less put_put take_full)

attribute [local irreducible] Waveclocks.take Waveclocks.hand

section field
variable {κ : Type*} [Countable κ] {Q W : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Light with an atom beside it.** `Q` is the space of everything in the universe except the light and the atom, and `W` is the same with the atom. A state `A` of the atom is a map from `Q` to `W`. The result is the state in which the light, with the rest, is in the state `L` and the atom is in the state `A`. -/
noncomputable def with_ (A : Q →L[ℂ] W) : Field κ Q →L[ℂ] Field κ W := A.compLpL 2 Measure.count

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
theorem with_at (A : Q →L[ℂ] W) (x : Field κ Q) (n : κ →₀ ℕ) : with_ A x n = A (x n) := Measure.ae_count_iff.mp (A.coeFn_compLpL x) n

theorem with_hand (A : Q →L[ℂ] W) (k : κ) (x : Field κ Q) : hand (W := W) k (with_ A x) = with_ A (hand (W := Q) k x) :=
  same fun n => by rw [hand_at, with_at, with_at, hand_at]

theorem with_back (A : Q →L[ℂ] W) (k : κ) (x : Field κ Q) : adjoint (hand (W := W) k) (with_ A x) = with_ A (adjoint (hand (W := Q) k) x) := by
  refine same fun n => ?_
  rw [hand_take, hand_take, with_at]
  by_cases h : Finsupp.single k 1 ≤ n
  · obtain ⟨m, rfl⟩ := exists_add_of_le h
    rw [add_comm, Truecounts.put_at, Truecounts.put_at, with_at]
  · rw [Truecounts.put_none _ _ h, Truecounts.put_none _ _ h, map_zero]

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
theorem beside_with (g : W →L[ℂ] W) (A : Q →L[ℂ] W) (x : Field κ Q) : Waveclocks.beside (κ := κ) g (with_ A x) = with_ (g ∘L A) x :=
  same fun n => by rw [beside_at, with_at, with_at]; rfl

/-- **An atom with two levels.** `up` and `low` are its two levels. The step `g` leads from `low` to `up` with the strength `a`, and its reverse leads back. Without light the levels have the energies `p` and `q`, and the rest of the universe follows its own law `R₀`. There can be more levels, as long as `g` does not touch them. -/
structure Atom (up low : Q →L[ℂ] W) (g : W →L[ℂ] W) (a : ℝ) (R₀ : ℝ → Q ≃ₗᵢ[ℂ] Q) (R : ℝ → W ≃ₗᵢ[ℂ] W) (p q : ℝ) : Prop where
  up_long : ∀ x, ‖up x‖ = ‖x‖
  low_long : ∀ x, ‖low x‖ = ‖x‖
  apart : ∀ x y, ⟪up x, low y⟫_ℂ = 0
  climbs : ∀ x, g (low x) = (a : ℂ) • up x
  top : ∀ x, g (up x) = 0
  falls : ∀ x, adjoint g (up x) = (a : ℂ) • low x
  floor : ∀ x, adjoint g (low x) = 0
  up_free : ∀ t x, R t (up x) = turn (-p * t) • up (R₀ t x)
  low_free : ∀ t x, R t (low x) = turn (-q * t) • low (R₀ t x)

variable {up low : Q →L[ℂ] W} {g : W →L[ℂ] W} {a p q : ℝ} {R₀ : ℝ → Q ≃ₗᵢ[ℂ] Q} {R : ℝ → W ≃ₗᵢ[ℂ] W} {f : κ → ℝ} {k : κ} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W}

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
theorem with_long {A : Q →L[ℂ] W} (h : ∀ x, ‖A x‖ = ‖x‖) (x : Field κ Q) : ‖with_ A x‖ = ‖x‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  exact congrArg _ (eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun n => by rw [with_at, h]))

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
theorem with_apart (h : ∀ x y, ⟪up x, low y⟫_ℂ = 0) (x y : Field κ Q) : ⟪with_ up x, with_ low y⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)) (integral_zero _ _)
  show ⟪with_ up x n, with_ low y n⟫_ℂ = 0
  rw [with_at, with_at, h]

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
theorem with_smul (c : ℂ) (A : Q →L[ℂ] W) (x : Field κ Q) : with_ (c • A) x = c • with_ A x :=
  same fun n => by rw [with_at, at_smul, with_at]; rfl

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
theorem with_nothing (x : Field κ Q) : with_ (0 : Q →L[ℂ] W) x = 0 := by
  have := with_smul (0 : ℂ) (0 : Q →L[ℂ] W) x
  rwa [zero_smul, zero_smul] at this

omit [CompleteSpace Q] [CompleteSpace W] in
theorem with_law {A : Q →L[ℂ] W} {r : ℝ} (h : ∀ t x, R t (A x) = turn (r * t) • A (R₀ t x)) (t : ℝ) (x : Field κ Q) : law f R t (with_ A x) = turn (r * t) • with_ A (law f R₀ t x) :=
  same fun n => by rw [law_at, with_at, h, at_smul, with_at, law_at, map_smul, smul_comm]

theorem hand_ticks (R₀ : ℝ → Q ≃ₗᵢ[ℂ] Q) (k : κ) (t : ℝ) (x : Field κ Q) : hand (W := Q) k (law f R₀ t x) = turn (-f k * t) • law f R₀ t (hand (W := Q) k x) :=
  same fun n => by
    rw [hand_at, law_at, at_smul, law_at, hand_at, smul_smul, ← turn_add, energy_add, energy_one, Nat.cast_one, one_mul]
    congr 2
    ring

/-- The atom beside the light is an atom in the sense of `Beside`. -/
theorem Atom.beside (h : Atom up low g a R₀ R p q) (f : κ → ℝ) (k : κ) : Beside (with_ (κ := κ) up) (with_ low) (hand (W := Q) k) (push hand (fun _ => Waveclocks.beside g) {k}) a (law f R₀) (law f R) p q (f k) where
  up_long := with_long h.up_long
  low_long := with_long h.low_long
  apart := with_apart h.apart
  falls x := by
    have e1 : g ∘L up = 0 := ContinuousLinearMap.ext h.top
    have e2 : adjoint g ∘L up = (a : ℂ) • low := ContinuousLinearMap.ext h.falls
    rw [push_one, with_hand, beside_with, beside_with, e1, e2, with_nothing, zero_add, with_smul, map_smul, with_back]
  climbs x := by
    have e1 : g ∘L low = (a : ℂ) • up := ContinuousLinearMap.ext h.climbs
    have e2 : adjoint g ∘L low = 0 := ContinuousLinearMap.ext h.floor
    rw [push_one, with_hand, beside_with, beside_with, e1, e2, with_nothing, map_zero, add_zero, with_smul]
  up_free := with_law h.up_free
  low_free := with_law h.low_free
  ticks := hand_ticks R₀ k

omit [Countable κ] [CompleteSpace Q] in
theorem Atom.driven (h : Atom up low g a R₀ R p q) (f : κ → ℝ) (k : κ) (w : ℂ) : Driven (with_ (κ := κ) up) (with_ low) (fun t => Waveclocks.beside (drive (fun _ => g) (fun k => -f k) {k} (fun _ => w) t)) a w (f k) where
  falls t x := by
    have e : drive (fun _ => g) (fun k => -f k) {k} (fun _ => w) t ∘L up = (a * conj (w * turn (-f k * t))) • low := ContinuousLinearMap.ext fun v => by
      have s : adjoint ((w * turn (-f k * t)) • g) = conj (w * turn (-f k * t)) • adjoint g := star_smul _ _
      rw [ContinuousLinearMap.comp_apply, drive, Finset.sum_singleton, s, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, h.top, h.falls, smul_zero, zero_add, smul_smul, mul_comm]
      rfl
    rw [beside_with, e, with_smul]
  climbs t x := by
    have e : drive (fun _ => g) (fun k => -f k) {k} (fun _ => w) t ∘L low = (a * (w * turn (-f k * t))) • up := ContinuousLinearMap.ext fun v => by
      have s : adjoint ((w * turn (-f k * t)) • g) = conj (w * turn (-f k * t)) • adjoint g := star_smul _ _
      rw [ContinuousLinearMap.comp_apply, drive, Finset.sum_singleton, s, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, h.floor, h.climbs, smul_zero, add_zero, smul_smul, mul_comm]
      rfl
    rw [beside_with, e, with_smul]

/-- **Light and atom side by side.** The light, with the rest of the universe, is in the state `L`. The atom is in the state with the numbers `c` for `up` and `low`. -/
noncomputable def pair (up low : Q →L[ℂ] W) (L : Field κ Q) (c : ℂ × ℂ) : Field κ W := c.1 • with_ up L + c.2 • with_ low L

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
theorem pair_up (L : Field κ Q) : pair up low L (1, 0) = with_ up L := by simp [pair]

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
theorem pair_low (L : Field κ Q) : pair up low L (0, 1) = with_ low L := by simp [pair]

/-- How far the atom is still in its level at the time `t`. The wave `k` is out of tune with the atom by `p - q - f k`. -/
noncomputable abbrev held (f : κ → ℝ) (k : κ) (a p q t : ℝ) : ℝ := ‖stay a (p - q - f k) t‖

/-- How far the atom has gone to its other level at the time `t`. -/
noncomputable abbrev gone (f : κ → ℝ) (k : κ) (a p q t : ℝ) : ℝ := ‖cross a (p - q - f k) t‖

omit [Countable κ] in
/-- In numbers: `gone` is `(a / Ω) |sin (Ω t)|` with `Ω ^ 2 = a ^ 2 + (p - q - f k) ^ 2 / 4`, and `held ^ 2 + gone ^ 2 = 1`. If the wave is in tune with the atom, these are `|sin (a t)|` and `|cos (a t)|`. -/
theorem gone_is (f : κ → ℝ) (k : κ) (a0 : a ≠ 0) (p q t : ℝ) : gone f k a p q t = |a / √(a ^ 2 + (p - q - f k) ^ 2 / 4) * Real.sin (√(a ^ 2 + (p - q - f k) ^ 2 / 4) * t)| ∧ held f k a p q t ^ 2 + gone f k a p q t ^ 2 = 1 :=
  ⟨cross_norm _ _ _, all_there a0 _ _⟩

/-- **Only a sharp wave acts as an outside force.** An atom with two levels exchanges quanta with the wave `k`. The light, with anything else in the universe, is in the state `L`. The light acts as an outside force on the atom if for each start `c` of the atom, light and atom stay side by side: the light is where it would be without the atom, and the atom is in some state `m c` of its own. Nothing else is asked of `m`. Let this be so up to `ε` at one single time `t`. Then there is a number `w` of length one such that the hand of the wave points at `w` in the state `L`, up to `2 ε / gone`. The same holds for the reversed hand, so the wave is hardly ever empty. There is no other error, and `t` need not be small. -/
theorem only_waves (h : Atom up low g a R₀ R p q) (a0 : a ≠ 0) (hU : Evolves (law f R) U fun _ => push hand (fun _ => Waveclocks.beside g) {k}) {L : Field κ Q} {t ε : ℝ} (runs : 0 < gone f k a p q t)
    {m : ℂ × ℂ → ℂ × ℂ} (force : ∀ c : ℂ × ℂ, ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 ≤ 1 → ‖U t (pair up low L c) - pair up low (law f R₀ t L) (m c)‖ ≤ ε) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖adjoint (hand (W := Q) k) L - conj w • L‖ ≤ 2 * (ε / gone f k a p q t) ∧ ‖hand (W := Q) k L - w • L‖ ≤ 2 * (ε / gone f k a p q t) ∧ ‖L - adjoint (hand (W := Q) k) (hand (W := Q) k L)‖ ≤ 2 * (ε / gone f k a p q t) := by
  have s := force (1, 0) (by simp)
  rw [pair_up] at s
  obtain ⟨w, w1, hw⟩ := (h.beside f k).force_sharp (hand_full k) a0 hU s runs
  exact ⟨w, w1, hw, taken_near (X := Field κ Q) (b := hand (W := Q) k) (hand_full k) (hand_less k) w1 hw, seldom_empty (X := Field κ Q) (b := hand (W := Q) k) (hand_full k) w1 hw⟩

/-- **One start of the atom is enough.** If the atom starts low and light and atom are side by side at the time `t` up to `ε`, the hand of the wave points at a number `w`, up to `ε / gone`. The length of `w` is nearly the length of `hand k L`. So it is nearly one if `L` has the length one and the wave is hardly ever empty. -/
theorem from_below (h : Atom up low g a R₀ R p q) (a0 : a ≠ 0) (hU : Evolves (law f R) U fun _ => push hand (fun _ => Waveclocks.beside g) {k}) {L : Field κ Q} (one : ‖L‖ = 1) {t ε : ℝ} (runs : 0 < gone f k a p q t)
    {c : ℂ × ℂ} (near : ‖U t (pair up low L (0, 1)) - pair up low (law f R₀ t L) c‖ ≤ ε) :
    ∃ w : ℂ, ‖hand (W := Q) k L - w • L‖ ≤ ε / gone f k a p q t ∧ |‖hand (W := Q) k L‖ - ‖w‖| ≤ ε / gone f k a p q t := by
  have near' : ‖U t (with_ low L) - (c.1 • with_ up (law f R₀ t L) + c.2 • with_ low (law f R₀ t L))‖ ≤ ε := by
    rw [← pair_low (up := up)]; exact near
  obtain ⟨w, hw⟩ := (h.beside f k).force_low (c := c.1) (d := c.2) (hand_full k) a0 hU near' runs
  refine ⟨w, hw, ?_⟩
  have := (abs_norm_sub_norm_le (hand (W := Q) k L) (w • L)).trans hw
  rwa [norm_smul, one, mul_one] at this

/-- **It is enough that the atom has a state of its own.** The atom starts up. At one time `t` light and atom are side by side up to `ε`. Here the light can be in any state `L'`, also one that the atom has changed. Then the hand of the wave points at a number `w` of length one in the state `L`, up to `4 ε / (held * gone)`. -/
theorem own_state (h : Atom up low g a R₀ R p q) (a0 : a ≠ 0) (hU : Evolves (law f R) U fun _ => push hand (fun _ => Waveclocks.beside g) {k}) {L L' : Field κ Q} {t ε : ℝ} (runs : 0 < held f k a p q t * gone f k a p q t)
    {c : ℂ × ℂ} (near : ‖U t (pair up low L (1, 0)) - pair up low L' c‖ ≤ ε) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖adjoint (hand (W := Q) k) L - conj w • L‖ ≤ 4 * (ε / (held f k a p q t * gone f k a p q t)) ∧ ‖hand (W := Q) k L - w • L‖ ≤ 4 * (ε / (held f k a p q t * gone f k a p q t)) := by
  have near' : ‖U t (with_ up L) - (c.1 • with_ up L' + c.2 • with_ low L')‖ ≤ ε := by
    rw [← pair_up (low := low)]; exact near
  obtain ⟨w, w1, hw⟩ := (h.beside f k).own_sharp (c := c.1) (d := c.2) (hand_full k) a0 hU near' runs
  exact ⟨w, w1, hw, taken_near (X := Field κ Q) (b := hand (W := Q) k) (hand_full k) (hand_less k) w1 hw⟩

/-- **A sharp wave acts as an outside force, for ever.** Let the reversed hand of the wave `k` point at the mirror image of `w` in the state `L`, up to `y`. Let `M` be the law of the atom with the force of the classical wave `w`: Schrödinger's equation with an energy that depends on time. Then for every start `c` of the atom and at every time, light and atom do what they would do if the light were this outside force, up to `3 y`. In that case they are side by side, and the light is where it would be without the atom. -/
theorem waves_do (h : Atom up low g a R₀ R p q) (a0 : a ≠ 0) (hU : Evolves (law f R) U fun _ => push hand (fun _ => Waveclocks.beside g) {k}) {L : Field κ Q} {w : ℂ} (w1 : ‖w‖ = 1) {y : ℝ} (sharp : ‖adjoint (hand (W := Q) k) L - conj w • L‖ ≤ y)
    {M : ℝ → W ≃ₗᵢ[ℂ] W} (hM : Evolves R M (drive (fun _ => g) (fun k => -f k) {k} fun _ => w)) (t : ℝ) {c : ℂ × ℂ} (hc : ‖c.1‖ ^ 2 + ‖c.2‖ ^ 2 ≤ 1) :
    ‖U t (pair up low L c) - law f M t (pair up low L c)‖ ≤ 3 * y ∧ ∃ m : ℂ × ℂ, law f M t (pair up low L c) = pair up low (law f R₀ t L) m := by
  have E : Evolves (law (κ := κ) f R) (law f M) fun t => Waveclocks.beside (drive (fun _ => g) (fun k => -f k) {k} (fun _ => w) t) :=
    carry (f := f) hM (fun t => drive_norm (fun _ => g) _ {k} (w := fun _ => w) (fun _ => w1) t) fun t => by rw [beside_star, hM.sym]
  refine ⟨(h.beside f k).sharp_force (hand_full k) (hand_less k) a0 hU (h.driven f k w) w1 E sharp t hc, ?_⟩
  set n := moved a (p - q - f k) w t c
  refine ⟨(turn (-p * t) * n.1, turn (-q * t) * n.2), ?_⟩
  have B := h.beside f k
  rw [pair, driven_moves (h.driven f k w) B.up_free B.low_free a0 w1 E, map_add, map_smul, map_smul, B.up_free, B.low_free, smul_smul, smul_smul, pair, mul_comm n.1, mul_comm n.2]

/-- **Once is always.** If the atom, started up, has a state of its own at one single time `t`, up to `ε`, then for every start and at every time it obeys Schrödinger's equation with a classical wave as an outside force, up to `12 ε / (held * gone)`. -/
theorem once_always (h : Atom up low g a R₀ R p q) (a0 : a ≠ 0) (hU : Evolves (law f R) U fun _ => push hand (fun _ => Waveclocks.beside g) {k}) {L L' : Field κ Q} {t ε : ℝ} (runs : 0 < held f k a p q t * gone f k a p q t)
    {c : ℂ × ℂ} (near : ‖U t (pair up low L (1, 0)) - pair up low L' c‖ ≤ ε) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ M : ℝ → W ≃ₗᵢ[ℂ] W, Evolves R M (drive (fun _ => g) (fun k => -f k) {k} fun _ => w) → ∀ s, ∀ d : ℂ × ℂ, ‖d.1‖ ^ 2 + ‖d.2‖ ^ 2 ≤ 1 → ‖U s (pair up low L d) - law f M s (pair up low L d)‖ ≤ 12 * (ε / (held f k a p q t * gone f k a p q t)) := by
  obtain ⟨w, w1, hw, -⟩ := own_state h a0 hU runs near
  exact ⟨w, w1, fun M hM s d hd => (waves_do h a0 hU w1 hw hM s hd).1.trans_eq (by ring)⟩

/-- In a state of light that never changes, the hand of a wave points nowhere. -/
theorem still_nowhere (moving : f k ≠ 0) {L : Field κ Q} (still : ∀ t, ∃ z : ℂ, law f R₀ t L = z • L) : ⟪L, hand (W := Q) k L⟫_ℂ = 0 := by
  obtain ⟨z, hz⟩ := still (Real.pi / f k)
  by_cases l0 : L = 0
  · rw [l0, inner_zero_left]
  have n0 : ‖L‖ ≠ 0 := norm_ne_zero_iff.mpr l0
  have z1 : ‖z‖ = 1 := by
    have := congrArg norm hz
    rw [LinearIsometryEquiv.norm_map, norm_smul] at this
    exact (mul_right_cancel₀ n0 (by rw [one_mul]; exact this)).symm
  have e1 : ⟪law f R₀ (Real.pi / f k) L, hand (W := Q) k (law f R₀ (Real.pi / f k) L)⟫_ℂ = -⟪L, hand (W := Q) k L⟫_ℂ := by
    have : turn (-f k * (Real.pi / f k)) = -1 := by
      have : -f k * (Real.pi / f k) = -Real.pi := by field_simp
      rw [this, ← Anyroom.turn_conj]
      simp [turn, Complex.exp_pi_mul_I]
    rw [hand_ticks, inner_smul_right, LinearIsometryEquiv.inner_map_map, this, neg_one_mul]
  have e2 : ⟪law f R₀ (Real.pi / f k) L, hand (W := Q) k (law f R₀ (Real.pi / f k) L)⟫_ℂ = ⟪L, hand (W := Q) k L⟫_ℂ := by
    rw [hz, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (conj z), unit_mul z1, one_mul]
  have : (2 : ℂ) * ⟪L, hand (W := Q) k L⟫_ℂ = 0 := by linear_combination e1 - e2
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- **Light that never changes ties the atom to itself.** Let the state `L` of the light, with the rest of the universe, never change. The atom starts up. Then at the time `t` light and atom are far from every state in which they are side by side: the distance is at least the smaller one of `held` and `gone`. If the light is to be where it would be without the atom, the distance is at least `gone`. So such a state is no outside force. Only the histories in it are. -/
theorem still_light_entangles (h : Atom up low g a R₀ R p q) (a0 : a ≠ 0) (hU : Evolves (law f R) U fun _ => push hand (fun _ => Waveclocks.beside g) {k}) (moving : f k ≠ 0) {L : Field κ Q} (one : ‖L‖ = 1) (still : ∀ t, ∃ z : ℂ, law f R₀ t L = z • L) (t : ℝ) :
    (∀ (L' : Field κ Q) (c : ℂ × ℂ), min (held f k a p q t) (gone f k a p q t) ≤ ‖U t (pair up low L (1, 0)) - pair up low L' c‖) ∧ ∀ c : ℂ × ℂ, gone f k a p q t ≤ ‖U t (pair up low L (1, 0)) - pair up low (law f R₀ t L) c‖ := by
  have n := still_nowhere (R₀ := R₀) moving still
  refine ⟨fun L' c => ?_, fun c => ?_⟩
  · have := (h.beside f k).tied (hand_full k) a0 hU n t L' c.1 c.2
    rwa [one, mul_one, ← pair_up (low := low)] at this
  · have := (h.beside f k).tied_same (hand_full k) a0 hU n t c.1 c.2
    rwa [one, mul_one, ← pair_up (low := low)] at this

end field

end partD

section partE
open scoped InnerProductSpace ComplexConjugate
open OneTime Allwaves ContinuousLinearMap
open Stored Waveclocks Travels Anyroom MeasureTheory
open Counters (poor poor_sub hand_less put_put back_less backs_com take_less)

attribute [local irreducible] Waveclocks.take Waveclocks.hand

section means
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : Type*} [Fintype J]

/-- The means of two nearly equal pairs of states, for finitely many states together. -/
theorem means {χ u v : J → V} {α β : J → ℂ} {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (sum : ∑ j, ‖χ j‖ ^ 2 ≤ 1) (α1 : ∀ j, ‖α j‖ ≤ 1) (v1 : ∀ j, ‖v j‖ ≤ ‖χ j‖) (hu : ∑ j, ‖u j - α j • χ j‖ ^ 2 ≤ A ^ 2) (hv : ∑ j, ‖v j - β j • χ j‖ ^ 2 ≤ B ^ 2) :
    ‖∑ j, ⟪u j, v j⟫_ℂ - ∑ j, (‖χ j‖ ^ 2 : ℝ) * (conj (α j) * β j)‖ ≤ A + B := by
  have cs : ∀ {w : J → V} {C : ℝ}, 0 ≤ C → ∑ j, ‖w j‖ ^ 2 ≤ C ^ 2 → ∑ j, ‖w j‖ * ‖χ j‖ ≤ C := fun {w C} C0 hw => by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have a := Real.sqrt_le_sqrt hw
    have b := Real.sqrt_le_sqrt sum
    rw [Real.sqrt_sq C0] at a
    rw [Real.sqrt_one] at b
    exact (mul_le_mul a b (Real.sqrt_nonneg _) C0).trans_eq (mul_one C)
  rw [← Finset.sum_sub_distrib]
  have e : ∀ j, ⟪u j, v j⟫_ℂ - (‖χ j‖ ^ 2 : ℝ) * (conj (α j) * β j) = ⟪u j - α j • χ j, v j⟫_ℂ + ⟪α j • χ j, v j - β j • χ j⟫_ℂ := fun j => by
    have s : ⟪χ j, χ j⟫_ℂ = ((‖χ j‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, s]
    ring
  refine (norm_sum_le_of_le _ (n := fun j => ‖u j - α j • χ j‖ * ‖χ j‖ + ‖v j - β j • χ j‖ * ‖χ j‖) fun j _ => ?_).trans ?_
  · rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (v1 j) (norm_nonneg _))) ((norm_inner_le_norm _ _).trans ?_))
    rw [mul_comm, norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (α1 j)) (norm_nonneg _)
  · rw [Finset.sum_add_distrib]
    exact add_le_add (cs A0 hu) (cs B0 hv)

end means

section division
variable {κ : Type*} {J J' : Type*} [Fintype J] [Fintype J']

/-- How many quanta there are in a pattern. -/
noncomputable def amount (p : κ →₀ ℕ) : ℝ := energy (fun _ => 1) p

theorem amount_nonneg (p : κ →₀ ℕ) : 0 ≤ amount p := Finset.sum_nonneg fun _ _ => by positivity

/-- The product of the positions `w k`, each as often as the pattern has quanta in the wave `k`. -/
noncomputable def places (w : κ → ℂ) (p : κ →₀ ℕ) : ℂ := p.prod fun k n => w k ^ n

theorem places_add (w : κ → ℂ) (p q : κ →₀ ℕ) : places w (p + q) = places w p * places w q := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem places_small {w : κ → ℂ} (w1 : ∀ k, ‖w k‖ ≤ 1) (p : κ →₀ ℕ) : ‖places w p‖ ≤ 1 := by
  rw [places, Finsupp.prod, norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (w1 k)

variable [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace W] in
theorem take_none (v : Field κ W) : take (0 : κ →₀ ℕ) v = v := same fun n => by rw [take_at, add_zero]

omit [CompleteSpace W] in
theorem take_below (p : κ →₀ ℕ) (v : Field κ W) : ‖take p v‖ ≤ ‖v‖ := Anyclocks.below (take_less p) v

/-- **Several quanta.** If the hands of the waves in `s` are sharp in the mean square over the parts, then taking out the quanta `p` multiplies each part by the product of its positions, with an error of at most `y` for each quantum. -/
theorem many {χ : J → Field κ W} {w : J → κ → ℂ} (w1 : ∀ j k, ‖w j k‖ ≤ 1) {s : Finset κ} {y : ℝ} (y0 : 0 ≤ y) (sharp : ∀ k ∈ s, ∑ j, ‖hand (W := W) k (χ j) - w j k • χ j‖ ^ 2 ≤ y ^ 2) (p : κ →₀ ℕ) : (∀ k, p k ≠ 0 → k ∈ s) → ∑ j, ‖take p (χ j) - places (w j) p • χ j‖ ^ 2 ≤ (amount p * y) ^ 2 := by
  have more : ∀ p q : κ →₀ ℕ, ∑ j, ‖take p (χ j) - places (w j) p • χ j‖ ^ 2 ≤ (amount p * y) ^ 2 → ∑ j, ‖take q (χ j) - places (w j) q • χ j‖ ^ 2 ≤ (amount q * y) ^ 2 → ∑ j, ‖take (p + q) (χ j) - places (w j) (p + q) • χ j‖ ^ 2 ≤ (amount (p + q) * y) ^ 2 := fun p q hp hq => by
    have e : amount (p + q) * y = amount q * y + amount p * y := by rw [amount, energy_add, ← amount, ← amount]; ring
    rw [e]
    refine mink (mul_nonneg (amount_nonneg q) y0) (mul_nonneg (amount_nonneg p) y0) (fun _ => norm_nonneg _) (fun j => ?_) hq hp
    have : take (p + q) (χ j) - places (w j) (p + q) • χ j = take p (take q (χ j) - places (w j) q • χ j) + places (w j) q • (take p (χ j) - places (w j) p • χ j) := by
      rw [← take_add, ContinuousLinearMap.mul_apply, places_add, map_sub, map_smul, smul_sub, smul_smul, mul_comm]; abel
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add (take_below _ _) ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (places_small (w1 j) q)
  have none : ∑ j, ‖take (0 : κ →₀ ℕ) (χ j) - places (w j) 0 • χ j‖ ^ 2 ≤ (amount (0 : κ →₀ ℕ) * y) ^ 2 := by
    simp only [take_none, places, Finsupp.prod_zero_index, one_smul, sub_self, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  classical
  induction p using Finsupp.induction_linear with
  | zero => exact fun _ => none
  | add p q ip iq =>
    intro h
    refine more p q (ip fun k hk => h k ?_) (iq fun k hk => h k ?_) <;> rw [Finsupp.add_apply] <;> omega
  | single k n =>
    intro h
    induction n with
    | zero => rw [Finsupp.single_zero]; exact none
    | succ n ih =>
      have hk : k ∈ s := h k (by simp)
      rw [Finsupp.single_add]
      refine more _ _ (ih fun i hi => ?_) ?_
      · by_cases e : k = i
        · rwa [← e]
        · exact absurd (Finsupp.single_eq_of_ne (Ne.symm e)) hi
      · have a : amount (Finsupp.single k 1) = 1 := by rw [amount, energy_one]; simp
        have b : ∀ j, places (w j) (Finsupp.single k 1) = w j k := fun j => by rw [places, Finsupp.prod_single_index (h := fun k n => w j k ^ n) (pow_zero _), pow_one]
        rw [a, one_mul]
        simp only [b, ← hand_take]
        exact sharp k hk

/-- **The division is told by the counts.** A state is divided into parts `χ j`, and in each part the hands of the waves in `s` point at the numbers `w j k`, up to `y` in the mean square. Then the average of any product of these positions over the parts is what the means of the hands show, up to `y` for each quantum. -/
theorem told {χ : J → Field κ W} (sum : ∑ j, ‖χ j‖ ^ 2 ≤ 1) {w : J → κ → ℂ} (w1 : ∀ j k, ‖w j k‖ ≤ 1) {s : Finset κ} {y : ℝ} (y0 : 0 ≤ y) (sharp : ∀ k ∈ s, ∑ j, ‖hand (W := W) k (χ j) - w j k • χ j‖ ^ 2 ≤ y ^ 2) {p q : κ →₀ ℕ} (hp : ∀ k, p k ≠ 0 → k ∈ s) (hq : ∀ k, q k ≠ 0 → k ∈ s) :
    ‖∑ j, ⟪take q (χ j), take p (χ j)⟫_ℂ - ∑ j, (‖χ j‖ ^ 2 : ℝ) * (conj (places (w j) q) * places (w j) p)‖ ≤ (amount q + amount p) * y := by
  rw [add_mul]
  exact means (mul_nonneg (amount_nonneg q) y0) (mul_nonneg (amount_nonneg p) y0) sum (fun j => places_small (w1 j) q) (fun j => take_below p _) (many w1 y0 sharp q hq) (many w1 y0 sharp p hp)

/-- **There is only one division into waves.** Two families `χ` and `χ'` of parts are given. In both the hands of the waves in `s` are sharp, with the positions `w` and `w'` and the errors `y` and `y'` in the mean square. Both show the same, up to `η`, if one takes out the quanta `p` and compares with taking out the quanta `q`. Then the chances of the positions agree: the average of each product of positions `w ^ p * conj (w ^ q)` is the same in both, up to `y + y'` for each quantum. These averages fix the chances of all positions. -/
theorem one_division {χ : J → Field κ W} {χ' : J' → Field κ W} (sum : ∑ j, ‖χ j‖ ^ 2 ≤ 1) (sum' : ∑ j, ‖χ' j‖ ^ 2 ≤ 1) {w : J → κ → ℂ} {w' : J' → κ → ℂ} (w1 : ∀ j k, ‖w j k‖ ≤ 1) (w1' : ∀ j k, ‖w' j k‖ ≤ 1) {s : Finset κ} {y y' : ℝ} (y0 : 0 ≤ y) (y0' : 0 ≤ y')
    (sharp : ∀ k ∈ s, ∑ j, ‖hand (W := W) k (χ j) - w j k • χ j‖ ^ 2 ≤ y ^ 2) (sharp' : ∀ k ∈ s, ∑ j, ‖hand (W := W) k (χ' j) - w' j k • χ' j‖ ^ 2 ≤ y' ^ 2)
    {p q : κ →₀ ℕ} (hp : ∀ k, p k ≠ 0 → k ∈ s) (hq : ∀ k, q k ≠ 0 → k ∈ s) {η : ℝ} (alike : ‖∑ j, ⟪take q (χ j), take p (χ j)⟫_ℂ - ∑ j, ⟪take q (χ' j), take p (χ' j)⟫_ℂ‖ ≤ η) :
    ‖∑ j, (‖χ j‖ ^ 2 : ℝ) * (conj (places (w j) q) * places (w j) p) - ∑ j, (‖χ' j‖ ^ 2 : ℝ) * (conj (places (w' j) q) * places (w' j) p)‖ ≤ (amount q + amount p) * (y + y') + η := by
  have a := told sum w1 y0 sharp hp hq
  have b := told sum' w1' y0' sharp' hp hq
  rw [norm_sub_rev] at a
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j, ⟪take q (χ j), take p (χ j)⟫_ℂ) _).trans ?_
  have c := norm_sub_le_norm_sub_add_norm_sub (∑ j, ⟪take q (χ j), take p (χ j)⟫_ℂ) (∑ j, ⟪take q (χ' j), take p (χ' j)⟫_ℂ) (∑ j, (‖χ' j‖ ^ 2 : ℝ) * (conj (places (w' j) q) * places (w' j) p))
  linarith

/-- The same if both families show the same for every question `B`. -/
theorem one_division_all {χ : J → Field κ W} {χ' : J' → Field κ W} (sum : ∑ j, ‖χ j‖ ^ 2 ≤ 1) (sum' : ∑ j, ‖χ' j‖ ^ 2 ≤ 1) {w : J → κ → ℂ} {w' : J' → κ → ℂ} (w1 : ∀ j k, ‖w j k‖ ≤ 1) (w1' : ∀ j k, ‖w' j k‖ ≤ 1) {s : Finset κ} {y y' : ℝ} (y0 : 0 ≤ y) (y0' : 0 ≤ y')
    (sharp : ∀ k ∈ s, ∑ j, ‖hand (W := W) k (χ j) - w j k • χ j‖ ^ 2 ≤ y ^ 2) (sharp' : ∀ k ∈ s, ∑ j, ‖hand (W := W) k (χ' j) - w' j k • χ' j‖ ^ 2 ≤ y' ^ 2)
    (alike : ∀ B : Field κ W →L[ℂ] Field κ W, ∑ j, ⟪χ j, B (χ j)⟫_ℂ = ∑ j, ⟪χ' j, B (χ' j)⟫_ℂ) {p q : κ →₀ ℕ} (hp : ∀ k, p k ≠ 0 → k ∈ s) (hq : ∀ k, q k ≠ 0 → k ∈ s) :
    ‖∑ j, (‖χ j‖ ^ 2 : ℝ) * (conj (places (w j) q) * places (w j) p) - ∑ j, (‖χ' j‖ ^ 2 : ℝ) * (conj (places (w' j) q) * places (w' j) p)‖ ≤ (amount q + amount p) * (y + y') := by
  have h := alike (adjoint (take (W := W) q) * take (W := W) p)
  simp only [ContinuousLinearMap.mul_apply, adjoint_inner_right] at h
  have := one_division sum sum' w1 w1' y0 y0' sharp sharp' hp hq (η := 0) (by rw [h, sub_self, norm_zero])
  rwa [add_zero] at this

variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

omit [CompleteSpace W] in
theorem take_law (p : κ →₀ ℕ) (t : ℝ) (x : Field κ W) : take p (law f R t x) = turn (-energy f p * t) • law f R t (take p x) :=
  same fun n => by
    rw [take_at, at_smul, Atomlight.law_at, Atomlight.law_at, take_at, smul_smul, ← turn_add, energy_add]
    congr 2
    ring

omit [CompleteSpace W] in
/-- In a state that never changes, taking out quanta of different energies gives states that have nothing in common. -/
theorem still_apart {Φ : Field κ W} (still : ∀ t, ∃ z : ℂ, law f R t Φ = z • Φ) {p q : κ →₀ ℕ} (other : energy f p ≠ energy f q) : ⟪take q Φ, take p Φ⟫_ℂ = 0 := by
  set d := energy f q - energy f p with hd
  have d0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm other)
  obtain ⟨z, hz⟩ := still (Real.pi / d)
  by_cases l0 : Φ = 0
  · rw [l0, map_zero, inner_zero_left]
  have n0 : ‖Φ‖ ≠ 0 := norm_ne_zero_iff.mpr l0
  have z1 : ‖z‖ = 1 := by
    have := congrArg norm hz
    rw [LinearIsometryEquiv.norm_map, norm_smul] at this
    exact (mul_right_cancel₀ n0 (by rw [one_mul]; exact this)).symm
  have zz : conj z * z = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, z1]; simp
  have e1 : ⟪take q (law f R (Real.pi / d) Φ), take p (law f R (Real.pi / d) Φ)⟫_ℂ = -⟪take q Φ, take p Φ⟫_ℂ := by
    have t : conj (turn (-energy f q * (Real.pi / d))) * turn (-energy f p * (Real.pi / d)) = -1 := by
      have e : -energy f p * (Real.pi / d) + - -energy f q * (Real.pi / d) = Real.pi := by
        have : (energy f q - energy f p) * (Real.pi / d) = Real.pi := by rw [← hd]; field_simp
        linarith
      rw [Anyroom.turn_conj, ← neg_mul, ← turn_add, e]
      simp [turn, Complex.exp_pi_mul_I]
    rw [take_law, take_law, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, ← mul_assoc, t, neg_one_mul]
  have e2 : ⟪take q (law f R (Real.pi / d) Φ), take p (law f R (Real.pi / d) Φ)⟫_ℂ = ⟪take q Φ, take p Φ⟫_ℂ := by
    rw [hz, map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, zz, one_mul]
  have : (2 : ℂ) * ⟪take q Φ, take p Φ⟫_ℂ = 0 := by linear_combination e1 - e2
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- **No beginning of time is preferred.** A state `Φ` never changes. It is divided into parts in which the hands of the waves in `s` are sharp, and the parts together show what `Φ` shows, up to `η`, if one takes out the quanta `p` and compares with taking out the quanta `q`. If `p` and `q` have different energies, the average of `w ^ p * conj (w ^ q)` over the parts is nearly zero. These are the averages that would change if all waves went on for a while. -/
theorem no_beginning {Φ : Field κ W} (still : ∀ t, ∃ z : ℂ, law f R t Φ = z • Φ) {χ : J → Field κ W} (sum : ∑ j, ‖χ j‖ ^ 2 ≤ 1) {w : J → κ → ℂ} (w1 : ∀ j k, ‖w j k‖ ≤ 1) {s : Finset κ} {y : ℝ} (y0 : 0 ≤ y) (sharp : ∀ k ∈ s, ∑ j, ‖hand (W := W) k (χ j) - w j k • χ j‖ ^ 2 ≤ y ^ 2)
    {p q : κ →₀ ℕ} (hp : ∀ k, p k ≠ 0 → k ∈ s) (hq : ∀ k, q k ≠ 0 → k ∈ s) (other : energy f p ≠ energy f q) {η : ℝ} (alike : ‖∑ j, ⟪take q (χ j), take p (χ j)⟫_ℂ - ⟪take q Φ, take p Φ⟫_ℂ‖ ≤ η) :
    ‖∑ j, (‖χ j‖ ^ 2 : ℝ) * (conj (places (w j) q) * places (w j) p)‖ ≤ (amount q + amount p) * y + η := by
  have a := told sum w1 y0 sharp hp hq
  rw [still_apart still other, sub_zero] at alike
  rw [norm_sub_rev] at a
  have := norm_le_norm_sub_add (∑ j, (‖χ j‖ ^ 2 : ℝ) * (conj (places (w j) q) * places (w j) p)) (∑ j, ⟪take q (χ j), take p (χ j)⟫_ℂ)
  linarith

/-- Quanta that are put in first, or later, make no difference to taking quanta out, if these are there. -/
theorem skips (p m : κ →₀ ℕ) (Φ : Field κ W) : ‖take p (adjoint (take (W := W) m) Φ) - adjoint (take (W := W) m) (take p Φ)‖ ≤ ‖poor p Φ‖ := by
  have c : take p (adjoint (take (W := W) m) (adjoint (take (W := W) p) (take p Φ))) = adjoint (take (W := W) m) (take p Φ) := by
    rw [put_put, ← ContinuousLinearMap.mul_apply (take p), take_full, ContinuousLinearMap.one_apply]
  have e : take p (adjoint (take (W := W) m) Φ) - adjoint (take (W := W) m) (take p Φ) = take p (adjoint (take (W := W) m) (poor p Φ)) := by
    rw [poor_sub, map_sub, map_sub, c]
  rw [e]
  exact (take_below _ _).trans_eq (put_norm m _)

theorem alike_after {Φ : Field κ W} (one : ‖Φ‖ = 1) (m p q : κ →₀ ℕ) : ‖⟪take q (adjoint (take (W := W) m) Φ), take p (adjoint (take (W := W) m) Φ)⟫_ℂ - ⟪take q Φ, take p Φ⟫_ℂ‖ ≤ ‖poor q Φ‖ + ‖poor p Φ‖ := by
  have k : ⟪adjoint (take (W := W) m) (take q Φ), adjoint (take (W := W) m) (take p Φ)⟫_ℂ = ⟪take q Φ, take p Φ⟫_ℂ := by
    rw [adjoint_inner_left, ← ContinuousLinearMap.mul_apply (take m), take_full, ContinuousLinearMap.one_apply]
  have n1 : ‖take p (adjoint (take (W := W) m) Φ)‖ ≤ 1 := (take_below _ _).trans_eq ((put_norm m Φ).trans one)
  have n2 : ‖adjoint (take (W := W) m) (take q Φ)‖ ≤ 1 := (put_norm m _).trans_le ((take_below _ _).trans_eq one)
  have r1 := skips q m Φ
  have r2 := skips p m Φ
  rw [← k]
  generalize adjoint (take (W := W) m) (take q Φ) = x1 at *
  generalize adjoint (take (W := W) m) (take p Φ) = x2 at *
  generalize take q (adjoint (take (W := W) m) Φ) = y1 at *
  generalize take p (adjoint (take (W := W) m) Φ) = y2 at *
  have e : ⟪y1, y2⟫_ℂ - ⟪x1, x2⟫_ℂ = ⟪y1 - x1, y2⟫_ℂ + ⟪x1, y2 - x2⟫_ℂ := by rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_))
  · exact (mul_le_of_le_one_right (norm_nonneg _) n1).trans r1
  · exact (mul_le_of_le_one_left (norm_nonneg _) n2).trans r2

/-- **There is such a division.** Every state `Φ` of length one can be divided into finitely many parts in which the reversed hands of the waves in `s`, and the hands as well, are sharp up to `y`. The parts together show what `Φ` shows if quanta are taken out and compared, up to the parts of `Φ` in which these quanta are missing. So this is exact if there are enough quanta. -/
theorem there_is_one [DecidableEq κ] (s : Finset κ) {Φ : Field κ W} (one : ‖Φ‖ = 1) {y : ℝ} (y0 : 0 < y) : ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧
    (∀ k ∈ s, ∑ j, ‖adjoint (hand (W := W) k) (χ j) - conj (w j k) • χ j‖ ^ 2 ≤ y ^ 2) ∧ (∀ k ∈ s, ∑ j, ‖hand (W := W) k (χ j) - w j k • χ j‖ ^ 2 ≤ y ^ 2) ∧
    ∀ p q : κ →₀ ℕ, ‖∑ j, ⟪take q (χ j), take p (χ j)⟫_ℂ - ⟪take q Φ, take p Φ⟫_ℂ‖ ≤ ‖poor q Φ‖ + ‖poor p Φ‖ := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((2 / y) ^ 2)
  have L0 : (0 : ℝ) < L := lt_of_le_of_lt (sq_nonneg _) hL
  have L1 : L ≠ 0 := by rintro rfl; simp at L0
  have few : 4 / (L : ℝ) ≤ y ^ 2 := by
    rw [div_pow, div_lt_iff₀ (by positivity)] at hL
    rw [div_le_iff₀ L0]
    linarith
  obtain ⟨J, i, χ, z, z1, -, -, near, seen⟩ := compared (p := fun _ => (1 : Field κ W →L[ℂ] Field κ W)) (q := fun k => adjoint (hand (W := W) k)) (fun k => Anyclocks.single (back_less k)) (fun j k => by
    rw [Anyclocks.alone, Anyclocks.alone]
    exact backs_com j k) L1 Φ s
  simp only [Anyclocks.alone, one, one_pow, mul_one] at near seen
  have near' : ∀ k ∈ s, ∑ j, ‖adjoint (hand (W := W) k) (χ j) - conj (conj (z j k)) • χ j‖ ^ 2 ≤ y ^ 2 := fun k hk => by
    simp only [Complex.conj_conj]
    exact (near k hk).trans few
  refine ⟨J, i, χ, fun j k => conj (z j k), fun j k => by rw [RCLike.norm_conj, z1], ?_, near', fun k hk => ?_, fun p q => ?_⟩
  · have := seen 1 1 1 0 fun Y hY => by
      obtain ⟨m, rfl⟩ := steps_back hY
      rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K, put_norm, one]; simp
    have e : ∀ j, ⟪(1 : Field κ W →L[ℂ] Field κ W) (χ j), (1 : Field κ W →L[ℂ] Field κ W) (χ j)⟫_ℂ = ((‖χ j‖ ^ 2 : ℝ) : ℂ) := fun j => by rw [ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [e] at this
    have := sub_eq_zero.mp (norm_le_zero_iff.mp this)
    exact_mod_cast this
  · refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans (near' k hk)
    rw [Complex.conj_conj]
    exact mirror (V := Field κ W) (a := hand (W := W) k) (hand_less k) (hand_full k) (χ j) (z1 j k)
  · refine seen (take q) (take p) _ _ fun Y hY => ?_
    obtain ⟨m, rfl⟩ := steps_back hY
    exact alike_after one m p q

end division

end partE

section partG
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap

section any
variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {up low : X →L[ℂ] V} {b : X →L[ℂ] X} {K : V →L[ℂ] V} {a : ℝ} {F : ℝ → X ≃ₗᵢ[ℂ] X} {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {p q f : ℝ}

theorem turn_near (s : ℝ) : ‖turn s - 1‖ ≤ |s| := by
  have d : ∀ r ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun r : ℝ => turn (1 * r)) (Complex.I * (1 : ℝ) * turn (1 * r)) Set.univ r := fun r _ => (Anyroom.turn_moves 1 r).hasDerivWithinAt
  have n := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) d (fun r _ => by rw [norm_mul, norm_mul, turn_norm]; simp) (Set.mem_univ 0) (Set.mem_univ s)
  have z : turn 0 = 1 := by simp [turn]
  simp only [one_mul, sub_zero, z, Real.norm_eq_abs] at n
  exact n

/-- A path that starts at zero and never goes faster than `C` stays within `C` times the time. -/
theorem not_far {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {y y' : ℝ → E} {T C : ℝ} (T0 : 0 ≤ T) (d : ∀ s, HasDerivAt y (y' s) s) (slow : ∀ s ∈ Set.Icc 0 T, ‖y' s‖ ≤ C) : ‖y T - y 0‖ ≤ C * T := by
  have := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s _ => (d s).hasDerivWithinAt) slow (Set.left_mem_Icc.mpr T0) (Set.right_mem_Icc.mpr T0)
  rwa [sub_zero, Real.norm_of_nonneg T0] at this

/-- What a map finds in a state is not longer than the state, if the map only looks at one level of the atom. -/
theorem look_small {A : X →L[ℂ] V} (h : ∀ x, ‖A x‖ = ‖x‖) (v : V) : ‖adjoint A v‖ ≤ ‖v‖ := by
  have n : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun x => by rw [h, one_mul]
  have m : ‖adjoint A‖ ≤ 1 := (LinearIsometryEquiv.norm_map adjoint A).trans_le n
  exact (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) m)

theorem look_same {A : X →L[ℂ] V} (h : ∀ x, ‖A x‖ = ‖x‖) (x : X) : adjoint A (A x) = x := by
  exact DFunLike.congr_fun ((norm_map_iff_adjoint_comp_self A).mp h) x

/-- **The first moments, for any strength.** Here `b` can be any operator that is not larger than one. In a short time the atom goes up by `- i a t b x`, with an error that is small compared with `t`. -/
theorem Beside.early (h : Beside up low b K a F U₀ p q f) (small : ‖b‖ ≤ 1) (hU : Evolves U₀ U fun _ => K) {t : ℝ} (t0 : 0 ≤ t) (x : X) :
    ‖adjoint up ((U₀ t).symm (U t (low x))) - (-Complex.I * a * t) • b x‖ ≤ |a| * ((|p - q - f| * t + a ^ 2 * t ^ 2) * ‖x‖) * t := by
  set θ := p - q - f with hθ
  let y : ℝ → V := fun s => (U₀ s).symm (U s (low x))
  have start : y 0 = low x := by show (U₀ 0).symm (U 0 (low x)) = _; rw [hU.start, LinearIsometryEquiv.symm_apply_apply]
  have back : ∀ v, ‖adjoint b v‖ ≤ ‖v‖ := fun v => Anyclocks.below (by rwa [LinearIsometryEquiv.norm_map]) v
  have take : ∀ v, ‖b v‖ ≤ ‖v‖ := fun v => Anyclocks.below small v
  have long : ∀ s, ‖y s‖ = ‖x‖ := fun s => by
    show ‖(U₀ s).symm (U s (low x))‖ = _
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, h.low_long]
  -- the parts of the exchange, seen from the free law
  have moved : ∀ (A : X →L[ℂ] V) (c : ℂ) (B : X →L[ℂ] V) (C : X →L[ℂ] X) (s : ℝ), (∀ v, (U₀ s).symm (K (U₀ s (A v))) = c • B (adjoint C v)) → ∀ v, adjoint A ((U₀ s).symm (K (U₀ s v))) = conj c • C (adjoint B v) := fun A c B C s hA v => by
    refine ext_inner_left ℂ fun u => ?_
    have e : ⟪A u, (U₀ s).symm (K (U₀ s v))⟫_ℂ = ⟪(U₀ s).symm (K (U₀ s (A u))), v⟫_ℂ := by
      rw [← LinearIsometryEquiv.inner_map_map (U₀ s), LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.inner_map_map (U₀ s) ((U₀ s).symm _), LinearIsometryEquiv.apply_symm_apply]
      nth_rw 2 [← hU.sym s]
      rw [adjoint_inner_left]
    rw [adjoint_inner_right, e, hA, inner_smul_left, inner_smul_right, ← adjoint_inner_right, adjoint_inner_left]
  have ups : ∀ s v, adjoint up ((U₀ s).symm (K (U₀ s v))) = (a * turn (θ * s)) • b (adjoint low v) := fun s v => by
    rw [moved up (a * turn (-θ * s)) low b s (h.falls_seen s), map_mul, Complex.conj_ofReal, Anyroom.turn_conj, neg_mul, neg_neg]
  have lows : ∀ s v, adjoint low ((U₀ s).symm (K (U₀ s v))) = (a * turn (-θ * s)) • adjoint b (adjoint up v) := fun s v => by
    rw [moved low (a * turn (θ * s)) up (adjoint b) s (fun v => by rw [adjoint_adjoint]; exact h.climbs_seen s v), map_mul, Complex.conj_ofReal, Anyroom.turn_conj, neg_mul]
  have same : ∀ s, U s (low x) = U₀ s (y s) := fun s => (LinearIsometryEquiv.apply_symm_apply _ _).symm
  have look : ∀ (A : X →L[ℂ] V) s, HasDerivAt (fun s => adjoint A (y s)) (-Complex.I • adjoint A ((U₀ s).symm (K (U₀ s (y s))))) s := fun A s => by
    refine (((adjoint A).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (hU.moves (low x) s)).congr_deriv ?_
    show adjoint A (-Complex.I • (U₀ s).symm (K (U s (low x)))) = _
    rw [map_smul, same s]
  have a0 := abs_nonneg a
  have x0 := norm_nonneg x
  have an : ‖(a : ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  -- the atom is up only a little
  have few : ∀ s, 0 ≤ s → ‖adjoint up (y s)‖ ≤ |a| * ‖x‖ * s := fun s s0 => by
    have n := not_far (C := |a| * ‖x‖) s0 (look up) fun r _ => by
      rw [ups, norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_mul, turn_norm, mul_one, an]
      exact mul_le_mul_of_nonneg_left ((take _).trans ((look_small h.low_long _).trans_eq (long r))) a0
    have z : adjoint up (y 0) = 0 := by
      refine ext_inner_left ℂ fun u => ?_
      rw [start, adjoint_inner_right, h.apart, inner_zero_right]
    rwa [z, sub_zero] at n
  -- the lower level has hardly changed
  have still : ∀ s, 0 ≤ s → ‖adjoint low (y s) - x‖ ≤ a ^ 2 * s ^ 2 * ‖x‖ := fun s s0 => by
    have n := not_far (C := |a| * (|a| * ‖x‖ * s)) s0 (look low) fun r hr => by
      rw [lows, norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_mul, turn_norm, mul_one, an]
      exact mul_le_mul_of_nonneg_left ((back _).trans ((few r hr.1).trans (mul_le_mul_of_nonneg_left hr.2 (by positivity)))) a0
    rw [start, look_same h.low_long] at n
    refine n.trans_eq ?_
    rw [← sq_abs a]; ring
  -- so the atom goes up evenly
  have d : ∀ s, HasDerivAt (fun s : ℝ => adjoint up (y s) - (-Complex.I * a * s) • b x) (-Complex.I • adjoint up ((U₀ s).symm (K (U₀ s (y s)))) - (-Complex.I * a) • b x) s := fun s => by
    have c : HasDerivAt (fun s : ℝ => (-Complex.I * a * s : ℂ)) (-Complex.I * a) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (-Complex.I * (a : ℂ))
    exact (look up s).sub (c.smul_const (b x))
  have n := not_far (C := |a| * ((|θ| * t + a ^ 2 * t ^ 2) * ‖x‖)) t0 d fun r hr => by
    have e : -Complex.I • adjoint up ((U₀ r).symm (K (U₀ r (y r)))) - (-Complex.I * a) • b x = (-Complex.I * a) • (turn (θ * r) • b (adjoint low (y r) - x) + (turn (θ * r) - 1) • b x) := by
      rw [ups, map_sub, smul_smul, smul_add, smul_smul, smul_sub, sub_smul, one_smul, smul_sub, smul_smul, mul_assoc (-Complex.I) (a : ℂ) (turn (θ * r))]
      abel
    rw [e, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, an]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) a0
    rw [norm_smul, norm_smul, turn_norm, one_mul]
    have r2 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
    have n1 : ‖b (adjoint low (y r) - x)‖ ≤ a ^ 2 * t ^ 2 * ‖x‖ := (take _).trans ((still r hr.1).trans (by gcongr))
    have n2 : ‖turn (θ * r) - 1‖ * ‖b x‖ ≤ |θ| * t * ‖x‖ := by
      refine mul_le_mul ((turn_near _).trans ?_) (take _) (norm_nonneg _) (by positivity)
      rw [abs_mul, abs_of_nonneg hr.1]
      exact mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)
    linarith
  have z : adjoint up (y 0) = 0 := by
    refine ext_inner_left ℂ fun u => ?_
    rw [start, adjoint_inner_right, h.apart, inner_zero_right]
  have e0 : adjoint up (y 0) - (-Complex.I * a * ((0 : ℝ) : ℂ)) • b x = 0 := by rw [z]; simp
  rw [e0, sub_zero] at n
  exact n

/-- **An outside force needs a sharp value, for any strength.** Let the atom start low, and let light and atom be side by side at the time `t`, up to `ε`. Then the state of the light is nearly an eigenvector of the operator `b` that takes out the quantum, whatever its strength is. The error is `ε / (a t)`, and a second part that goes to zero with `t`. -/
theorem Beside.any_strength (h : Beside up low b K a F U₀ p q f) (small : ‖b‖ ≤ 1) (hU : Evolves U₀ U fun _ => K) (a0 : a ≠ 0) {t ε : ℝ} (t0 : 0 < t) {x : X} {c d : ℂ} (near : ‖U t (low x) - (c • up (F t x) + d • low (F t x))‖ ≤ ε) :
    ∃ w : ℂ, ‖b x - w • x‖ ≤ ε / (|a| * t) + (|p - q - f| * t + a ^ 2 * t ^ 2) * ‖x‖ := by
  set c' := turn (p * t) * c
  have at0 : 0 < |a| * t := mul_pos (abs_pos.mpr a0) t0
  have n0 : -Complex.I * a * t ≠ 0 := by simp [a0, t0.ne']
  have nn : ‖-Complex.I * (a : ℂ) * (t : ℂ)‖ = |a| * t := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg t0.le]
  have one : ‖adjoint up ((U₀ t).symm (U t (low x))) - c' • x‖ ≤ ε := by
    have z : adjoint up (low x) = 0 := by
      refine ext_inner_left ℂ fun u => ?_
      rw [adjoint_inner_right, h.apart, inner_zero_right]
    have e : adjoint up ((U₀ t).symm (U t (low x))) - c' • x = adjoint up ((U₀ t).symm (U t (low x) - (c • up (F t x) + d • low (F t x)))) := by
      rw [h.free_pair t, LinearIsometryEquiv.symm_apply_apply, map_sub, LinearIsometryEquiv.symm_apply_apply, map_sub, map_add, map_smul, map_smul, look_same h.up_long, z, smul_zero, add_zero]
    rw [e]
    exact (look_small h.up_long _).trans (by rwa [LinearIsometryEquiv.norm_map])
  have two := h.early small hU t0.le x
  refine ⟨(-Complex.I * a * t)⁻¹ * c', ?_⟩
  set v := adjoint up ((U₀ t).symm (U t (low x)))
  have e : b x - ((-Complex.I * a * t)⁻¹ * c') • x = (-Complex.I * a * t)⁻¹ • ((v - c' • x) - (v - (-Complex.I * a * t) • b x)) := by
    rw [sub_sub_sub_cancel_left, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ n0, one_smul]
  rw [e, norm_smul, norm_inv, nn, inv_mul_le_iff₀ at0]
  refine (norm_sub_le _ _).trans ((add_le_add one two).trans_eq ?_)
  field_simp

end any

end partG

section partH
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap
open Stored Waveclocks Travels Anyroom MeasureTheory Atomlight
open Counters (hand_less)

attribute [local irreducible] Waveclocks.take Waveclocks.hand

section both
variable {κ : Type*} [Countable κ] {Q W : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {R₀ : ℝ → Q ≃ₗᵢ[ℂ] Q} {f : κ → ℝ} {k : κ}

omit [Countable κ] in
/-- If the wave is in tune with the atom, the numbers are simple. -/
theorem tuned {a p q : ℝ} (tune : p - q = f k) (a0 : a ≠ 0) (t : ℝ) : gone f k a p q t = |Real.sin (a * t)| ∧ held f k a p q t = |Real.cos (a * t)| := by
  have e : p - q - f k = 0 := by rw [tune, sub_self]
  have h := gone_is f k a0 p q t
  have s : √(a ^ 2 + (p - q - f k) ^ 2 / 4) = |a| := by rw [e, ← Real.sqrt_sq_eq_abs]; congr 1; ring
  have g : gone f k a p q t = |Real.sin (a * t)| := by
    rw [h.1, s, abs_mul, abs_div, abs_abs, div_self (abs_pos.mpr a0).ne', one_mul]
    rcases abs_choice a with c | c <;> rw [c]
    rw [neg_mul, Real.sin_neg, abs_neg]
  refine ⟨g, (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_⟩
  have o := h.2
  rw [g, sq_abs] at o
  rw [sq_abs]
  linarith [Real.sin_sq_add_cos_sq (a * t)]

/-- **The usual atom.** If there is nothing in the universe except the light and the atom, the levels of the atom are two vectors `up` and `low`, as in `Atomlight`. -/
theorem plain {up low : W} {g : W →L[ℂ] W} {R : ℝ → W ≃ₗᵢ[ℂ] W} {a p q : ℝ} (hu : ‖up‖ = 1) (hl : ‖low‖ = 1) (o : ⟪up, low⟫_ℂ = 0) (g1 : g low = (a : ℂ) • up) (g2 : g up = 0) (g3 : adjoint g up = (a : ℂ) • low) (g4 : adjoint g low = 0) (r1 : ∀ t, R t up = turn (-p * t) • up) (r2 : ∀ t, R t low = turn (-q * t) • low) :
    Atom (toSpanSingleton ℂ up) (toSpanSingleton ℂ low) g a (fun _ => LinearIsometryEquiv.refl ℂ ℂ) R p q where
  up_long x := by rw [toSpanSingleton_apply, norm_smul, hu, mul_one]
  low_long x := by rw [toSpanSingleton_apply, norm_smul, hl, mul_one]
  apart x y := by rw [toSpanSingleton_apply, toSpanSingleton_apply, inner_smul_left, inner_smul_right, o, mul_zero, mul_zero]
  climbs x := by rw [toSpanSingleton_apply, toSpanSingleton_apply, map_smul, g1, smul_comm]
  top x := by rw [toSpanSingleton_apply, map_smul, g2, smul_zero]
  falls x := by rw [toSpanSingleton_apply, toSpanSingleton_apply, map_smul, g3, smul_comm]
  floor x := by rw [toSpanSingleton_apply, map_smul, g4, smul_zero]
  up_free t x := by
    show R t (toSpanSingleton ℂ up x) = _ • toSpanSingleton ℂ up x
    rw [toSpanSingleton_apply, map_smul, r1, smul_comm]
  low_free t x := by
    show R t (toSpanSingleton ℂ low x) = _ • toSpanSingleton ℂ low x
    rw [toSpanSingleton_apply, map_smul, r2, smul_comm]

variable (W) in
/-- **An atom beside this light has a state of its own.** There is an atom with two levels that exchanges quanta with the wave `k`. It starts up beside the light in the state `L`. At some time light and atom are side by side again, up to `ε`. This time is one at which the atom can have done something: `held * gone` is at least `σ`. An outside force would do this for every atom at every time. -/
def Own (f : κ → ℝ) (R₀ : ℝ → Q ≃ₗᵢ[ℂ] Q) (k : κ) (σ ε : ℝ) (L : Field κ Q) : Prop :=
  ∃ (up low : Q →L[ℂ] W) (g : W →L[ℂ] W) (a p q t : ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (L' : Field κ Q) (c : ℂ × ℂ),
    Atom up low g a R₀ R p q ∧ a ≠ 0 ∧ (Evolves (law f R) U fun _ => push hand (fun _ => Waveclocks.beside g) {k}) ∧ σ ≤ held f k a p q t * gone f k a p q t ∧ ‖U t (pair up low L (1, 0)) - pair up low L' c‖ ≤ ε * ‖L‖

theorem Own.sharp {σ ε : ℝ} (σ0 : 0 < σ) {L : Field κ Q} (h : Own W f R₀ k σ ε L) : ∃ w : ℂ, ‖w‖ = 1 ∧ ‖hand (W := Q) k L - w • L‖ ≤ 4 * (ε / σ) * ‖L‖ := by
  obtain ⟨up, low, g, a, p, q, t, R, U, L', c, A, a0, hU, big, near⟩ := h
  have e0 : 0 ≤ ε * ‖L‖ := (norm_nonneg _).trans near
  obtain ⟨w, w1, -, hw⟩ := own_state A a0 hU (σ0.trans_le big) near
  refine ⟨w, w1, hw.trans ?_⟩
  have := div_le_div_of_nonneg_left e0 σ0 big
  calc _ ≤ 4 * (ε * ‖L‖ / σ) := mul_le_mul_of_nonneg_left this (by norm_num)
    _ = _ := by ring

theorem own_all {J : Type*} [Fintype J] {s : Finset κ} {σ ε : ℝ} (σ0 : 0 < σ) {χ : J → Field κ Q} (sum : ∑ j, ‖χ j‖ ^ 2 ≤ 1) (own : ∀ j, ∀ k ∈ s, Own W f R₀ k σ ε (χ j)) :
    ∃ w : J → κ → ℂ, (∀ j k, ‖w j k‖ = 1) ∧ ∀ k ∈ s, ∑ j, ‖hand (W := Q) k (χ j) - w j k • χ j‖ ^ 2 ≤ (4 * (ε / σ)) ^ 2 := by
  have h : ∀ j k, ∃ w : ℂ, ‖w‖ = 1 ∧ (k ∈ s → ‖hand (W := Q) k (χ j) - w • χ j‖ ≤ 4 * (ε / σ) * ‖χ j‖) := fun j k => by
    by_cases hk : k ∈ s
    · obtain ⟨w, w1, hw⟩ := (own j k hk).sharp σ0
      exact ⟨w, w1, fun _ => hw⟩
    · exact ⟨1, norm_one, fun h => absurd h hk⟩
  choose w w1 hw using h
  refine ⟨w, w1, fun k hk => ?_⟩
  calc _ ≤ ∑ j, (4 * (ε / σ)) ^ 2 * ‖χ j‖ ^ 2 := Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (hw j k hk) 2).trans_eq (mul_pow _ _ _)
    _ = (4 * (ε / σ)) ^ 2 * ∑ j, ‖χ j‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) sum

/-- **There is only one division into outside forces.** A state is divided into parts in two ways, `χ` and `χ'`. In each part, and for each wave of `s`, an atom beside the light keeps a state of its own up to `ε`, as it does under an outside force. Then in each part of both divisions the hands of these waves point at numbers `w` and `w'` of length one. If both divisions show the same, up to `η`, when the quanta `p` are taken out and compared with the quanta `q`, then the average of `w ^ p * conj (w ^ q)` is the same in both, up to `8 ε / σ` for each quantum and `η`. -/
theorem two_divisions {J J' : Type*} [Fintype J] [Fintype J'] {s : Finset κ} {σ ε : ℝ} (σ0 : 0 < σ) (e0 : 0 ≤ ε) {χ : J → Field κ Q} {χ' : J' → Field κ Q} (sum : ∑ j, ‖χ j‖ ^ 2 ≤ 1) (sum' : ∑ j, ‖χ' j‖ ^ 2 ≤ 1) (own : ∀ j, ∀ k ∈ s, Own W f R₀ k σ ε (χ j)) (own' : ∀ j, ∀ k ∈ s, Own W f R₀ k σ ε (χ' j)) :
    ∃ (w : J → κ → ℂ) (w' : J' → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ (∀ j k, ‖w' j k‖ = 1) ∧
      (∀ k ∈ s, ∑ j, ‖hand (W := Q) k (χ j) - w j k • χ j‖ ^ 2 ≤ (4 * (ε / σ)) ^ 2) ∧ (∀ k ∈ s, ∑ j, ‖hand (W := Q) k (χ' j) - w' j k • χ' j‖ ^ 2 ≤ (4 * (ε / σ)) ^ 2) ∧
      ∀ (p q : κ →₀ ℕ) (η : ℝ), (∀ k, p k ≠ 0 → k ∈ s) → (∀ k, q k ≠ 0 → k ∈ s) → ‖∑ j, ⟪take q (χ j), take p (χ j)⟫_ℂ - ∑ j, ⟪take q (χ' j), take p (χ' j)⟫_ℂ‖ ≤ η →
        ‖∑ j, (‖χ j‖ ^ 2 : ℝ) * (conj (places (w j) q) * places (w j) p) - ∑ j, (‖χ' j‖ ^ 2 : ℝ) * (conj (places (w' j) q) * places (w' j) p)‖ ≤ (amount q + amount p) * (8 * (ε / σ)) + η := by
  obtain ⟨w, w1, hw⟩ := own_all σ0 sum own
  obtain ⟨w', w1', hw'⟩ := own_all σ0 sum' own'
  have y0 : 0 ≤ 4 * (ε / σ) := by positivity
  refine ⟨w, w', w1, w1', hw, hw', fun p q η hp hq alike => (one_division sum sum' (fun j k => (w1 j k).le) (fun j k => (w1' j k).le) y0 y0 hw hw' hp hq alike).trans_eq ?_⟩
  ring

end both

end partH

section partJ
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap
open Stored Waveclocks Travels Anyroom MeasureTheory Atomlight
open Counters (hand_less)

attribute [local irreducible] Waveclocks.take Waveclocks.hand

section model
variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- One level of an atom with two levels, beside everything else. -/
noncomputable def level (b : Bool) : Q →L[ℂ] Store Bool Q :=
  LinearMap.mkContinuous
    { toFun := fun x => only b x
      map_add' := fun x y => same fun c => by rw [at_add, only_at, only_at, only_at]; split <;> simp
      map_smul' := fun z x => same fun c => by rw [RingHom.id_apply, at_smul, only_at, only_at]; split <;> simp } 1 fun x => by
    rw [one_mul]
    show ‖only b x‖ ≤ ‖x‖
    have e : ⟪only b x, only b x⟫_ℂ = ⟪x, x⟫_ℂ := by rw [only_inner, only_at, if_pos rfl]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    have e' : ‖only b x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast e
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e').le

theorem level_inner (b : Bool) (x : Q) (v : Store Bool Q) : ⟪level b x, v⟫_ℂ = ⟪x, v b⟫_ℂ := only_inner b x v

theorem level_at (b c : Bool) (x : Q) : level b x c = if c = b then x else 0 := only_at b x c

theorem level_look (b : Bool) (v : Store Bool Q) : adjoint (level b) v = v b := ext_inner_left ℂ fun x => by rw [adjoint_inner_right, level_inner]

theorem level_long (b : Bool) (x : Q) : ‖level b x‖ = ‖x‖ := by
  have e : ⟪level b x, level b x⟫_ℂ = ⟪x, x⟫_ℂ := by rw [level_inner, level_at, if_pos rfl]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
  have e' : ‖level b x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e'

/-- The step from the lower level to the upper one, with the strength `a`. -/
noncomputable def step (a : ℝ) : Store Bool Q →L[ℂ] Store Bool Q := (a : ℂ) • (level true ∘L adjoint (level false))

theorem step_is (a : ℝ) (v : Store Bool Q) : step a v = (a : ℂ) • level true (v false) := by
  show (a : ℂ) • level true (adjoint (level false) v) = _
  rw [level_look]

theorem step_back (a : ℝ) (v : Store Bool Q) : adjoint (step a) v = (a : ℂ) • level false (v true) := by
  refine ext_inner_left ℂ fun u => ?_
  rw [adjoint_inner_right, step_is, inner_smul_left, inner_smul_right, level_inner, Complex.conj_ofReal]
  congr 1
  rw [← inner_conj_symm u, level_inner, inner_conj_symm]

/-- The law of the atom without light. The upper level has the energy `e`, the lower one has none, and the rest follows its own law. -/
noncomputable def alone (e : ℝ) (R₀ : ℝ → Q ≃ₗᵢ[ℂ] Q) (t : ℝ) : Store Bool Q ≃ₗᵢ[ℂ] Store Bool Q := swing (fun b => turn (-(if b then e else 0) * t)) (fun _ => turn_norm _) (R₀ t)

theorem alone_level (e : ℝ) (R₀ : ℝ → Q ≃ₗᵢ[ℂ] Q) (t : ℝ) (b : Bool) (x : Q) : alone e R₀ t (level b x) = turn (-(if b then e else 0) * t) • level b (R₀ t x) :=
  same fun c => by
    rw [alone, swing_at, at_smul, level_at, level_at]
    by_cases h : c = b
    · subst h; simp only [if_true]
    · simp only [if_neg h, map_zero, smul_zero]

theorem model_atom (a e : ℝ) (R₀ : ℝ → Q ≃ₗᵢ[ℂ] Q) : Atom (level true) (level false) (step a) a R₀ (alone e R₀) e 0 where
  up_long := level_long true
  low_long := level_long false
  apart x y := by rw [level_inner, level_at, if_neg (by decide), inner_zero_right]
  climbs x := by rw [step_is, level_at, if_pos rfl]
  top x := by rw [step_is, level_at, if_neg (by decide), map_zero, smul_zero]
  falls x := by rw [step_back, level_at, if_pos rfl]
  floor x := by rw [step_back, level_at, if_neg (by decide), map_zero, smul_zero]
  up_free t x := by rw [alone_level, if_pos rfl]
  low_free t x := by rw [alone_level]; simp

theorem model_takes (a e : ℝ) (R₀ : ℝ → Q ≃ₗᵢ[ℂ] Q) (t : ℝ) (v : Store Bool Q) : step a (alone e R₀ t v) = turn (e * t) • alone e R₀ t (step a v) := by
  have z : (alone e R₀ t v) false = R₀ t (v false) := by rw [alone, swing_at]; simp [turn]
  have o : turn (e * t) * turn (-e * t) = 1 := by rw [mul_comm, neg_mul]; exact turn_one _
  rw [step_is, step_is, map_smul, alone_level, z, if_pos rfl, smul_comm (turn (e * t)), smul_smul (turn (e * t)), o, one_smul]

/-- **Light with a sharp wave does act like this.** Let the reversed hand of the wave `k` be sharp in the state `L`, up to `y`. Then there is an atom with two levels, in tune with the wave, that keeps a state of its own beside this light up to `3 y`, at a time at which `held * gone` is one half. So the condition `Own` and a sharp hand say the same, up to a fixed factor in the error. -/
theorem sharp_own {f : κ → ℝ} {k : κ} (R₀ : ℝ → Q ≃ₗᵢ[ℂ] Q) {L : Field κ Q} {w : ℂ} (w1 : ‖w‖ = 1) {y : ℝ} (sharp : ‖adjoint (hand (W := Q) k) L - conj w • L‖ ≤ y * ‖L‖) : Own (Store Bool Q) f R₀ k (1 / 2) (3 * y) L := by
  have A := model_atom 1 (f k) R₀
  have tk : ∀ j ∈ ({k} : Finset κ), ∀ t x, step (Q := Q) 1 (alone (f k) R₀ t x) = turn (f j * t) • alone (f k) R₀ t (step 1 x) := fun j hj t x => by
    rw [Finset.mem_singleton.mp hj]; exact model_takes 1 (f k) R₀ t x
  have hU := law_whole (f := f) (fun _ : κ => step (Q := Q) 1) {k} tk
  have hM := law_matter (f := f) (fun _ : κ => step (Q := Q) 1) {k} tk (fun _ => w)
  obtain ⟨n, m, hm⟩ := waves_do A one_ne_zero hU w1 sharp hM (Real.pi / 4) (c := (1, 0)) (by simp)
  rw [hm] at n
  refine ⟨level true, level false, step 1, 1, f k, 0, Real.pi / 4, alone (f k) R₀, _, law f R₀ (Real.pi / 4) L, m, A, one_ne_zero, hU, ?_, n.trans_eq (by ring)⟩
  obtain ⟨g, h⟩ := tuned (f := f) (k := k) (a := 1) (p := f k) (q := 0) (sub_zero _) one_ne_zero (Real.pi / 4)
  rw [g, h, one_mul, Real.sin_pi_div_four, Real.cos_pi_div_four, ← abs_mul]
  have s := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have e : √2 / 2 * (√2 / 2) = 1 / 2 := by linear_combination s / 4
  rw [e, abs_of_pos (by norm_num)]

end model

end partJ

section partI
open scoped InnerProductSpace ComplexConjugate
open OneTime Inlight ContinuousLinearMap
open Stored Waveclocks Travels Anyroom MeasureTheory Atomlight
open Counters (hand_less)

attribute [local irreducible] Waveclocks.take Waveclocks.hand

open Truecounts (strong strong_at strong_small strong_ticks root)

section strength
variable {κ : Type*} [Countable κ] {Q W : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {up low : Q →L[ℂ] W} {g : W →L[ℂ] W} {a p q : ℝ} {R₀ : ℝ → Q ≃ₗᵢ[ℂ] Q} {R : ℝ → W ≃ₗᵢ[ℂ] W} {f : κ → ℝ} {k : κ} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W}

omit [Countable κ] [CompleteSpace Q] [CompleteSpace W] in
theorem with_only (A : Q →L[ℂ] W) (n : κ →₀ ℕ) (x : Q) : with_ (κ := κ) A (only n x) = only n (A x) := by
  classical
  refine same fun m => ?_
  rw [with_at, only_at, only_at]
  split <;> simp

omit [Countable κ] in
theorem with_star (A : Q →L[ℂ] W) : adjoint (with_ (κ := κ) A) = with_ (adjoint A) := by
  refine ContinuousLinearMap.ext fun x => same fun n => ext_inner_left ℂ fun v => ?_
  rw [with_at, adjoint_inner_right, ← only_inner, adjoint_inner_right, with_only, only_inner]

theorem with_strong (A : Q →L[ℂ] W) (M : ℕ) (x : Field κ Q) : strong k M (with_ A x) = with_ A (strong k M x) :=
  same fun n => by rw [strong_at, with_at, with_at, strong_at, map_smul]

theorem with_strong_back (A : Q →L[ℂ] W) (M : ℕ) (x : Field κ Q) : adjoint (strong (W := W) k M) (with_ A x) = with_ A (adjoint (strong (W := Q) k M) x) := by
  refine ext_inner_left ℂ fun y => ?_
  have e : with_ (κ := κ) A = adjoint (with_ (adjoint A)) := by rw [with_star, adjoint_adjoint]
  rw [adjoint_inner_right, e, adjoint_inner_right, adjoint_inner_right, adjoint_inner_right, with_strong]

theorem Atom.strong_beside (h : Atom up low g a R₀ R p q) (f : κ → ℝ) (k : κ) (M : ℕ) : Beside (with_ (κ := κ) up) (with_ low) (strong (W := Q) k M) (push (fun _ => strong k M) (fun _ => Waveclocks.beside g) {k}) a (law f R₀) (law f R) p q (f k) where
  up_long := with_long h.up_long
  low_long := with_long h.low_long
  apart := with_apart h.apart
  falls x := by
    have e1 : g ∘L up = 0 := ContinuousLinearMap.ext h.top
    have e2 : adjoint g ∘L up = (a : ℂ) • low := ContinuousLinearMap.ext h.falls
    rw [push_single _ _ _ (beside_star g), with_strong, beside_with, beside_with, e1, e2, with_nothing, zero_add, with_smul, map_smul, with_strong_back]
  climbs x := by
    have e1 : g ∘L low = (a : ℂ) • up := ContinuousLinearMap.ext h.climbs
    have e2 : adjoint g ∘L low = 0 := ContinuousLinearMap.ext h.floor
    rw [push_single _ _ _ (beside_star g), with_strong, beside_with, beside_with, e1, e2, with_nothing, map_zero, add_zero, with_smul]
  up_free := with_law h.up_free
  low_free := with_law h.low_free
  ticks := strong_ticks R₀ k M

/-- **The same with the true strength.** Here the atom takes a quantum out of the wave with a strength that grows like the root of the number of quanta, up to `M` quanta. The number `a` is the strength for `M` quanta. Let the atom start low, and let light and atom be side by side at one time `t`, up to `ε`. Then the state of the light is nearly an eigenvector of the operator `strong k M`. The error is `ε / (a t)`, and a second part that goes to zero with `t`. -/
theorem true_waves (h : Atom up low g a R₀ R p q) (a0 : a ≠ 0) {M : ℕ} (hU : Evolves (law f R) U fun _ => push (fun _ => strong k M) (fun _ => Waveclocks.beside g) {k}) {L : Field κ Q} {t ε : ℝ} (t0 : 0 < t) {c : ℂ × ℂ} (near : ‖U t (pair up low L (0, 1)) - pair up low (law f R₀ t L) c‖ ≤ ε) :
    ∃ w : ℂ, ‖strong k M L - w • L‖ ≤ ε / (|a| * t) + (|p - q - f k| * t + a ^ 2 * t ^ 2) * ‖L‖ := by
  have near' : ‖U t (with_ low L) - (c.1 • with_ up (law f R₀ t L) + c.2 • with_ low (law f R₀ t L))‖ ≤ ε := by
    rw [← pair_low (up := up)]; exact near
  have small : ‖strong (W := Q) k M‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact strong_small k M v
  exact (h.strong_beside f k M).any_strength (c := c.1) (d := c.2) small hU a0 t0 near'

omit [Countable κ] in
theorem entry_small (v : Field κ W) (n : κ →₀ ℕ) : ‖v n‖ ≤ ‖v‖ := by
  classical
  have o : ‖only (X := κ →₀ ℕ) n (v n)‖ = ‖v n‖ := by
    have : ⟪only n (v n), only n (v n)⟫_ℂ = ⟪v n, v n⟫_ℂ := by rw [only_inner, only_at, if_pos rfl]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have e' : ‖only n (v n)‖ ^ 2 = ‖v n‖ ^ 2 := by exact_mod_cast this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e'
  by_cases z : ‖v n‖ = 0
  · rw [z]; exact norm_nonneg _
  have pos : 0 < ‖v n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
  have i := norm_inner_le_norm (𝕜 := ℂ) (only n (v n)) v
  rw [only_inner, o, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at i
  exact le_of_mul_le_mul_left i pos

/-- How much a small error at each step can grow in `m` steps. -/
noncomputable def slack (v : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => √(m.factorial) + v * slack v m

/-- **Such light is a coherent state.** If the state `L` of the light is an eigenvector of `strong k M` up to `δ`, its entries for the numbers of quanta up to `M` are those of a coherent state: `v ^ m / √(m!)` times the entry without quanta, with one number `v`. The pattern `n` says what is in the other waves. The error is `√M * δ * slack`, and `slack` depends only on `m` and on the size of `v`. -/
theorem coherent {M : ℕ} (hM : M ≠ 0) {L : Field κ W} {w : ℂ} {δ : ℝ} (near : ‖strong k M L - w • L‖ ≤ δ) {n : κ →₀ ℕ} (none : n k = 0) (m : ℕ) (few : m ≤ M) :
    ‖(√(m.factorial) : ℂ) • L (n + Finsupp.single k m) - ((√M : ℂ) * w) ^ m • L n‖ ≤ √M * δ * slack ‖(√M : ℂ) * w‖ m := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have r0 : (√M : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr M0).ne'
  set v := (√M : ℂ) * w with hv
  induction m with
  | zero => simp [slack]
  | succ m ih =>
    have i := ih (Nat.le_of_succ_le few)
    have step : ‖(√((m + 1 : ℕ) : ℝ) : ℂ) • L (n + Finsupp.single k (m + 1)) - v • L (n + Finsupp.single k m)‖ ≤ √M * δ := by
      have e := (entry_small (strong k M L - w • L) (n + Finsupp.single k m)).trans near
      have nk : (n + Finsupp.single k m) k + 1 = m + 1 := by simp [none]
      rw [Truecounts.at_sub, strong_at, at_smul, nk, add_assoc, ← Finsupp.single_add, root, min_eq_left few, Real.sqrt_div (Nat.cast_nonneg _)] at e
      have x : (√((m + 1 : ℕ) : ℝ) : ℂ) • L (n + Finsupp.single k (m + 1)) - v • L (n + Finsupp.single k m) = (√M : ℂ) • (((√((m + 1 : ℕ) : ℝ) / √M : ℝ) : ℂ) • L (n + Finsupp.single k (m + 1)) - w • L (n + Finsupp.single k m)) := by
        rw [smul_sub, smul_smul, smul_smul, Complex.ofReal_div, mul_div_cancel₀ _ r0]
      rw [x, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)
    have x : (√((m + 1).factorial) : ℂ) • L (n + Finsupp.single k (m + 1)) - v ^ (m + 1) • L n = (√(m.factorial) : ℂ) • ((√((m + 1 : ℕ) : ℝ) : ℂ) • L (n + Finsupp.single k (m + 1)) - v • L (n + Finsupp.single k m)) + v • ((√(m.factorial) : ℂ) • L (n + Finsupp.single k m) - v ^ m • L n) := by
      have f1 : √((m + 1).factorial : ℝ) = √(m.factorial) * √((m + 1 : ℕ) : ℝ) := by rw [← Real.sqrt_mul (Nat.cast_nonneg _), Nat.factorial_succ]; push_cast; congr 1; ring
      rw [f1, Complex.ofReal_mul, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, pow_succ', mul_comm v (√(m.factorial) : ℂ)]
      abel
    rw [x]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), slack]
    have a := mul_le_mul_of_nonneg_left step (Real.sqrt_nonneg (m.factorial : ℝ))
    have b := mul_le_mul_of_nonneg_left i (norm_nonneg v)
    linarith

end strength

end partI

#print axioms path
#print axioms pace_pos
#print axioms pace_sq
#print axioms stay_zero
#print axioms cross_zero
#print axioms pace_neg
#print axioms cross_moves
#print axioms stay_moves
#print axioms all_there
#print axioms cross_norm
#print axioms back_eq
#print axioms turn_one
#print axioms Beside.length
#print axioms Beside.back_ticks
#print axioms Beside.climbs_seen
#print axioms Beside.falls_seen
#print axioms Beside.from_up
#print axioms Beside.from_low
#print axioms Driven.climbs_seen
#print axioms Driven.falls_seen
#print axioms unit_mul
#print axioms driven_moves
#print axioms unit_near
#print axioms crossed
#print axioms angle
#print axioms side_by_side
#print axioms put_long
#print axioms put_take_one
#print axioms empty_small
#print axioms seldom_empty
#print axioms taken_near
#print axioms Beside.free_pair
#print axioms Beside.far_up
#print axioms cross_even
#print axioms stay_even
#print axioms Beside.force_sharp
#print axioms Beside.force_low
#print axioms Beside.own_sharp
#print axioms Beside.sharp_force
#print axioms Beside.tied
#print axioms Beside.tied_same
#print axioms with_at
#print axioms with_hand
#print axioms with_back
#print axioms beside_with
#print axioms with_long
#print axioms with_apart
#print axioms with_smul
#print axioms with_nothing
#print axioms with_law
#print axioms hand_ticks
#print axioms Atom.beside
#print axioms Atom.driven
#print axioms pair_up
#print axioms pair_low
#print axioms gone_is
#print axioms only_waves
#print axioms from_below
#print axioms own_state
#print axioms waves_do
#print axioms once_always
#print axioms still_nowhere
#print axioms still_light_entangles
#print axioms means
#print axioms amount_nonneg
#print axioms places_add
#print axioms places_small
#print axioms take_none
#print axioms take_below
#print axioms many
#print axioms told
#print axioms one_division
#print axioms one_division_all
#print axioms take_law
#print axioms still_apart
#print axioms no_beginning
#print axioms skips
#print axioms alike_after
#print axioms there_is_one
#print axioms turn_near
#print axioms not_far
#print axioms look_small
#print axioms look_same
#print axioms Beside.early
#print axioms Beside.any_strength
#print axioms tuned
#print axioms plain
#print axioms Own.sharp
#print axioms own_all
#print axioms two_divisions
#print axioms level_inner
#print axioms level_at
#print axioms level_look
#print axioms level_long
#print axioms step_is
#print axioms step_back
#print axioms alone_level
#print axioms model_atom
#print axioms model_takes
#print axioms sharp_own
#print axioms with_only
#print axioms with_star
#print axioms with_strong
#print axioms with_strong_back
#print axioms Atom.strong_beside
#print axioms true_waves
#print axioms entry_small
#print axioms coherent
end Onlywaves
