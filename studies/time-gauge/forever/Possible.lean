import Covers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/- **The assumptions can hold together.** Take any space with infinitely many pairs of levels that do not
   disturb each other, and any matter. This file gives every pair an explicit energy that is zero until
   the pair comes in and then turns its state. The number of pairs that have come in is the
   volume times a constant. So the sum of 1/volume over the entries has no bound. -/
namespace Possible
open Filter Topology Complex Bracket Comoving Pairs Throng Onward Holding Sums Settles Shares ContinuousLinearMap

section curves
/-- How strong a wave is after it has come in at t = 1. -/
noncomputable def χ (t : ℝ) : ℝ := (1 - 1 / max t 1) ^ 2
/-- The angle by which it has been turned. -/
noncomputable def Ψ (t : ℝ) : ℝ := Real.log (max t 1) + 2 / max t 1 - 1 / (2 * max t 1 ^ 2)

/-- If a curve is level at t = 1, it can be joined there to a constant. -/
theorem joined {f f' : ℝ → ℝ} (d : ∀ t, 1 ≤ t → HasDerivAt f (f' t) t) (l : f' 1 = 0) (t : ℝ) : HasDerivAt (fun t => f (max t 1)) (f' (max t 1)) t := by
  rcases lt_trichotomy t 1 with h | h | h
  · rw [max_eq_right h.le, l]
    refine (hasDerivAt_const t (f 1)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with u hu
    rw [max_eq_right (le_of_lt hu)]
  · subst h
    rw [max_self, l]
    have a1 : HasDerivWithinAt (fun t => f (max t 1)) 0 (Set.Iic 1) 1 := (hasDerivWithinAt_const (1 : ℝ) _ (f 1)).congr (fun u hu => by rw [max_eq_right hu]) (by rw [max_self])
    have a2 : HasDerivWithinAt (fun t => f (max t 1)) 0 (Set.Ici 1) 1 := by
      have := (d 1 le_rfl).hasDerivWithinAt (s := Set.Ici 1); rw [l] at this
      exact this.congr (fun u hu => by rw [max_eq_left hu]) (by rw [max_self])
    have := a1.union a2
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [max_eq_left h.le]
    refine (d t h.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with u hu
    rw [max_eq_left (le_of_lt hu)]

theorem Ψ_rate (t : ℝ) : HasDerivAt Ψ (χ t / max t 1) t := by
  have h := joined (f := fun t => Real.log t + 2 / t - 1 / (2 * t ^ 2)) (f' := fun t => (1 - 1 / t) ^ 2 / t) (fun t ht => by
    have p : t ≠ 0 := by linarith
    have h1 := Real.hasDerivAt_log p
    have h2 := (hasDerivAt_inv p).const_mul 2
    have h3 := (((hasDerivAt_pow 2 t).const_mul 2)).fun_inv (by positivity)
    simp only [div_eq_mul_inv, one_mul]
    refine ((h1.add h2).sub h3).congr_deriv ?_
    field_simp; ring) (by norm_num) t
  exact h

theorem χ_rate (t : ℝ) : HasDerivAt χ (2 * (1 - 1 / max t 1) / max t 1 ^ 2) t := by
  have h := joined (f := fun t => (1 - 1 / t) ^ 2) (f' := fun t => 2 * (1 - 1 / t) / t ^ 2) (fun t ht => by
    have p : t ≠ 0 := by linarith
    have h1 := ((hasDerivAt_inv p).const_sub 1).fun_pow 2
    simp only [one_div]
    refine h1.congr_deriv ?_
    norm_num; field_simp) (by norm_num) t
  exact h

theorem χ_le (t : ℝ) : 0 ≤ χ t ∧ χ t ≤ 1 := by
  have m : 1 ≤ max t 1 := le_max_right _ _
  have p : 0 < max t 1 := by linarith
  have a : 1 / max t 1 ≤ 1 := by rw [div_le_one p]; exact m
  have b : 0 ≤ 1 / max t 1 := by positivity
  unfold χ
  constructor
  · positivity
  · nlinarith

theorem χ_off {t : ℝ} (h : t ≤ 1) : χ t = 0 := by unfold χ; rw [max_eq_right h]; norm_num

/-- The change of the strength, on a logarithmic scale. -/
theorem slope_le (t : ℝ) : |t * (2 * (1 - 1 / max t 1) / max t 1 ^ 2)| ≤ 1 / 2 ∧ (t ≤ 1 → 2 * (1 - 1 / max t 1) / max t 1 ^ 2 = 0) := by
  constructor
  · rcases le_total t 1 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]
      have p : 0 < t := by linarith
      have a : 1 / t ≤ 1 := by rw [div_le_one p]; exact h
      have b : 0 < 1 / t := by positivity
      have e : t * (2 * (1 - 1 / t) / t ^ 2) = 2 * (1 - 1 / t) * (1 / t) := by field_simp
      rw [e, abs_of_nonneg (by have : 0 ≤ 1 - 1 / t := by linarith
                               positivity)]
      nlinarith [sq_nonneg (1 / t - 1 / 2)]
  · intro h; rw [max_eq_right h]; norm_num
end curves

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The three directions of a pair of levels. -/
noncomputable def X (d : F →L[ℂ] F) : F →L[ℂ] F := d + star d
noncomputable def P (d : F →L[ℂ] F) : F →L[ℂ] F := d - star d
noncomputable def Z (d : F →L[ℂ] F) : F →L[ℂ] F := d * star d - star d * d

/-- The pair, turned about its first direction by the angle φ. -/
noncomputable def turned (d : F →L[ℂ] F) (φ : ℝ) : F →L[ℂ] F := (1 / 2 : ℂ) • (X d + ((Real.cos φ : ℝ) : ℂ) • P d + (I * ((Real.sin φ : ℝ) : ℂ)) • Z d)

section algebra
variable {d : F →L[ℂ] F} (z : d * d = 0) (o : star d * d + d * star d = 1)
include z o

omit o in
theorem z' : star d * star d = 0 := by rw [← star_mul, z, star_zero]
theorem dsd : d * star d * d = d := by
  calc _ = (star d * d + d * star d) * d - star d * (d * d) := by noncomm_ring
    _ = d := by rw [o, z]; simp
theorem sds : star d * d * star d = star d := by
  calc _ = (star d * d + d * star d) * star d - d * (star d * star d) := by noncomm_ring
    _ = star d := by rw [o, z' z]; simp

theorem XX : X d * X d = 1 := by
  calc _ = d * d + star d * star d + (star d * d + d * star d) := by unfold X; noncomm_ring
    _ = 1 := by rw [z, z' z, o]; simp
theorem PP : P d * P d = -1 := by
  calc _ = d * d + star d * star d - (star d * d + d * star d) := by unfold P; noncomm_ring
    _ = -1 := by rw [z, z' z, o]; simp
theorem ZZ : Z d * Z d = 1 := by
  calc _ = (d * star d * d) * star d + (star d * d * star d) * d - d * (star d * star d) * d - star d * (d * d) * star d := by unfold Z; noncomm_ring
    _ = 1 := by rw [dsd z o, sds z o, z, z' z]; simp only [mul_zero, zero_mul, sub_zero]; rw [add_comm]; exact o
theorem ZX : Z d * X d = P d ∧ X d * Z d = -P d := by
  constructor
  · calc _ = d * star d * d - star d * (d * d) + (d * (star d * star d) - star d * d * star d) := by unfold Z X; noncomm_ring
      _ = P d := by rw [dsd z o, sds z o, z, z' z]; unfold P; simp only [mul_zero, sub_zero, zero_sub]; abel
  · calc _ = (d * d) * star d - d * star d * d + (star d * d * star d - (star d * star d) * d) := by unfold Z X; noncomm_ring
      _ = -P d := by rw [dsd z o, sds z o, z, z' z]; unfold P; simp only [zero_mul, sub_zero, zero_sub]; abel
omit o in
theorem PX : P d * X d = Z d ∧ X d * P d = -Z d := by
  constructor
  · calc _ = d * d - star d * star d + (d * star d - star d * d) := by unfold P X; noncomm_ring
      _ = Z d := by rw [z, z' z]; unfold Z; simp
  · calc _ = d * d - star d * star d - (d * star d - star d * d) := by unfold P X; noncomm_ring
      _ = -Z d := by rw [z, z' z]; unfold Z; simp
theorem PZ : P d * Z d = -X d ∧ Z d * P d = X d := by
  constructor
  · calc _ = (d * d) * star d - d * star d * d - (star d * d * star d - (star d * star d) * d) := by unfold P Z; noncomm_ring
      _ = -X d := by rw [dsd z o, sds z o, z, z' z]; unfold X; simp only [zero_mul, sub_zero, zero_sub]; abel
  · calc _ = d * star d * d - star d * (d * d) - (d * (star d * star d) - star d * d * star d) := by unfold P Z; noncomm_ring
      _ = X d := by rw [dsd z o, sds z o, z, z' z]; unfold X; simp only [mul_zero, sub_zero, zero_sub]; abel

omit z o in
theorem star_turned (φ : ℝ) : star (turned d φ) = (1 / 2 : ℂ) • (X d - (((Real.cos φ : ℝ) : ℂ) • P d + (I * ((Real.sin φ : ℝ) : ℂ)) • Z d)) := by
  have sX : star (X d) = X d := by unfold X; rw [star_add, star_star]; abel
  have sP : star (P d) = -P d := by unfold P; rw [star_sub, star_star]; abel
  have sZ : star (Z d) = Z d := by unfold Z; rw [star_sub, star_mul, star_mul, star_star]
  have c1 : star (1 / 2 : ℂ) = 1 / 2 := by change starRingEnd ℂ _ = _; rw [map_div₀, map_one, map_ofNat]
  have c2 : star ((Real.cos φ : ℝ) : ℂ) = ((Real.cos φ : ℝ) : ℂ) := conj_ofReal _
  have c3 : star (I * ((Real.sin φ : ℝ) : ℂ)) = -(I * ((Real.sin φ : ℝ) : ℂ)) := by change starRingEnd ℂ _ = _; rw [map_mul, conj_I, conj_ofReal]; ring
  unfold turned
  rw [star_smul, star_add, star_add, star_smul, star_smul, sX, sP, sZ, c1, c2, c3]
  module

/-- The second direction after the turn. -/
theorem turn_sq (φ : ℝ) : (((Real.cos φ : ℝ) : ℂ) • P d + (I * ((Real.sin φ : ℝ) : ℂ)) • Z d) * (((Real.cos φ : ℝ) : ℂ) • P d + (I * ((Real.sin φ : ℝ) : ℂ)) • Z d) = -1 := by
  have cs : ((Real.cos φ : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * ((Real.sin φ : ℝ) : ℂ) = 1 := by
    have := Real.cos_sq_add_sin_sq φ
    rw [← ofReal_mul, ← ofReal_mul, ← ofReal_add]; norm_cast; linarith
  simp only [mul_add, add_mul, smul_mul_smul_comm, PP z o, ZZ z o, (PZ z o).1, (PZ z o).2]
  have e : I * ((Real.sin φ : ℝ) : ℂ) * (I * ((Real.sin φ : ℝ) : ℂ)) = -(((Real.sin φ : ℝ) : ℂ) * ((Real.sin φ : ℝ) : ℂ)) := by linear_combination ((Real.sin φ : ℝ) : ℂ) * ((Real.sin φ : ℝ) : ℂ) * I_mul_I
  rw [e]
  calc _ = -((((Real.cos φ : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * ((Real.sin φ : ℝ) : ℂ)) • (1 : F →L[ℂ] F)) := by module
    _ = -1 := by rw [cs, one_smul]

theorem turn_X (φ : ℝ) : X d * (((Real.cos φ : ℝ) : ℂ) • P d + (I * ((Real.sin φ : ℝ) : ℂ)) • Z d) + (((Real.cos φ : ℝ) : ℂ) • P d + (I * ((Real.sin φ : ℝ) : ℂ)) • Z d) * X d = 0 := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, (PX z).1, (PX z).2, (ZX z o).1, (ZX z o).2]
  module

theorem turned_zero (φ : ℝ) : turned d φ * turned d φ = 0 := by
  unfold turned; rw [add_assoc]
  have h1 := turn_sq z o φ
  have h2 := turn_X z o φ
  generalize ((Real.cos φ : ℝ) : ℂ) • P d + (I * ((Real.sin φ : ℝ) : ℂ)) • Z d = Y at h1 h2 ⊢
  rw [smul_mul_smul_comm]
  have : (X d + Y) * (X d + Y) = X d * X d + (X d * Y + Y * X d) + Y * Y := by noncomm_ring
  rw [this, XX z o, h1, h2]; simp

theorem turned_one (φ : ℝ) : star (turned d φ) * turned d φ + turned d φ * star (turned d φ) = 1 := by
  rw [star_turned]; unfold turned; rw [add_assoc (X d)]
  have h1 := turn_sq z o φ
  generalize ((Real.cos φ : ℝ) : ℂ) • P d + (I * ((Real.sin φ : ℝ) : ℂ)) • Z d = Y at h1 ⊢
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add]
  have : (X d - Y) * (X d + Y) + (X d + Y) * (X d - Y) = (2 : ℂ) • (X d * X d) - (2 : ℂ) • (Y * Y) := by rw [two_smul, two_smul]; noncomm_ring
  rw [this, XX z o, h1]; module

omit z o in
theorem turned_X (φ : ℝ) : turned d φ + star (turned d φ) = X d := by rw [star_turned]; unfold turned; module

/-- How the turned pair fails to commute with the direction about which it turns. -/
theorem turned_br (φ : ℝ) : br (turned d φ) (X d) = ((Real.cos φ : ℝ) : ℂ) • Z d + (I * ((Real.sin φ : ℝ) : ℂ)) • P d := by
  unfold br turned
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, (PX z).1, (PX z).2, (ZX z o).1, (ZX z o).2]
  module
end algebra

/-- What commutes with a pair commutes with the turned pair. -/
theorem with_turned {T d : F →L[ℂ] F} (a : Commute T d) (b : Commute T (star d)) (φ : ℝ) : Commute T (turned d φ) ∧ Commute T (star (turned d φ)) ∧ Commute T (X d) := by
  have cX : Commute T (X d) := a.add_right b
  have cP : Commute T (P d) := a.sub_right b
  have cZ : Commute T (Z d) := (a.mul_right b).sub_right (b.mul_right a)
  refine ⟨((cX.add_right (cP.smul_right _)).add_right (cZ.smul_right _)).smul_right _, ?_, cX⟩
  rw [star_turned]
  exact (cX.sub_right ((cP.smul_right _).add_right (cZ.smul_right _))).smul_right _

theorem turned_rate {d : F →L[ℂ] F} (z : d * d = 0) (o : star d * d + d * star d = 1) {φ : ℝ → ℝ} {φ' s : ℝ} (h : HasDerivAt φ φ' s) :
    HasDerivAt (fun s => turned d (φ s)) ((I * (φ' : ℂ) / 2) • br (turned d (φ s)) (X d)) s := by
  have h1 : HasDerivAt (fun s => ((Real.cos (φ s) : ℝ) : ℂ)) ((-Real.sin (φ s) * φ' : ℝ) : ℂ) s := (((Real.hasDerivAt_cos (φ s)).comp s h)).ofReal_comp
  have h2 : HasDerivAt (fun s => ((Real.sin (φ s) : ℝ) : ℂ)) ((Real.cos (φ s) * φ' : ℝ) : ℂ) s := (((Real.hasDerivAt_sin (φ s)).comp s h)).ofReal_comp
  refine ((((h1.smul_const (P d)).const_add (X d)).add ((h2.const_mul I).smul_const (Z d))).const_smul (1 / 2 : ℂ)).congr_deriv ?_
  rw [turned_br z o]
  push_cast
  have : I * ((φ' : ℂ)) / 2 * (I * Complex.sin (φ s)) = -(Complex.sin (φ s) * φ') / 2 := by linear_combination (φ' * Complex.sin (φ s) / 2) * I_mul_I
  rw [smul_add (I * (φ' : ℂ) / 2), smul_smul (I * (φ' : ℂ) / 2) (I * Complex.sin (φ s)), this]
  module

theorem grown {ν s n : ℝ} : HasDerivAt (fun s : ℝ => ν * s ^ 2 / n) (ν * (2 * s) / n) s := by
  simpa using ((hasDerivAt_pow 2 s).const_mul ν).div_const n

theorem strength_rate (e ν n : ℝ) {s : ℝ} (sp : 0 < s) : HasDerivAt (fun s => 2 * e / s ^ 2 * χ (ν * s ^ 2 / n))
    (2 * e / s ^ 2 * (2 / s * (ν * s ^ 2 / n * (2 * (1 - 1 / max (ν * s ^ 2 / n) 1) / max (ν * s ^ 2 / n) 1 ^ 2)) - 2 / s * χ (ν * s ^ 2 / n))) s := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * e / s ^ 2) (-(2 * e / s ^ 2 * (2 / s))) s := by
    have := ((hasDerivAt_pow 2 s).fun_inv (by positivity)).const_mul (2 * e)
    simp only [div_eq_mul_inv]
    refine this.congr_deriv ?_
    field_simp; norm_num; left; ring
  refine (h1.mul ((χ_rate _).comp s (grown (ν := ν) (n := n)))).congr_deriv ?_
  simp only [Function.comp_apply]
  generalize 2 * (1 - 1 / max (ν * s ^ 2 / n) 1) / max (ν * s ^ 2 / n) 1 ^ 2 = c
  generalize χ (ν * s ^ 2 / n) = b
  have : ν * (2 * s) / n = 2 / s * (ν * s ^ 2 / n) := by field_simp
  rw [this]; ring

theorem angle_rate (g k e ν n : ℝ) {s : ℝ} (sp : 0 < s) (n0 : 0 < n) (ν0 : 0 < ν) : HasDerivAt (fun s => g * (k * e * Ψ (ν * s ^ 2 / n))) (g * (k * s) * (2 * e / s ^ 2 * χ (ν * s ^ 2 / n))) s := by
  refine ((((Ψ_rate _).comp s (grown (ν := ν) (n := n))).const_mul (k * e)).const_mul g).congr_deriv ?_
  rcases le_total (ν * s ^ 2 / n) 1 with h | h
  · rw [χ_off h]; ring
  · rw [max_eq_left h]; field_simp

/-- **An explicit sky.** Wave j comes in when ν s² = j + 1, and its energy is then at most 2e/s². -/
noncomputable def sky (d : ℕ → F →L[ℂ] F) (H : F →L[ℂ] F) (k ν e s₀ : ℝ) : Sky F where
  k := k
  ν := ν
  r := 3
  e₁ := 2 * e
  e₂ := 0
  ε₁ := 2 * e * ν
  ε₂ := 0
  s₀ := s₀
  H := H
  d σ j s := turned (d j) (sign σ * (k * e * Ψ (ν * s ^ 2 / (j + 1))))
  δ _ j s := ((2 * e / s ^ 2 * χ (ν * s ^ 2 / (j + 1)) : ℝ) : ℂ)
  δ' _ j s := ((2 * e / s ^ 2 * (2 / s * (ν * s ^ 2 / (j + 1) * (2 * (1 - 1 / max (ν * s ^ 2 / (j + 1)) 1) / max (ν * s ^ 2 / (j + 1)) 1 ^ 2)) - 2 / s * χ (ν * s ^ 2 / (j + 1))) : ℝ) : ℂ)
  z _ _ _ := 0
  z' _ _ _ := 0
  u j s := if ν * s ^ 2 ≤ j + 1 then 0 else 2 * e / s ^ 2
  v _ _ := 0

theorem w_is (d : ℕ → F →L[ℂ] F) (H : F →L[ℂ] F) (k ν e s₀ : ℝ) (σ : Bool) (j : ℕ) (s : ℝ) :
    (sky d H k ν e s₀).w σ j s = ((2 * e / s ^ 2 * χ (ν * s ^ 2 / (j + 1)) : ℝ) : ℂ) • X (d j) := by
  unfold Sky.w sky wave
  simp only [conj_ofReal, ofReal_zero, zero_smul, add_zero]
  rw [← smul_add, turned_X]

theorem motion {d : ℕ → F →L[ℂ] F} (t : Two d) {H : F →L[ℂ] F} (cH : ∀ j, Commute H (d j) ∧ Commute H (star (d j))) {k ν e s₀ : ℝ} (ν0 : 0 < ν) (s0 : 0 < s₀)
    (σ : Bool) (j : ℕ) {s : ℝ} (hs : s₀ ≤ s) : HasDerivWithinAt ((sky d H k ν e s₀).d σ j) ((I * ((sky d H k ν e s₀).pace σ s : ℝ) / 2) • br ((sky d H k ν e s₀).d σ j s) ((sky d H k ν e s₀).Q s)) (Set.Ici s₀) s := by
  have crossX : ∀ i j, i ≠ j → ∀ φ, Commute (turned (d i) φ) (X (d j)) := fun i j ne φ =>
    ((with_turned (t.apart j i ne.symm) (d_star t ne.symm) φ).1.symm).add_right ((with_turned (t.apart' j i ne.symm) (star_star' t ne.symm) φ).1.symm)
  have sp : 0 < s := s0.trans_le hs
  set W := sky d H k ν e s₀ with hW
  have dφ := angle_rate (sign σ) k e ν (j + 1) sp (by positivity) ν0
  refine ((turned_rate (t.zero j) (t.one j) dφ).hasDerivWithinAt).congr_deriv ?_
  -- only its own energy does something to the wave
  have own : br (W.d σ j s) (W.Q s) = br (W.d σ j s) (W.w true j s) := by
    set m := max (W.count s) (j + 1) with hm
    have mem : j ∈ Finset.range m := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _))
    have eK : W.K s = ∑ i ∈ Finset.range m, W.w true i s := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) fun i _ hi => ?_
      have l : ν * s ^ 2 ≤ i := (Nat.le_ceil _).trans (by exact_mod_cast (not_lt.mp fun x => hi (Finset.mem_range.mpr x)))
      rw [hW, w_is, χ_off ((div_le_one (by positivity)).mpr (by linarith)), mul_zero, ofReal_zero, zero_smul]
    set T := ∑ i ∈ (Finset.range m).erase j, W.w true i s + ((1 / (W.k * s) ^ 2 : ℝ) : ℂ) • W.H with hT
    have eQ : W.Q s = W.w true j s + T := by unfold Sky.Q; rw [eK, ← Finset.add_sum_erase _ _ mem, hT, add_assoc]
    have c : Commute (W.d σ j s) T := (Commute.sum_right _ _ _ fun i hi => by
      rw [hW, w_is]; exact (crossX j i (Finset.ne_of_mem_erase hi).symm _).smul_right _).add_right ((with_turned (cH j).1 (cH j).2 _).1.symm.smul_right _)
    rw [eQ]; unfold br; rw [mul_add, add_mul, c.eq]; abel
  rw [own, hW, w_is]
  have e1 : ∀ (c : ℂ) (A B : F →L[ℂ] F), br A (c • B) = c • br A B := fun c A B => by unfold br; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [e1, smul_smul]
  congr 1
  unfold Sky.pace sky
  push_cast; ring

/-- **The assumptions hold** for every pace k, every number ν of waves per volume and every matter H, if the waves are
    weak enough and the start is late enough. -/
theorem holds {d : ℕ → F →L[ℂ] F} (t : Two d) {H : F →L[ℂ] F} (sH : star H = H) (cH : ∀ j, Commute H (d j)) {k ν e s₀ : ℝ} (k0 : 0 < k) (ν0 : 0 < ν) (e0 : 0 ≤ e) (s0 : 0 < s₀)
    (small : 4 * e * ν + 1 / (k * s₀) ^ 2 * ‖H‖ ≤ 1 / 2) : (sky d H k ν e s₀).Holds := by
  have cH' : ∀ j, Commute H (star (d j)) := fun j => by have := (cH j).star_star; rwa [sH] at this
  have on : ∀ (j : ℕ) (s : ℝ), ν * s ^ 2 ≤ j + 1 ↔ ν * s ^ 2 / (j + 1) ≤ 1 := fun j s => (div_le_one (by positivity)).symm
  have total : ∀ m s, s₀ ≤ s → ∑ j ∈ Finset.range m, (if ν * s ^ 2 ≤ j + 1 then 0 else 2 * e / s ^ 2) ≤ 2 * e * ν := fun m s hs => by
    have sp : 0 < s := s0.trans_le hs
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have card : (((Finset.range m).filter fun j : ℕ => ¬ν * s ^ 2 ≤ j + 1).card : ℝ) ≤ ν * s ^ 2 := by
      have sub : (Finset.range m).filter (fun j : ℕ => ¬ν * s ^ 2 ≤ j + 1) ⊆ Finset.range ⌊ν * s ^ 2⌋₊ := fun j hj => by
        have h := (Finset.mem_filter.mp hj).2; push_neg at h
        exact Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_floor (by push_cast; exact h.le)))
      calc _ ≤ ((Finset.range ⌊ν * s ^ 2⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card sub
        _ = (⌊ν * s ^ 2⌋₊ : ℝ) := by rw [Finset.card_range]
        _ ≤ _ := Nat.floor_le (by positivity)
    calc _ ≤ ν * s ^ 2 * (2 * e / s ^ 2) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by field_simp
  have cross : ∀ i j, i ≠ j → ∀ φ φ', Commute (turned (d i) φ) (turned (d j) φ') ∧ Commute (star (turned (d i) φ)) (turned (d j) φ') := fun i j ne φ φ' => by
    have c := with_turned (T := turned (d j) φ') (with_turned (t.apart i j ne) (d_star t ne) φ').1.symm (with_turned (t.apart' i j ne) (star_star' t ne) φ').1.symm φ
    exact ⟨c.1.symm, c.2.1.symm⟩
  refine ⟨s0, k0, ν0, by norm_num [sky], fun σ j => ⟨fun s hs => ?_⟩, fun σ s hs => ⟨fun j => turned_zero (t.zero j) (t.one j) _, fun j => turned_one (t.zero j) (t.one j) _, fun i j ne => ?_, fun i j ne => ?_⟩,
    fun j s hs => ?_, sH, fun σ j s hs => (with_turned (cH j) (cH' j) _).1, fun σ j s hs => ?_, fun σ j s hs => hasDerivWithinAt_const _ _ _, fun σ j s hs => ?_, fun σ j s hs => by simp [sky], fun σ j s hs => ?_, fun σ j s hs => by simp [sky],
    fun j s hs => ?_, fun j s hs => by simp [sky], fun m s hs => total m s hs, fun m s hs => by simp [sky], fun j s hs l => ⟨?_, rfl⟩, ?_⟩
  · exact motion t (fun j => ⟨cH j, cH' j⟩) ν0 s0 σ j hs
  · exact (cross i j ne _ _).1
  · exact (cross i j ne _ _).2
  · rw [w_is, w_is]
  · have sp : 0 < s := s0.trans_le hs
    exact (strength_rate e ν (j + 1) sp).ofReal_comp.hasDerivWithinAt
  · have sp : 0 < s := s0.trans_le hs
    simp only [sky]
    rw [norm_real, Real.norm_eq_abs]
    split_ifs with l
    · rw [χ_off ((on j s).mp l)]; simp
    · obtain ⟨c0, c1⟩ := χ_le (ν * s ^ 2 / (j + 1))
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) c1
  · have sp : 0 < s := s0.trans_le hs
    simp only [sky]
    rw [norm_real, Real.norm_eq_abs]
    split_ifs with l
    · rw [χ_off ((on j s).mp l), (slope_le _).2 ((on j s).mp l)]; simp
    · obtain ⟨c0, c1⟩ := χ_le (ν * s ^ 2 / (j + 1))
      have c2 := (slope_le (ν * s ^ 2 / (j + 1))).1
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * e / s ^ 2), mul_comm (3 / s)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (2 / s), abs_mul (2 / s), abs_of_nonneg (by positivity : 0 ≤ 2 / s), abs_of_nonneg c0]
      calc _ ≤ 2 / s * (1 / 2) + 2 / s * 1 := by gcongr
        _ = _ := by ring
  · have sp : 0 < s := s0.trans_le hs
    simp only [sky]
    split_ifs
    · positivity
    · exact le_rfl
  · simp only [sky]; exact if_pos (by have : ν * s ^ 2 ≤ j := l
                                      linarith)
  · simp only [sky]; linarith

/-- The coupling of this sky. It is small if the waves are weak. -/
theorem coupling_is (d : ℕ → F →L[ℂ] F) (H : F →L[ℂ] F) (k ν e s₀ : ℝ) : coupling (sky d H k ν e s₀) = 8 * (k * e ^ 2 * ν) + 72 * (e * ν) := by
  unfold coupling sky; ring

#print axioms Ψ_rate
#print axioms holds
#print axioms coupling_is
end Possible
