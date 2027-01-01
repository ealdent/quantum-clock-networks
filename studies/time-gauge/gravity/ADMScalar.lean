import ADMVacuum

/-!
# Off-shell rigidity also follows from the zero-constraint test

Use the same smooth torus, now with a spatially varying scalar φ=sin x,
ρ=2, no potential and zero cosmological term. The full momentum and
Hamiltonian constraints are solved by arranging the longitudinal and
transverse momenta separately. No scalar speed condition enters the
solution. It follows from the bracket test.
-/
noncomputable section
namespace ADM.Torus
open TorusSpace Metric
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

def longitudinal : R := constR R 2 + f

theorem longitudinal_positive (x : Point) : 0 < eval x longitudinal := by
  rw [longitudinal, map_add, eval_const, f, sn_eval]
  linarith [Real.neg_one_le_sin (x 0)]

def invLong : R := reciprocal longitudinal fun x => (longitudinal_positive x).ne'

theorem long_inv : longitudinal * invLong = 1 := mul_reciprocal _ _

theorem inv_derivative (i : I) (hi : i ≠ 0) : chart.d i invLong = 0 := by
  have d : chart.d i longitudinal = 0 := by
    simp [longitudinal, d_const, f, d_sn, hi]
  have h := congrArg (chart.d i) long_inv
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, d, mul_zero, add_zero,
    Derivation.map_one_eq_zero] at h
  have h' := congrArg (fun a => a * invLong) h
  change longitudinal * chart.d i invLong * invLong = 0 * invLong at h'
  rw [mul_right_comm, long_inv, one_mul, zero_mul] at h'
  exact h'

def transverse (p : Coupling) : R :=
  constR R (1/4) * invLong *
    (longitudinal * longitudinal + constR R (4 * p.A) + constR R p.B * (c*c))

def wave (p : Coupling) : State R :=
  data longitudinal (transverse p) (transverse p) 0 f (constR R 2)

theorem transverse_derivative (p : Coupling) (i : I) (hi : i ≠ 0) :
    chart.d i (transverse p) = 0 := by
  simp [transverse, Derivation.leibniz, d_const, inv_derivative i hi,
    longitudinal, f, c, d_sn, d_cs, hi]

theorem wave_momentum (p : Coupling) :
    (2 : R) • flat.divP (wave p).P = (wave p).ρ • applyVec flat.b (grad chart (wave p).φ) := by
  have d : chart.d 0 longitudinal = c := by simp [longitudinal, f, c, d_const, d_sn]
  simp only [wave, data, div_block, flat_apply, grad_f, d,
    transverse_derivative p 1 (by decide), transverse_derivative p 2 (by decide),
    map_zero, add_zero]
  rw [constR, map_ofNat]

theorem wave_hamiltonian (p : Coupling) (hl : p.lam = 1/2) (hΛ : p.Λ = 0) :
    flat.energy (wave p) p = 0 := by
  have e : dot (grad chart f) (grad chart f) = c*c := by
    simp [grad_f, dot, Fin.sum_univ_three]
  rw [wave, energy_data, e]
  apply eval_ext
  intro x
  have hi := congrArg (eval x) long_inv
  rw [map_mul, map_one] at hi
  simp only [transverse, eval_half, map_pow, map_mul, map_add, map_sub, map_zero, map_ofNat,
    eval_const, hl, hΛ]
  linear_combination -(eval x longitudinal ^ 2 + 4 * p.A + p.B * eval x c ^ 2)/2 * hi

theorem wave_solution (p : Coupling) (hl : p.lam = 1/2) (hΛ : p.Λ = 0) :
    flat.Constrained (wave p) p cell :=
  flat.constraints_suffice _ p cell (wave_hamiltonian p hl hΛ) (wave_momentum p)

/-- At the Einstein normalization A=B=1 the scalar gradient is timelike
everywhere in the initial data, using the standard unit normal. -/
theorem wave_timelike (p : Coupling) (ha : p.A = 1) (x : Point) :
    eval x (flat.normGrad (wave p)) < eval x (flat.speed (wave p) p) ^ 2 := by
  have e : dot (grad chart f) (grad chart f) = c*c := by
    simp [grad_f, dot, Fin.sum_univ_three]
  rw [normGrad, pair_outer, flat_apply, speed]
  simp only [wave, data, e, show flat.w = 1 from rfl, map_mul, map_one, eval_const, c, cs_eval, ha]
  nlinarith [Real.sin_sq_add_cos_sq (x 0), sq_nonneg (Real.sin (x 0))]

theorem wave_bracket (p : Coupling) (hl : p.lam = 1/2) (hΛ : p.Λ = 0) :
    flat.canonicalBracket (wave p) p cell 1 f = p.A * p.B - 1 := by
  have hs : flat.matterTest (wave p) cell 1 f = 1 := by
    rw [matterTest, show (wave p).φ = f from rfl, show (wave p).ρ = constR R 2 from rfl,
      average_const, w_f, flat_apply, grad_f]
    have e : dot (![c,0,0] : Vec R) ![c,0,0] = c^2 := by simp [dot, Fin.sum_univ_three, pow_two]
    rw [e, show cell.avg (c^2) = _ from avg_sq]
    norm_num
  rw [bracket, hs, (wave_solution p hl hΛ).2, hl]
  ring

/-- Requiring the canonical normal bracket to vanish whenever all
constraints vanish already forces both coefficients, even restricting
the tests to a free scalar, Λ=0, and the indefinite kinetic regime. -/
theorem weak_iff (p : Coupling) (hΛ : p.Λ = 0) (ht : 1/3 < p.lam) :
    Weak p ↔ p.lam = 1/2 ∧ p.A * p.B = 1 := by
  constructor
  · intro h
    obtain ⟨z,_,_,hv,hd,hz,hb⟩ := vacuum_test p hΛ ht
    have hl : p.lam = 1/2 := by
      rw [h flat z hv hd hz] at hb
      linarith
    have hs := h flat (wave p) rfl rfl (wave_solution p hl hΛ) 1 f
    rw [wave_bracket p hl hΛ] at hs
    exact ⟨hl, sub_eq_zero.mp hs⟩
  · rintro ⟨hl,hs⟩ g z _ _ hz N M
    exact g.weak z p cell N M hl hs hz

#print axioms wave_solution
#print axioms wave_timelike
#print axioms wave_bracket
#print axioms weak_iff
end ADM.Torus
