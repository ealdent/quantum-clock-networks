import ClockFlow.FluxWitness

/-! A pair of energy-invariant binary observables measures the
triangle sum and gives a negative-partial-transpose witness. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
variable {W : Double Three} {A : Edge Three}

theorem phases_v : Phases v := vun

theorem phases_conj : Phases (bar v) := by
  intro i
  simpa [bar,mul_comm] using vun i

theorem two_swaps (W : Double Three) :
    testValue W (bar v) - testValue W v = 9 * flux (exchange W) P Q := by
  simp only [testValue,Fintype.sum_prod_type,flux,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [base_angle]
  simp [Prod.swap_prod_mk,exchange,bar,Complex.mul_re,Complex.mul_im]
  ring

theorem two_readings (h : W.IsHermitian) (f : Fits W A) (s : Skew A) :
    (trace (W * swivel (bar v))).re - (trace (W * swivel v)).re =
    Real.sqrt 3 * curl A 0 1 2 := by
  rw [measured,measured,two_swaps,extract h f base_pair,base_flux s,current]
  ring

theorem ppt_bound (h : W.PosSemidef) (unit : W.trace = 1)
    (ppt : (transposeB W).PosSemidef) (f : Fits W A) (s : Skew A) :
    Real.sqrt 3 * |curl A 0 1 2| ≤ 1 := by
  have e := two_readings h.isHermitian f s
  rw [measured,measured] at e
  rw [← abs_of_nonneg (Real.sqrt_nonneg 3),← abs_mul,← e,abs_le]
  have a := test_upper h unit phases_v
  have b := test_upper h unit phases_conj
  have c := test_lower ppt v
  have d := test_lower ppt (bar v)
  constructor <;> linarith

theorem forced_entanglement (h : Coupling Example.p W) (f : Fits W Example.A) :
    ¬ (transposeB W).PosSemidef ∧ ¬ Separable W := by
  have n : ¬ (transposeB W).PosSemidef := by
    intro q
    have b := ppt_bound h.pos (h.normal Example.norm) q f (area_skew _ _)
    rw [Example.oriented,abs_one,mul_one] at b
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  exact ⟨n,fun w => n w.ppt⟩

end ClockFlow.Flux.Record
