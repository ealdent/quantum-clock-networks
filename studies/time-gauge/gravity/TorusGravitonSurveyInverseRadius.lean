import TorusGravitonSurveyInversePhase

/-! # Recovering the final endpoint and removing the carrier phase -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open scoped Classical Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {p q : Scene}

def diskInput (p : Scene) (j : Tag) : ℂ :=
  (Real.tanh p.1.2.1 : ℂ) * (p.2 ^ multiple j * turn (offset j * lag p.1))

theorem diskInput_norm (hp : ‖p.2‖ = 1) (j : Tag) :
    ‖diskInput p j‖ = |Real.tanh p.1.2.1| := by
  rw [diskInput,norm_mul,norm_mul,norm_pow,hp,one_pow,turn_unit,one_mul,mul_one,
    Complex.norm_real,Real.norm_eq_abs]

theorem diskInput_lt (hp : ‖p.2‖ = 1) (j : Tag) : ‖diskInput p j‖ < 1 :=
  (diskInput_norm hp j).trans_lt (abs_tanh _)

theorem diskInput_zero (p : Scene) : diskInput p 0 = (Real.tanh p.1.2.1:ℂ)*p.2 := by
  rw [diskInput,show multiple 0 = 1 by rfl,show offset 0 = 0 by rfl,
    zero_mul,turn_zero,mul_one,pow_one]

theorem diskInput_five (p : Scene) : diskInput p 5 = diskInput p 0 * p.2 := by
  rw [diskInput_zero,diskInput,show multiple 5 = 2 by rfl,show offset 5 = 0 by rfl,
    zero_mul,turn_zero,mul_one,sq,mul_assoc]

theorem diskInput_step (p : Scene) {j : Tag} (hj : multiple j = 1) :
    diskInput p j = diskInput p 0 * turn (offset j * lag p.1) := by
  rw [diskInput_zero,diskInput,hj,pow_one,mul_assoc]

theorem diskInput_ne (hp : ‖p.2‖ = 1) (hx : p.1.2.1 ≠ 0) : diskInput p 0 ≠ 0 := by
  rw [diskInput_zero]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (fun h => hx (tanh_injective (h.trans Real.tanh_zero.symm))))
    (norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero))

private theorem identify_three (hp : ‖p.2‖ = 1) (hq : ‖q.2‖ = 1)
    (hx : p.1.2.1 ≠ 0) (he : signature p = signature q) {j l : Tag}
    (hj : multiple j = 1) (hl : multiple l = 1) (hd : offset l = 2 * offset j)
    (hr : turn (offset j * lag p.1) ^ 2 ≠ 1) : p.1.2.2 = q.1.2.2 := by
  let ids : Fin 3 → Tag := ![0,j,l]
  apply tanh_injective
  apply circle (w:=fun i => diskInput p (ids i)) (z:=fun i => diskInput q (ids i))
    (abs_tanh _) (abs_tanh _) (fun i => (diskInput_norm hp _).trans (diskInput_norm hp _).symm)
    (fun i => (diskInput_norm hq _).trans (diskInput_norm hq _).symm)
    (diskInput_lt hp _) (diskInput_lt hq _) (diskInput_ne hp hx) (turn_unit _) hr
    (diskInput_step _ hj) _ (fun i => congrFun he (ids i))
  change diskInput p l = diskInput p 0 * turn (offset j * lag p.1)^2
  rw [diskInput_step p hl,hd,mul_assoc,two_mul,turn_add,sq]

theorem identify_final (hk : p.1.1 ≠ 0) (hp : ‖p.2‖ = 1) (hq : ‖q.2‖ = 1)
    (hx : p.1.2.1 ≠ 0) (ht : p.1.2.1 ≠ p.1.2.2) (he : signature p = signature q) :
    p.1.2.2 = q.1.2.2 := by
  by_cases h : turn (lag p.1)^2 = 1
  · apply identify_three hp hq hx he (j:=3) (l:=4) rfl rfl rfl
    intro h'
    have h₀ := resonance h h'
    exact ht (neg_injective (Real.exp_injective (sub_eq_zero.mp
      ((mul_eq_zero.mp (show p.1.1 * (Real.exp (-p.1.2.1) - Real.exp (-p.1.2.2)) = 0
        from h₀)).resolve_left hk))))
  · apply identify_three hp hq hx he (j:=1) (l:=2) rfl rfl
      (show (2:ℝ) = 2*1 by norm_num)
    rwa [show offset 1 = 1 by rfl,one_mul]

theorem identify_inputs (hp : ‖p.2‖ = 1) (hq : ‖q.2‖ = 1)
    (ht : p.1.2.2 = q.1.2.2) (he : signature p = signature q) :
    ∀ j, diskInput p j = diskInput q j := by
  intro j
  have hh : mob (Real.tanh p.1.2.2) (diskInput p j) =
      mob (Real.tanh q.1.2.2) (diskInput q j) := congrFun he j
  rw [ht] at hh
  exact mob_injective (abs_tanh _) (diskInput_lt hp _) (diskInput_lt hq _) hh

/-- The carrier and double carrier fix the nuisance phase itself,
rather than merely its product with an unknown signed initial radius. -/
theorem identify_start (hp : ‖p.2‖ = 1) (hx : p.1.2.1 ≠ 0)
    (he : ∀ j, diskInput p j = diskInput q j) : p.1.2.1 = q.1.2.1 ∧ p.2 = q.2 := by
  have h₅ := he 5
  rw [diskInput_five,diskInput_five,← he 0] at h₅
  have hz := mul_left_cancel₀ (diskInput_ne hp hx) h₅
  have h₀ := he 0
  rw [diskInput_zero,diskInput_zero,← hz] at h₀
  exact ⟨tanh_injective (Complex.ofReal_inj.mp (mul_right_cancel₀
    (norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)) h₀)),hz⟩

#print axioms diskInput_five
#print axioms identify_final
#print axioms identify_inputs
#print axioms identify_start

end ADM.Quantum.Osgood.Pair.Survey
