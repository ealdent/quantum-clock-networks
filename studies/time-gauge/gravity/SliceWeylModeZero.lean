import SliceWeylModeResponse

/-! # The constant trace-free sector, kept separate from oscillators -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open TorusSpace HJ.Flow
open LatticeTT (TT freq turn)
variable {c : ℝ} {A : Tensor ℝ}

theorem freq_zero : freq 0 = 0 := by
  simp [freq,LatticeTT.freqSq]

theorem homogeneous_p (f : DeSitter.Mode c (freq 0)) (t : ℝ) : f.p t = f.p 0 := by
  refine is_const_of_deriv_eq_zero (fun t => (f.dp t).differentiableAt) ?_ t 0
  intro t
  simp [(f.dp t).deriv,freq_zero]

/-- All homogeneous canonical data occur, also in the static case. -/
def homogeneous (c Q P : ℝ) : DeSitter.Mode c (freq 0) where
  x t := if hubble c = 0 then Q + 2*P*t
    else Q + (2*P/(3*hubble c)) * (1 - 1/(size c t)^3)
  p _ := P
  dp t := by
    simp only [freq_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,zero_mul,zero_div,neg_zero]
    exact hasDerivAt_const t _
  dx t := by
    by_cases hh : hubble c = 0
    · simpa [hh,size] using (((hasDerivAt_id' t).const_mul (2*P)).const_add Q)
    · have ha := size_pos c t
      simp only [if_neg hh]
      convert (((((hasDerivAt_const t (1:ℝ)).div ((size_deriv c t).pow 3)
        (pow_ne_zero 3 ha.ne')).const_sub 1).const_mul (2*P/(3*hubble c))).const_add Q)
        using 1
      norm_num
      field_simp

theorem homogeneous_initial (c Q P : ℝ) :
    (homogeneous c Q P).x 0 = Q ∧ (homogeneous c Q P).p 0 = P := by
  simp [homogeneous,size]

theorem electric_zero (f : DeSitter.Mode c (freq 0)) (hA : TT 0 A)
    (t : ℝ) (y : Point) :
    electric (conformal f 0 A (π/2) t y) = (hubble c * f.p 0 / size c t) • A := by
  rw [electric_canonical f hA,homogeneous_p f t]
  have he : freq 0 ^ 2 = 0 := by rw [freq_zero]; norm_num
  simp only [he,zero_mul,zero_div,zero_add]
  simp [LocalHessian.sine_eval,LocalHessian.phase]

theorem magnetic_zero (f : DeSitter.Mode c (freq 0)) (hA : TT 0 A)
    (r t : ℝ) (y : Point) :
    magnetic (conformal f 0 A r t y) = 0 := by
  rw [magnetic_canonical f hA]
  have he : turn 0 A = 0 := by
    funext i j
    fin_cases i <;> simp [turn]
  rw [he,smul_zero]

/-- Momentum dependence only. Hence any two homogeneous electric
components Poisson commute on the same canonical (Q,P) plane. -/
def component (c : ℝ) (A : Tensor ℝ) (t : ℝ) (y : Point) (i j : I) (Q P : ℝ) :=
  electric (conformal (homogeneous c Q P) 0 A (π/2) t y) i j

theorem component_eq (c : ℝ) (hA : TT 0 A) (t : ℝ) (y : Point) (i j : I) (Q P : ℝ) :
    component c A t y i j Q P = (hubble c * A i j / size c t) * P := by
  rw [component,electric_zero _ hA]
  simp only [homogeneous,Pi.smul_apply,smul_eq_mul]
  ring

theorem homogeneous_commutes (c : ℝ) (hA : TT 0 A) (s t : ℝ) (y z : Point)
    (i j l m : I) (Q P : ℝ) :
    deriv (fun q => component c A s y i j q P) Q * deriv (component c A t z l m Q) P -
    deriv (component c A s y i j Q) P * deriv (fun q => component c A t z l m q P) Q = 0 := by
  simp only [component_eq c hA,deriv_const',zero_mul,mul_zero,sub_zero]

/-- The operator counterpart on any invariant common core. -/
theorem momentum_commutes {M : Type} [Ring M] [Algebra ℝ M] {P Q : M}
    (h : Commute P Q) (a b : ℝ) : Commute (a • P) (b • Q) := by
  change (a • P) * (b • Q) = (b • Q) * (a • P)
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,h.eq,smul_comm]

#print axioms homogeneous_initial
#print axioms electric_zero
#print axioms magnetic_zero
#print axioms homogeneous_commutes
#print axioms momentum_commutes
end ADM.Slice.Tidal.Mode
