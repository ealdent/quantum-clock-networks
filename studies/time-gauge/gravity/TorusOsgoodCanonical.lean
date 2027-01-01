import TorusOsgoodSmooth
import TorusOsgoodEstimate

/-! # Scale and sign of the canonical bracket, and genuine inner-section tests -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

open AntiWick.Infinite (factorials)
variable [Fintype κ] [DecidableEq κ]

open AntiWick.Infinite (operator_inner analyze_basis mode_ae resolution_sq)


omit [Fintype κ] in
theorem cylindric {S : Finset κ} {F : Symbol2 κ}
    (hd : ∀ z w, (∀ i ∈ S, z i = w i) → F.value z = F.value w) : Cyl S F := by
  intro i hi z
  have hz (a : ℂ) : along (axis i a) F.env.val z = 0 := by
    have eq : (fun t : ℝ => F.env.val (z + t • axis i a)) = fun _ => F.env.val z := by
      funext t
      apply congrArg Complex.ofReal
      apply hd
      intro j hj
      have h : j ≠ i := by intro h; exact hi (h ▸ hj)
      simp [axis,h]
    unfold along lineDeriv
    rw [eq]
    exact (hasDerivAt_const 0 _).deriv
  rw [← (F.first i).eq,annihilate,partialZ,hz,hz]
  simp

omit [Fintype κ] in
theorem along_real (F : Symbol2 κ) (i : κ) (v z : κ → ℂ) :
    ((along v F.env.val z).re:ℂ) = along v F.env.val z := by
  have h : (fun y => conj (F.env.val y)) = F.env.val :=
    funext fun _ => Complex.conj_ofReal _
  have hh : Lines F.env.val := (F.first i).fst.lines
  have hc := (hh v).star.eq
  rw [h] at hc
  rw [Complex.re_eq_add_conj,← congrFun hc z]
  ring

def quadrature (h : ℝ) (F : Probe κ) (i : κ) (a : ℂ) (z : κ → ℂ) : ℝ :=
  (along (axis i a) F.env.val z).re / Real.sqrt (2*h)

omit [Fintype κ] in
theorem canonical_first {h : ℝ} (hh : 0 < h) (F : Symbol2 κ) (i : κ) (z : κ → ℂ) :
    (F.grad i).val z = (Real.sqrt (2*h):ℂ) / 2 *
      ((quadrature h F.toProbe i 1 z:ℂ) - Complex.I*quadrature h F.toProbe i Complex.I z) := by
  have h0 : (Real.sqrt (2*h):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← (F.first i).eq]
  simp only [quadrature,Complex.ofReal_div,along_real F i,annihilate,partialZ]
  field_simp
  ring

/-- The order of the arguments is reversed by the i/ℏ convention. -/
theorem canonical_bracket {h : ℝ} (hh : 0 < h) (F G : Symbol2 κ) (z : κ → ℂ) :
    (poisson h F G).value z = ∑ i,
      (quadrature h G.toProbe i 1 z * quadrature h F.toProbe i Complex.I z -
       quadrature h G.toProbe i Complex.I z * quadrature h F.toProbe i 1 z) := by
  have h0 : Complex.I*(h:ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ h0
  rw [← ordered_difference hh,ordered,ordered,← Finset.sum_sub_distrib,
    Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := orientation (quadrature h F.toProbe i 1 z)
    (quadrature h F.toProbe i Complex.I z) (quadrature h G.toProbe i 1 z)
    (quadrature h G.toProbe i Complex.I z)
  have q : (Real.sqrt (2*h):ℂ)^2 = 2*h := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [canonical_first hh F i,canonical_first hh G i]
  simp only [map_mul,map_sub,map_div₀,map_ofNat,Complex.conj_ofReal,Complex.conj_I,sub_neg_eq_add,
    neg_mul]
  calc
    _ = (Real.sqrt (2*h):ℂ)^2 / 2 * (Complex.I * ↑(quadrature h G.toProbe i 1 z *
        quadrature h F.toProbe i Complex.I z - quadrature h G.toProbe i Complex.I z *
          quadrature h F.toProbe i 1 z)) := by rw [← e]; ring
    _ = _ := by rw [q]; ring

#print axioms cylindric
#print axioms canonical_bracket
end ADM.Quantum.Osgood
