import TorusOsgoodEstimate

/-! # State-dependent commutator estimates before taking suprema -/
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


theorem sum_bound {ι : Type*} {x y : ι → ℝ} {A B : ℝ} {z : ι → ℂ} {D : ℂ}
    (hx : HasSum x A) (hy : HasSum y B) (hz : HasSum z D)
    (hn : ∀ i, 0 ≤ x i) (hm : ∀ i, 0 ≤ y i)
    (he : ∀ i, ‖z i‖ ≤ Real.sqrt (x i) * Real.sqrt (y i)) :
    ‖D‖ ≤ Real.sqrt A * Real.sqrt B := by
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, z i) atTop (𝓝 D) := hz
  refine le_of_tendsto ht.norm (Eventually.of_forall fun s => ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans ?_)
  exact (Real.sum_sqrt_mul_sqrt_le s hn hm).trans (mul_le_mul
    (Real.sqrt_le_sqrt ((hx.summable.sum_le_tsum s fun i _ => hn i).trans_eq hx.tsum_eq))
    (Real.sqrt_le_sqrt ((hy.summable.sum_le_tsum s fun i _ => hm i).trans_eq hy.tsum_eq))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

def defect (F G : Symbol2 κ) : Fock κ →L[ℂ] Fock κ :=
  firstOp F G - (rawProduct F G - F.op * G.op)

theorem defect_sum (F G : Symbol2 κ) (x y : Fock κ) (S : Finset κ) :
    HasSum (fun r =>
      ((bands S).number r:ℂ) * overlap F G x y r -
      ((bands S).outside r:ℂ) * overlap F G x y r) ⟪x,defect F G y⟫_ℂ := by
  have h1 := first_spectrum Finset.univ F G x y
  have h2 := (gauss_sum (F.env.mult x) (G.env.mult y)).sub (ground_pair F G x y)
  rw [defect,ContinuousLinearMap.sub_apply,inner_sub_right,ContinuousLinearMap.sub_apply,
    inner_sub_right,firstOp_form,rawProduct_form]
  refine (h1.sub h2).congr_fun fun r => ?_
  simp only [Bands.outside,bands_number,count_full,Multiset.card_eq_zero,overlap,Envelope.level]
  by_cases hr : r.1 = 0 <;> simp [hr]

theorem packet_product (F G : Symbol2 κ) (x y : Fock κ) (S : Finset κ) {high : Bool}
    (hc : Cancel (bands S) high F.env.level G.env.level) :
    ‖⟪x,defect F G y⟫_ℂ‖ ≤
      Real.sqrt (meanSq x (cost S high F)) * Real.sqrt (meanSq y (cost S high G)) := by
  refine sum_bound (cost_mean S high F x).2 (cost_mean S high G y).2
    (defect_sum F G x y S) (fun i => mul_nonneg ((bands S).cost_nonneg _ i) (sq_nonneg _))
    (fun i => mul_nonneg ((bands S).cost_nonneg _ i) (sq_nonneg _)) (fun i => ?_)
  have hn := (bands S).cost_nonneg high i
  refine (hc.majorant i x y).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hn,Real.sqrt_mul hn,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),
    mul_mul_mul_comm,Real.mul_self_sqrt hn]

theorem packet_commutator {F G : Symbol2 κ} {S : Finset κ} {h : ℝ} {high : Bool}
    (hh : 0 < h) (ha : high = false → Cyl S G) (x : Fock κ) :
    ‖⟪x,(bracket h F.op G.op - (poisson h F G).op) x⟫_ℂ‖ ≤
      (2/h) * (Real.sqrt (meanSq x (cost S high F)) * Real.sqrt (meanSq x (cost S high G))) := by
  have hc : Cancel (bands S) high F.env.level G.env.level := by
    intro r he hr x y
    rw [(ha he).level r hr y,inner_zero_right]
  have e : bracket h F.op G.op - (poisson h F G).op =
      (Complex.I / (h:ℂ)) • (defect F G - defect G F) := by
    unfold defect
    rw [rawProduct_comm G F]
    exact bracket_identity hh (poisson_asymmetry hh F G) _
  rw [e,ContinuousLinearMap.smul_apply,inner_smul_right,norm_mul,norm_div,
    Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,
    ContinuousLinearMap.sub_apply,inner_sub_right]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (packet_product F G x x S hc) (packet_product G F x x S hc.symm)))
    (by positivity : (0:ℝ) ≤ 1/h)).trans (le_of_eq (by ring))

#print axioms packet_product
#print axioms packet_commutator
end ADM.Quantum.Osgood
