import TorusOsgoodMoments

/-! # Actual ordered contractions on Gaussian-compressed operators -/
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


def rawProduct (F G : Symbol2 κ) : Fock κ →L[ℂ] Fock κ :=
  F.env.mult.adjoint.comp G.env.mult

def firstOp (F G : Symbol2 κ) : Fock κ →L[ℂ] Fock κ :=
  ∑ i, (F.grad i).mult.adjoint.comp (G.grad i).mult

omit [Fintype κ] in
theorem rawProduct_form (F G : Symbol2 κ) (x y : Fock κ) :
    ⟪x,rawProduct F G y⟫_ℂ = ⟪F.env.mult x,G.env.mult y⟫_ℂ := by
  rw [rawProduct,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]

omit [Fintype κ] in
theorem rawProduct_comm (F G : Symbol2 κ) : rawProduct F G = rawProduct G F := by
  apply ContinuousLinearMap.ext
  intro y
  refine ext_inner_left ℂ fun x => ?_
  rw [rawProduct_form,rawProduct_form,Envelope.cross,Envelope.cross]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Probe.env,Complex.conj_ofReal]
  rw [mul_comm (F.value z:ℂ) (G.value z:ℂ)]

theorem firstOp_form (F G : Symbol2 κ) (x y : Fock κ) :
    ⟪x,firstOp F G y⟫_ℂ = ∑ i, ⟪(F.grad i).mult x,(G.grad i).mult y⟫_ℂ := by
  simp only [firstOp,ContinuousLinearMap.sum_apply,inner_sum,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]

theorem ground_pair (F G : Symbol2 κ) (x y : Fock κ) :
    HasSum (fun r : Row κ => if r.1 = 0 then overlap F G x y r else 0)
      ⟪x,(F.op * G.op) y⟫_ℂ := by
  have eq : ⟪x,(F.op * G.op) y⟫_ℂ = ⟪F.op x,G.op y⟫_ℂ :=
    (F.symmetric.isSymmetric x (G.op y)).symm
  rw [eq]
  let j := fun ν : Multiset κ => ((0,ν) : Row κ)
  have hj : Function.Injective j := fun _ _ h => congrArg Prod.snd h
  apply (hj.hasSum_iff (f:=fun r => if r.1 = 0 then overlap F G x y r else 0)
    (fun r hr => if_neg (fun h => hr ⟨r.2,Prod.ext h.symm rfl⟩))).mp
  have e := lp.hasSum_inner (𝕜:=ℂ) ((basis κ).repr (F.op x)) ((basis κ).repr (G.op y))
  simpa only [Function.comp_def,j,if_true,overlap,Probe.grnd,
    LinearIsometryEquiv.inner_map_map,HilbertBasis.repr_apply_apply] using e

theorem real_levels (S : Finset κ) (F G : Symbol2 κ) :
    Levels (bands S) F.env.level G.env.level F.op G.op (rawProduct F G) (firstOp F G) := by
  refine ⟨univ,dense_univ,fun x _ y _ => ⟨?_,?_⟩⟩
  · rw [ContinuousLinearMap.sub_apply,inner_sub_right,rawProduct_form]
    refine ((gauss_sum (F.env.mult x) (G.env.mult y)).sub (ground_pair F G x y)).congr_fun
      fun r => ?_
    simp only [weighted,Bands.outside,bands_number,Multiset.card_eq_zero,overlap,
      Envelope.level]
    by_cases hr : r.1 = 0 <;> simp [hr]
  · rw [firstOp_form]
    refine (first_spectrum Finset.univ F G x y).congr_fun fun r => ?_
    simp only [weighted,counted,bands_number,count_full,Complex.ofReal_natCast]
    rfl

#print axioms ground_pair
#print axioms real_levels
end ADM.Quantum.Osgood
