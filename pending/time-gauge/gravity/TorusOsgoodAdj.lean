import TorusOsgoodParts

/-! # Adjointness on the Gaussian polynomial core and bounded symbols -/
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

variable {f g : CF κ}

def Mild (f : CF κ) : Prop :=
  ∀ p : CF κ, WPoly p → Integrable (fun z => p z * f z) (law κ)

structure First (f : CF κ) : Prop where
  lines : Lines f
  mild : Mild f
  der : ∀ v, Mild (along v f)

theorem Mild.int (hf : Mild f) : Integrable f (law κ) := by
  simpa using hf _ (WPoly.scalar 1)

theorem Mild.add (hf : Mild f) (hg : Mild g) : Mild (fun z => f z + g z) := by
  intro p hp
  simpa only [Pi.add_apply,mul_add] using (hf _ hp).add (hg _ hp)

theorem Mild.left (hf : Mild f) (hg : WPoly g) : Mild (fun z => g z * f z) := by
  intro p hp
  simpa only [mul_assoc] using hf _ (hp.mul hg)

theorem First.left (hf : First f) (hg : WPoly g) : First (fun z => g z * f z) := by
  refine ⟨hg.lines.mul hf.lines,hf.mild.left hg,fun v => ?_⟩
  rw [((hg.line v).mul (hf.lines v)).eq]
  exact (hf.mild.left (hg.der v)).add ((hf.der v).left hg)

variable [Fintype κ] [DecidableEq κ]

theorem WPoly.mild (hf : WPoly f) : Mild f := fun _ hp => (hp.mul hf).int

theorem WPoly.first (hf : WPoly f) : First f :=
  ⟨hf.lines,hf.mild,fun v => (hf.der v).mild⟩

theorem mild_bounded (hm : Measurable f) (hb : ∃ b, ∀ z, ‖f z‖ ≤ b) : Mild f := by
  intro p hp
  simpa only [mul_comm] using hp.int.bdd_mul hm.aestronglyMeasurable hb

omit [Fintype κ] in
theorem First.deriv_mild (hf : First f) (i : κ) : Mild (annihilate i f) := by
  have h := ((hf.der (axis i 1)).add ((hf.der (axis i Complex.I)).left
    (WPoly.scalar (-Complex.I))))
  simpa only [div_eq_mul_inv,mul_comm (2:ℂ)⁻¹] using h.left (WPoly.scalar (2:ℂ)⁻¹)

theorem gaussian_complex (hf : First f) (i : κ) :
    (∫ z, annihilate i f z ∂law κ) = ∫ z, conj (z i) * f z ∂law κ := by
  have h (a : ℂ) := gaussian_line i a hf.lines hf.mild.int (hf.der _).int
    (hf.mild _ (score_pol _ _))
  unfold annihilate partialZ
  rw [integral_div,integral_add (hf.der _).int ((hf.der _).int.const_mul _),integral_const_mul,
    h,h,← integral_const_mul,← integral_add (hf.mild _ (score_pol _ _))
      ((hf.mild _ (score_pol _ _)).const_mul _),← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [score,map_one,Complex.conj_I]
  have eq : Complex.I * Complex.I = -1 := by simp
  linear_combination ((z i - conj (z i)) * f z / 2) * eq

theorem gaussian_adjoint (i : κ) (hf : WPoly f) (hg : First g) :
    (∫ z, conj (create i f z) * g z ∂law κ) =
      ∫ z, conj (f z) * annihilate i g z ∂law κ := by
  have h := gaussian_complex (hg.left hf.star) i
  have e : annihilate i (fun z => conj (f z) * g z) = fun z =>
      conj (barD i f z) * g z + conj (f z) * annihilate i g z := by
    unfold annihilate barD
    rw [partialZ_mul hf.lines.star hg.lines]
    unfold partialZ
    rw [(hf.line _).star.eq,(hf.line _).star.eq]
    simp only [map_div₀,map_add,map_mul,map_ofNat,Complex.conj_I]
  rw [e,integral_add (hg.mild _ (hf.partial _ _).star)
      (hg.deriv_mild i _ hf.star)] at h
  calc
    _ = ∫ z, conj (z i) * (conj (f z) * g z) - conj (barD i f z) * g z ∂law κ := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [create,map_sub,map_mul,sub_mul,mul_assoc]
    _ = _ := by
      rw [integral_sub ((hg.mild.left hf.star) _ (WPoly.inverse i))
        (hg.mild _ (hf.partial _ _).star),← h,add_sub_cancel_left]

#print axioms gaussian_adjoint
end ADM.Quantum.Osgood
