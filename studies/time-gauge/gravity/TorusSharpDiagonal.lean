import TorusSharpUnitary
import TorusSharpPeakLimits

/-! # Exact diagonalization of the horizontal anti-Wick operator -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory AntiWick
open scoped Real
variable {f : ℝ → ℝ} {a C : ℝ}

-- As in ChernHilbertMultiplier, here on the full position line.
section Bounded
variable (f : ℝ → ℂ) (hm : Measurable f) {c : ℝ} (hb : ∀ᵐ x ∂(volume : Measure ℝ), ‖f x‖ ≤ c)

include hm hb in
private theorem mem (v : Position) : MemLp (fun x => f x * v x) 2 volume := by
  apply (Lp.memLp v).of_le_mul (c := c)
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
  filter_upwards [hb] with x hx
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private def times : Position →ₗ[ℂ] Position where
  toFun v := (mem f hm hb v).toLp _
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(mem f hm hb (v+w)).coeFn_toLp,Lp.coeFn_add v w,
      Lp.coeFn_add ((mem f hm hb v).toLp _) ((mem f hm hb w).toLp _),
      (mem f hm hb v).coeFn_toLp,(mem f hm hb w).coeFn_toLp] with x h i j a b
    simp only [h,i,j,a,b,Pi.add_apply,mul_add]
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [(mem f hm hb (z • v)).coeFn_toLp,Lp.coeFn_smul z v,
      Lp.coeFn_smul z ((mem f hm hb v).toLp _),(mem f hm hb v).coeFn_toLp] with x h i j a
    simp only [h,i,j,a,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm]

def multiply : Position →L[ℂ] Position :=
  (times f hm hb).mkContinuous c (by
    intro v
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(mem f hm hb v).coeFn_toLp,hb] with x h hx
    change ‖(mem f hm hb v).toLp _ x‖ ≤ _
    rw [h,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem multiply_ae (v : Position) : ⇑(multiply f hm hb v) =ᵐ[volume] fun x => f x * v x :=
  (mem f hm hb v).coeFn_toLp

end Bounded

variable (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)

def quant : Fock Unit →L[ℂ] Fock Unit :=
  AntiWick.operator (fun y : Unit → ℂ => f (y ()).re)
    (hf.measurable.comp (Complex.continuous_re.measurable.comp (measurable_pi_apply ())))
    (fun y => hC (y ()).re)

def diagonal : Position →L[ℂ] Position :=
  multiply (fun t => (smear f t : ℂ))
    (Complex.continuous_ofReal.comp (smear_continuous hf hC)).measurable
    (c:=C) (Eventually.of_forall fun t => by
      rw [Complex.norm_real,Real.norm_eq_abs]; exact smear_le hf hC t)

theorem diagonal_ae (v : Position) :
    ⇑(diagonal hf hC v) =ᵐ[volume] fun t => (smear f t : ℂ) * v t :=
  multiply_ae _ _ _ _

theorem transform_coherent (w : ℂ) :
    transform (quant hf hC (vector w)) = diagonal hf hC (transform (vector w)) := by
  apply sub_eq_zero.mp
  apply wave_orthogonal
  intro p
  let z : ℂ := (p:ℂ) * Complex.I
  change ⟪wave z,_⟫_ℂ = 0
  rw [inner_sub_right,← transform_vector,transform.inner_map_map,sub_eq_zero,
    quant,bargmann hf hC,← position hf hC,transform_vector,transform_vector,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [wave_ae z,wave_ae w,diagonal_ae hf hC (wave w)] with t hz hw hd
  rw [hz,hd,hw,RCLike.inner_apply',mul_assoc]

theorem transform_quant (v : Fock Unit) :
    transform (quant hf hC v) = diagonal hf hC (transform v) := by
  have hc : IsClosed {x : Fock Unit | transform (quant hf hC x) =
      diagonal hf hC (transform x)} :=
    isClosed_eq (transform.continuous.comp (quant hf hC).continuous)
      ((diagonal hf hC).continuous.comp transform.continuous)
  refine (closure_minimal ?_ hc) (vector_total v)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨w,rfl⟩ := hx; exact transform_coherent hf hC w
  | zero => simp
  | add x y _ _ hx hy => simp only [Set.mem_setOf_eq] at *; rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul c x _ hx => simp only [Set.mem_setOf_eq] at *; rw [map_smul,map_smul,map_smul,map_smul,hx]

theorem transform_quant_ae (v : Fock Unit) :
    ⇑(transform (quant hf hC v)) =ᵐ[volume] fun t => (smear f t : ℂ) * transform v t := by
  rw [transform_quant]
  exact diagonal_ae hf hC _
#print axioms multiply_ae
#print axioms diagonal_ae
#print axioms transform_coherent
#print axioms transform_quant
#print axioms transform_quant_ae

end ADM.Quantum.Sharp
