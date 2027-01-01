import TorusGravitonInputFiniteWeighted

/-! # Husimi integrals of the physical mass and the metric stiffness -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site idx)
open AntiWick.Infinite (AllMode AllOcc Space neutral analyze law)
open AntiWick.Infinite.Occupation (TotalBound ModeBound)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas weaken weakCoord)
open TorusAtlas.Clip (Window Slots data)
open TorusAtlas.Clip.Boundary (particles)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (coefficient envelope envelope_pos site)
open Noise
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 900000
variable {s c a d m B : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {x : ↥neutral} {F : Labels → Slots}

variable {v : Space}
open TorusAtlas.Clip (single_cont single_le bound_wave)

theorem InputMoments.physical (h : InputMoments v B) (hf : InputBound F d m)
    (ha : 0 < a) (hm : 0 < m) (hm' : m ≤ 1) :
    Integrable (fun z => physicalMass (weakCoord (TorusAtlas.Clip.bound ha (F z))) *
      inputMass v z) (law AllMode) ∧
      (∫ z, physicalMass (weakCoord (TorusAtlas.Clip.bound ha (F z))) *
        inputMass v z ∂law AllMode) ≤
        (5 * d ^ 2 + waveConstant a) * m ^ ((9:ℝ)/5) * B := by
  obtain ⟨hi,hb⟩ := h.weighted hf ha hm (fun _ => 1) (fun _ => zero_le_one)
    (fun i => one_le_pow₀ (K_ge_one i))
  simp only [one_mul,modeValue] at hi hb
  have ht := fun g (_ : g ∈ (Finset.univ : Finset (Fin 5))) => (h.shear hf ha g).1
  have hfin := integrable_finset_sum Finset.univ ht
  simp only [physicalMass_apply,add_mul,Finset.sum_mul]
  refine ⟨hfin.add hi,?_⟩
  rw [integral_add hfin hi,integral_finset_sum _ ht]
  refine add_le_add ((Finset.sum_le_sum (fun g _ => (h.shear hf ha g).2)).trans ?_) hb
  have hm2 : m ^ 2 ≤ m ^ ((9:ℝ)/5) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hm hm' (by norm_num)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  simp only [← mul_assoc]
  norm_num
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 (by positivity)) h.pos.le

theorem InputMoments.stiff (h : InputMoments v B) (hf : InputBound F d m)
    (ha : 0 < a) (hm : 0 < m) :
    Integrable (fun z => stiffness (weakCoord (TorusAtlas.Clip.bound ha (F z))) *
      inputMass v z) (law AllMode) ∧
      (∫ z, stiffness (weakCoord (TorusAtlas.Clip.bound ha (F z))) *
        inputMass v z ∂law AllMode) ≤ waveConstant a * m ^ ((9:ℝ)/5) * B := by
  simpa only [stiffness_value,mul_pow,modeValue] using
    h.weighted hf ha hm (fun i => K i ^ 2) (fun _ => sq_nonneg _) (fun _ => le_rfl)

#print axioms InputMoments.physical
#print axioms InputMoments.stiff

end ADM.Quantum.Osgood.Pair
