import TorusOsgoodFrame
import TorusOsgoodFock

/-! # Multiplication before Gaussian compression -/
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


structure Envelope (κ : Type) where
  val : CF κ
  measurable : Measurable val
  cap : ℝ
  bounded : ∀ z, ‖val z‖ ≤ cap

def Probe.env (F : Probe κ) : Envelope κ :=
  ⟨fun z => ↑(F.value z),Complex.continuous_ofReal.measurable.comp F.measurable,F.cap,
    fun z => by simpa using F.bounded z⟩

omit [Fintype κ] in
theorem Envelope.mem (f : Envelope κ) (x : Fock κ) :
    MemLp (fun z => f.val z * analyze κ x z) 2 (law κ) := by
  apply (Lp.memLp (analyze κ x)).of_le_mul (c:=f.cap)
    (f.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (f.bounded z) (norm_nonneg _)

def Envelope.block (f : Envelope κ) (x : Fock κ) : Gaussian κ := (f.mem x).toLp _

omit [Fintype κ] in
theorem Envelope.block_ae (f : Envelope κ) (x : Fock κ) :
    ∀ᵐ z ∂law κ, f.block x z = f.val z * analyze κ x z :=
  (f.mem x).coeFn_toLp

omit [Fintype κ] in
theorem Envelope.bound (f : Envelope κ) (x : Fock κ) :
    ‖f.block x‖ ≤ f.cap * ‖x‖ := by
  rw [← (analyze κ).norm_map x]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [f.block_ae x] with z hz
  rw [hz,norm_mul]
  exact mul_le_mul_of_nonneg_right (f.bounded z) (norm_nonneg _)

def Envelope.mult (f : Envelope κ) : Fock κ →L[ℂ] Gaussian κ :=
  LinearMap.mkContinuous
    (show Fock κ →ₗ[ℂ] Gaussian κ from
    { toFun := f.block
      map_add' := by
        intro x y
        apply Lp.ext
        have h : ∀ᵐ z ∂law κ, analyze κ (x+y) z = analyze κ x z + analyze κ y z := by
          rw [map_add]
          exact Lp.coeFn_add _ _
        filter_upwards [f.block_ae (x+y),Lp.coeFn_add (f.block x) (f.block y),f.block_ae x,
          f.block_ae y,h] with z hx hxy hx' hy' ha
        simp only [hx,hxy,Pi.add_apply,hx',hy',ha,mul_add]
      map_smul' := by
        intro c x
        apply Lp.ext
        have h : ∀ᵐ z ∂law κ, analyze κ (c • x) z = c • analyze κ x z := by
          rw [map_smul]
          exact Lp.coeFn_smul _ _
        filter_upwards [f.block_ae (c • x),Lp.coeFn_smul c (f.block x),f.block_ae x,h]
          with z hx hxy hx' ha
        simp only [RingHom.id_apply,hx,hxy,Pi.smul_apply,hx',ha,smul_eq_mul,mul_left_comm] })
    f.cap f.bound

omit [Fintype κ] in
theorem Envelope.mult_ae (f : Envelope κ) (x : Fock κ) :
    ∀ᵐ z ∂law κ, f.mult x z = f.val z * analyze κ x z := f.block_ae x

def Envelope.level (f : Envelope κ) (r : Row κ) (x : Fock κ) : ℂ :=
  ⟪gaussKet r,f.mult x⟫_ℂ

omit [Fintype κ] in
theorem Envelope.integrable (f g : Envelope κ) (x y : Fock κ) :
    Integrable (fun z => conj (analyze κ x z) * (conj (f.val z) * g.val z) *
      analyze κ y z) (law κ) := by
  refine (L2.integrable_inner (𝕜:=ℂ) (f.mult x) (g.mult y)).congr ?_
  filter_upwards [f.mult_ae x,g.mult_ae y] with z hx hy
  rw [hx,hy,RCLike.inner_apply',map_mul]
  ring

omit [Fintype κ] in
theorem Envelope.cross (f g : Envelope κ) (x y : Fock κ) :
    ⟪f.mult x,g.mult y⟫_ℂ = ∫ z, conj (analyze κ x z) * (conj (f.val z) * g.val z) *
      analyze κ y z ∂law κ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.mult_ae x,g.mult_ae y] with z hx hy
  rw [hx,hy,RCLike.inner_apply',map_mul]
  ring

theorem Probe.grnd (F : Probe κ) (ν : Multiset κ) (x : Fock κ) :
    F.env.level (0,ν) x = ⟪basis κ ν,F.op x⟫_ℂ := by
  rw [Envelope.level,gaussKet_empty,← analyze_basis,L2.inner_def,Probe.op,operator_inner]
  refine integral_congr_ae ?_
  filter_upwards [F.env.mult_ae x] with z hx
  rw [hx,RCLike.inner_apply']
  exact (mul_assoc _ _ _).symm

#print axioms Envelope.mult
#print axioms Envelope.cross
#print axioms Probe.grnd
end ADM.Quantum.Osgood
