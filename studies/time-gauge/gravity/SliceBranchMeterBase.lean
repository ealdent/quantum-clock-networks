import TorusMotionClock

/-! # A single bounded physical meter for two calibrated Einstein launches -/
noncomputable section
namespace ADM.Slice.Branch
open Filter Set
open scoped Topology InnerProductSpace
open Quantum
open Quantum.Motion
open Quantum.AntiWick.Infinite
open Quantum.AntiWick.Infinite.Packet (Labels Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous (signal reading_exact datum_momentum)
open Quantum.Osgood (UniformZero packetState shearP shearP_canonical shearX shearX_canonical)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1250000

variable {s c a p p₁ p₂ T ε T₁ T₂ ε₁ ε₂ D t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

/-- An oriented affine coordinate in the momentum interval.
It is 3/2 at p₁ and −1/2 at p₂, regardless of their order. -/
def ramp (p₁ p₂ x : ℝ) := 2*((x-p₂)/(p₁-p₂)) - 1/2

/-- Smooth plateaus in neighborhoods of the two marked momenta. -/
def flag (p₁ p₂ x : ℝ) := 2*Real.smoothTransition (ramp p₁ p₂ x) - 1

theorem flag_bound (p₁ p₂ x : ℝ) : |flag p₁ p₂ x| ≤ 1 := by
  rw [flag,abs_le]
  have h₁ := Real.smoothTransition.nonneg (ramp p₁ p₂ x)
  have h₂ := Real.smoothTransition.le_one (ramp p₁ p₂ x)
  constructor <;> linarith only [h₁,h₂]

theorem flag_continuous (p₁ p₂ : ℝ) : Continuous (flag p₁ p₂) := by
  unfold flag ramp
  fun_prop

/-- Use the full signed range beyond the inner linear window. -/
def output (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (z : Labels) : ℝ :=
  max (-1) (min 1 (a⁻¹ * shearX ρ (z (.inl j))))

theorem output_continuous (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) :
    Continuous (output a ρ j) := by unfold output; fun_prop

theorem output_bound (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (z : Labels) :
    |output a ρ j z| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

def symbol (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (p₁ p₂ : ℝ)
    (z : Labels) : ℝ :=
  flag p₁ p₂ (shearP ρ (z (.inl j))) / 2 + output a ρ j z / 2

private theorem symbol_continuous (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5)
    (p₁ p₂ : ℝ) : Continuous (symbol a ρ j p₁ p₂) :=
  (((flag_continuous p₁ p₂).comp ((shearP ρ).continuous.comp
    (continuous_apply (Sum.inl j : AllMode)))).div_const 2).add ((output_continuous a ρ j).div_const 2)

/-- Half the output is reserved for the branch flag and half for the
same metric shear readout as on a single launch. -/
def detector (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (p₁ p₂ : ℝ) :
    Osgood.Detector where
  value := symbol a ρ j p₁ p₂
  measurable := (symbol_continuous a ρ j p₁ p₂).measurable
  cap := 1
  bounded z := by
    have h₁ := abs_le.mp (flag_bound p₁ p₂ (shearP ρ (z (.inl j))))
    have h₂ : |output a ρ j z| ≤ 1 := output_bound a ρ j z
    rw [symbol,abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]
  invariant i t z := by
    rw [symbol,symbol,output,output]
    simp [AntiWick.turn,Bargmann.phase,AntiWick.Infinite.component]

theorem continuous (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (p₁ p₂ : ℝ) :
    Continuous (detector a ρ j p₁ p₂).value :=
  symbol_continuous a ρ j p₁ p₂

def meter (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (p₁ p₂ h : ℝ) :
    AntiWick.Infinite.End :=
  ((detector a ρ j p₁ p₂).dilate (Real.sqrt h)).act

theorem hermitian (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (p₁ p₂ h : ℝ) :
    IsSelfAdjoint (meter a ρ j p₁ p₂ h) :=
  physical_selfAdjoint _ _ _ ((detector a ρ j p₁ p₂).dilate (Real.sqrt h)).invariant

theorem contraction (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (p₁ p₂ h : ℝ) :
    ‖meter a ρ j p₁ p₂ h‖ ≤ 1 :=
  physical_norm _ _ ((detector a ρ j p₁ p₂).dilate (Real.sqrt h)).bounded
    ((detector a ρ j p₁ p₂).dilate (Real.sqrt h)).invariant

theorem pointer_bound (q : Launch u a j p T ε γ) (w : Window u a) (ht : |t| ≤ T) :
    |Readout.pointer u a γ j t| ≤ 1/4 := by
  rw [Readout.pointer,signal,reading_exact (q.clock.inside t (q.inside ht)),
    abs_mul,abs_of_pos (inv_pos.mpr w.pos),inv_mul_le_iff₀ w.pos]
  have h := Osgood.hom_center ((norm_fst_le _).trans (q.segment.small _ ht)) j
  rw [show a * (1/4) = a/4 by ring]
  exact h

theorem exact_reading (q : Launch u a j p T ε γ) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (p₁ p₂ : ℝ) (ht : |t| ≤ T) :
    (detector a ρ j p₁ p₂).value (label β ρ γ t) =
      flag p₁ p₂ ((γ t).2.2.1 j) / 2 + Readout.pointer u a γ j t / 2 := by
  change symbol a ρ j p₁ p₂ (label β ρ γ t) = _
  have hp := pointer_bound q w ht
  rw [symbol,output,label,shearP_canonical,shearX_canonical]
  rw [Readout.pointer,signal,reading_exact (q.clock.inside t (q.inside ht))] at hp ⊢
  rw [min_eq_right (by linarith [(abs_le.mp hp).2]),
    max_eq_right (by linarith [(abs_le.mp hp).1])]

#print axioms output_continuous
#print axioms output_bound
#print axioms continuous
#print axioms hermitian
#print axioms contraction
#print axioms exact_reading
#print axioms pointer_bound
end ADM.Slice.Branch
