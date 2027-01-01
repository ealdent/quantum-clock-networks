import TorusGravitonInputFiniteMass

/-! # The exact energy on an arbitrary input with uniform second moments -/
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

theorem initial_meter (w : Window u a) (ρ : TorusQuantum.Width)
    (x : ↥neutral) (β : ScaleTT.Frame) :
    loadEnergy β ρ w x 0 =
      ∫ z : Labels, vacuumEnergy (weaken (data β ρ w.pos β.unit s z)) *
        inputMass x.val z ∂law AllMode := by
  rw [loadEnergy,fockPath,clockU,add_zero,TorusUnitary.Path.evolve_self]
  change expect (meter β ρ w 0).op x.val = _
  rw [expect,Probe.op,AntiWick.Infinite.diagonal,Complex.ofReal_re]
  simp only [meter_value,energy,phasePoint,add_zero,inputMass]

theorem InputMoments.initial (hv : InputMoments x.val B) (w : Window u a)
    (ρ : TorusQuantum.Width) (hm : Matched s β) (h : β.unit * allowance s ≤ 1) :
    loadEnergy β ρ w x 0 ≤
      vacuumConstant s a ρ * (β.unit * allowance s) ^ ((9:ℝ)/5) * B := by
  have hp := mul_pos β.positive (allowance_positive s)
  obtain ⟨hq,bq⟩ := hv.physical (Pair.inputQ hm ρ β.unit) w.pos hp h
  obtain ⟨hk,bk⟩ := hv.stiff (Pair.inputQ hm ρ β.unit) w.pos hp
  obtain ⟨hp',bp⟩ := hv.physical (Pair.inputP hm ρ β.unit) w.pos hp h
  rw [initial_meter]
  simp only [vacuumEnergy_eval,data,add_mul,mul_assoc (inertia s)]
  rw [integral_add (hq.add'' hk) (hp'.const_mul _),integral_add hq hk,integral_const_mul]
  refine le_trans (add_le_add (add_le_add bq bk) (mul_le_mul_of_nonneg_left bp
    (inertia_pos _).le)) ?_
  rw [vacuumConstant]
  exact le_of_eq (by ring)

theorem initial_of_modes (w : Window u a) (ρ : TorusQuantum.Width)
    {C : ℝ} (hC : 0 ≤ C) (hx : ∀ i, ModeBound x.val i C)
    (hm : Matched s β) (h : β.unit * allowance s ≤ 1) :
    loadEnergy β ρ w x 0 ≤
      (vacuumConstant s a ρ * allowance s ^ ((9:ℝ)/5) * (1 + ‖x‖^2 + C)) *
        β.hbar ^ ((9:ℝ)/10) := by
  refine ((inputMoments_of_modes hC hx).initial w ρ hm h).trans_eq ?_
  rw [Real.mul_rpow β.positive.le (allowance_positive s).le,ScaleTT.Frame.hbar,
    ← Real.rpow_natCast_mul β.positive.le,Submodule.norm_coe]
  norm_num
  ring

#print axioms initial_meter
#print axioms InputMoments.initial
#print axioms initial_of_modes

end ADM.Quantum.Osgood.Pair
