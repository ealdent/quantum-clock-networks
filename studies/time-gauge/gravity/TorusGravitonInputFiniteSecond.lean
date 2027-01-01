import TorusGravitonInputFiniteMoments

/-! # Uniform weighted moments of the clipped shear and wave coefficients -/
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

theorem InputMoments.shear (h : InputMoments v B) (hf : InputBound F d m)
    (ha : 0 < a) (g : Fin 5) :
    Integrable (fun z => (TorusAtlas.Clip.bound ha (F z)).1 g ^ 2 * inputMass v z) (law AllMode) ∧
      (∫ z, (TorusAtlas.Clip.bound ha (F z)).1 g ^ 2 * inputMass v z ∂law AllMode) ≤
        (d*m) ^ 2 * B := by
  have hc : Continuous (fun z => (TorusAtlas.Clip.bound ha (F z)).1 g) :=
    (single_cont _).comp ((continuous_apply g).comp hf.cont.fst)
  have hi := (h.capped hc (b:=a) (fun _ => single_le ha _)).1
  obtain ⟨hl,el⟩ := h.mode (.inl g)
  refine ⟨hi,(integral_mono hi (hl.const_mul ((d*m)^2)) ?_).trans ?_⟩
  · intro z
    dsimp only
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (inputMass_nonneg v z)
    have hh : |(TorusAtlas.Clip.bound ha (F z)).1 g| ≤ |d*m| * ‖z (.inl g)‖ :=
      (TorusAtlas.Clip.contract _ _ _).trans (hf.shear z g)
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left el (sq_nonneg _)

theorem InputMoments.wave (h : InputMoments v B) (hf : InputBound F d m)
    (ha : 0 < a) (hm : 0 < m) (i : Index) :
    (∫ z, modeValue ha F i z ^ 2 * inputMass v z ∂law AllMode) ≤
      K i ^ 2 * (envelope i ^ ((1:ℝ)/5) * clipScale a * m ^ ((9:ℝ)/5)) * B := by
  obtain ⟨hi,he⟩ := h.capped (hf.mode_cont ha i) (mode_cap ha F i)
  have hk := K_pos i
  rw [← div_le_iff₀ h.pos]
  refine le_trans (interpolate_second i (mul_pos hm hk) ha
    (div_nonneg (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (inputMass_nonneg v z)) h.pos.le)
    ((div_le_iff₀ h.pos).mpr ?_) ((div_le_iff₀ h.pos).mpr he)) ?_
  case refine_2 =>
    rw [Real.mul_rpow hm.le hk.le,← mul_assoc,mul_comm (K i ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (envelope_pos _).le _) (clipScale_nonneg ha))
      (Real.rpow_nonneg hm.le _))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (K_ge_one i) (by norm_num)
  refine h.pair_second hi (.inr (site i,true)) (.inr (site i,false)) (m * K i) fun z => ?_
  refine le_trans ?_ (hf.wave z i)
  rw [modeValue,coefficient,bound_wave,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (TorusAtlas.Clip.contract _ _ _) (abs_nonneg _)

#print axioms InputMoments.shear
#print axioms InputMoments.wave

end ADM.Quantum.Osgood.Pair
