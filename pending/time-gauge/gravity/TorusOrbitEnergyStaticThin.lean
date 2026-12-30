import TorusOrbitEnergyStaticMode

/-! # Mass regularization with eight inverse powers of frequency -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusAtlas (weaken_apply weakCoord_apply)
open LatticeAtlas (lighter lighter_apply)
variable {L : ℝ}

open TorusAtlas (tone_apply)
theorem thin_apply (x : Coord) (i : Index) : (thin x).2 i = x.2 i / loss i ^ 2 := by
  change x.2 i / loss i / loss i = _
  rw [div_div, sq]

theorem weak_test (b : Band) (k : Fin 2) :
    weakCoord (basisBand b k) = (1/bandFreq b^4) • basisBand b k := by
  cases b with
  | inl g =>
    by_cases h : k = 0
    · simp only [basisBand,h,if_true,bandFreq,one_pow,div_one,one_smul]
      refine Prod.ext rfl ?_
      ext j
      simp [weakCoord_apply,shearUnit,lighter_apply]
    simp [basisBand,h]
  | inr i =>
    apply Prod.ext
    · simp [basisBand,wave,weakCoord_apply]
    ext j
    simp only [basisBand,wave,weakCoord_apply,lighter_apply,TorusAtlas.tone_apply,Prod.smul_snd,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,bandFreq]
    by_cases hj : j = idx i k
    · rw [hj,if_pos rfl,siteFreq_eq i k,loss]
      ring
    simp [hj]

theorem thin_test (b : Band) (k : Fin 2) : thin (basisBand b k) =
    (1/bandFreq b^8) • basisBand b k := by
  rw [thin,ContinuousLinearMap.comp_apply,weak_test,map_smul,weak_test,smul_smul]
  congr 1
  ring

theorem softMass_test (x : Coord) (b : Band) (k : Fin 2) :
    fderiv ℝ softMass (weakCoord x) (weakCoord (basisBand b k)) =
      (1/bandFreq b^8) * (2 * bandRead (thin x) b k) := by
  have ha := (physicalMass_smooth.differentiable (by norm_num)) (thin (weakCoord x))
  have h := ha.hasFDerivAt.comp (weakCoord x) thin.hasFDerivAt
  have he (q : Coord) : thin (weakCoord q) = weakCoord (thin q) := rfl
  rw [show softMass = physicalMass ∘ thin from rfl,h.fderiv,ContinuousLinearMap.comp_apply,
    he,he,thin_test,map_smul,map_smul,smul_eq_mul,mass_band]

def softSlots : Slots :=
  (fun _ => 1,fun i k => (loss (idx i k))^4 / envelope (idx i k)^2)

theorem soft_control {q m : Coord} {B : ℝ} (h : modalMass (thin (q-m)) ≤ B) :
    SlotError softSlots (slots q - slots m) B := by
  constructor
  · intro j
    rw [show softSlots.1 j = 1 from rfl,one_mul]
    exact (shear_mass (thin (q-m)) j).trans h
  intro i k
  have ht := (wave_mass (thin (q-m)) (idx i k)).trans h
  rw [coefficient,thin_apply,mul_div_assoc',div_pow,div_le_iff₀ (by have := loss_pos (idx i k); positivity),
    mul_pow,show ((loss (idx i k)) ^ 2) ^ 2 = loss (idx i k) ^ 4 by ring] at ht
  rw [mul_comm B] at ht
  change ((q-m).2 (idx i k))^2 ≤ (loss (idx i k)^4 / envelope (idx i k)^2) * B
  rw [div_mul_eq_mul_div,le_div_iff₀' (pow_pos (envelope_pos _) _)]
  exact ht

#print axioms thin_apply
#print axioms weak_test
#print axioms thin_test
#print axioms softMass_test
#print axioms soft_control
end ADM.Quantum.Osgood
