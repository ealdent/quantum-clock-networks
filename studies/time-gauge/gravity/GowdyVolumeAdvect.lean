import GowdyVolumeAdvectCharacteristic
import GowdyVolumeChartBase

/-! # Exact transport at the reciprocal drift speed

Throughout the interval, the equation with coefficient −3/4 translates
the log-area profile toward increasing log area at speed 4/3. -/

noncomputable section
namespace ADM.Gowdy.VolumeAdvect
open Filter Set MeasureTheory History
open VolumeLocalClosed (HasLocal)
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3300

open VolumeChart (α)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {h : ℝ → Kin E} {a b : ℝ}

theorem transport_interval (hc : Continuous h) (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasLocal (fun p => (∫ s in a..t, h s) p)
      (fun p => -(α:ℂ) • (h t - h a) p)) {t : ℝ} (ht : t ∈ Icc a b) :
    h t = shift (4/3*(t-a)) (h a) := by
  let z : ℝ → Kin E := fun q => -(α:ℂ) • (h q - h a)
  have hi (q : ℝ) (hq : q ∈ Icc a b) :
      HasLocal (⇑(∫ s in a..q, h s)) (⇑(z q)) :=
    (hd q hq).congr EventuallyEq.rfl (Lp.coeFn_smul (-(α:ℂ)) (h q - h a)).symm
  have hz (q : ℝ) (_ : q ∈ Icc a b) : (4/3 : ℝ) • z q = h a - h q := by
    unfold z
    rw [← Complex.coe_smul, smul_smul, show (((4/3:ℝ):ℂ) * -(α:ℂ)) = -1 by
      norm_num [α], neg_one_smul, neg_sub]
  exact transport_on hc hi hz hab ht

theorem transport (hc : Continuous h) (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasLocal (fun p => (∫ s in a..t, h s) p)
      (fun p => -(α:ℂ) • (h t - h a) p)) :
    h b = shift (4/3*(b-a)) (h a) :=
  transport_interval hc hab hd (right_mem_Icc.mpr hab.le)

#print axioms transport_interval
#print axioms transport

end ADM.Gowdy.VolumeAdvect
