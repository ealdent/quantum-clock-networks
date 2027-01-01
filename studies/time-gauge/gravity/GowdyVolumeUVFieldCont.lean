import GowdyVolumeUVFieldContBase
import GowdyVolumeUVFieldLaw

/-! # Finite record probabilities depend continuously on area and state -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

theorem continuous_port (n : ℕ) (e : Bool) :
    Continuous (fun p : ℝ × State => Binary.port (observable p.1 n) e p.2) := by
  simp only [Binary.port_apply]
  exact (continuous_snd.add ((observable_joint n).const_smul (Binary.sign e))).const_smul
    (1/2 : ℝ)

theorem continuous_branch (N : ℕ) (e : Fin N → Bool) :
    Continuous (fun p : ℝ × State => Binary.branch (observable p.1) N e p.2) := by
  induction N with
  | zero =>
    simp only [Binary.branch, ContinuousLinearMap.one_apply]
    exact continuous_snd
  | succ N ih =>
    have hc : Continuous (fun p : ℝ × State =>
        (p.1, Binary.port (observable p.1 N) (e (Fin.last N)) p.2)) :=
      continuous_fst.prodMk (continuous_port N (e (Fin.last N)))
    simpa only [Binary.branch, ContinuousLinearMap.mul_apply, Function.comp_def]
      using (ih (Fin.init e)).comp hc

theorem continuous_born (N : ℕ) (e : Fin N → Bool) :
    Continuous (fun p : ℝ × State => (instrument p.1 N).born p.2 e) := by
  simp only [Single.Instrument.born, instrument, Binary.joint]
  exact (continuous_branch N e).norm.pow 2

theorem continuous_mass (N : ℕ) (S : Finset (Fin N → Bool)) :
    Continuous (fun p : ℝ × State => (instrument p.1 N).mass p.2 S) := by
  simp only [Single.Instrument.mass]
  exact continuous_finset_sum S fun e _ => continuous_born N e

theorem continuous_law_finite (N : ℕ) (S : Finset (Fin N → Bool)) :
    Continuous (fun p : ℝ × State => (law p.1 p.2).real {ω | Bits.prefix N ω ∈ S}) := by
  simp only [law_finite]
  exact continuous_mass N S

theorem measurable_mass (N : ℕ) (S : Finset (Fin N → Bool)) :
    @Measurable (ℝ × State) ℝ (borel _) _ (fun p => (instrument p.1 N).mass p.2 S) := by
  letI : MeasurableSpace (ℝ × State) := borel _
  letI : BorelSpace (ℝ × State) := ⟨rfl⟩
  exact (continuous_mass N S).measurable

theorem measurable_law_finite (x : State) (N : ℕ) (S : Finset (Fin N → Bool)) :
    Measurable (fun b : ℝ => (law b x).real {ω | Bits.prefix N ω ∈ S}) := by
  have hx : Continuous (fun b : ℝ => (b,x)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using ((continuous_law_finite N S).comp hx).measurable

#print axioms continuous_port
#print axioms continuous_branch
#print axioms continuous_born
#print axioms continuous_mass
#print axioms continuous_law_finite
#print axioms measurable_mass
#print axioms measurable_law_finite

end ADM.Gowdy.VolumeUV.Field
