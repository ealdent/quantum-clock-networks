import TorusDefectStar
import TorusSymbol

/-! # The bounded constraint probe cannot connect different sectors -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite (End physical_norm)
open AntiWick.Infinite.Packet (paired scaled scaled_bound scaled_measurable scaled_invariant)
open AntiWick.Infinite.Packet.SymbolTest (test meter block test_continuous test_bound test_invariant)

theorem Regular.radial (j : I) (f : ℝ → Labels → ℝ)
    (hf : ∀ h, Measurable (f h)) {C : ℝ} (hC : ∀ h z, |f h z| ≤ C)
    (hi : ∀ h m, Invariant (AntiWick.Infinite.component m) (f h))
    (hv : ∀ h w, Invariant w (f h)) :
    Regular j (fun h => physical (f h) (hf h) (hC h) (hi h)) := by
  refine ⟨⟨C,Eventually.of_forall fun h => physical_norm _ _ _ _⟩,fun θ => ?_⟩
  refine tendsto_const_nhds.congr fun p => ?_
  unfold deviation
  symm
  apply le_antisymm _ (norm_nonneg (_ : End))
  refine ContinuousLinearMap.opNorm_le_bound (_ : End) le_rfl fun x => ?_
  exact commutator (omitted p.1 j) (θ*p.2) _ (hf p.2) (hC p.2) (hi p.2) (K:=0)
    (fun z => by rw [hv,sub_self,abs_zero]) x

theorem Regular.constraint (t : ℝ) (j m : I) : Regular j (meter t m) := by
  refine Regular.radial j (fun h => scaled (test t m) h)
    (scaled_measurable (test_continuous t m).measurable)
    (scaled_bound (test_bound t m)) (scaled_invariant (test_invariant t m)) ?_
  intro h w v z
  simp only [scaled,test,block,paired,Pi.smul_apply,turn,norm_smul,norm_mul,
    Bargmann.phase_norm,one_mul]

#print axioms Regular.radial
#print axioms Regular.constraint

end ADM.Quantum.TorusAtlas.Clip.Defect
