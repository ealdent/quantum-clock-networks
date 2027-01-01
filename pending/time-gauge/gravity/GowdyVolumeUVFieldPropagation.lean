import GowdyVolumeUVFieldComm
import GowdyVolumeUVInfer

/-! # The full law is common to all propagators implementing the local action -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

variable {V : ℝ → ℝ → Op State}

theorem mass_invariant (hV : Propagates V) (a b : ℝ) (x : State)
    (S : Finset (Fin N → Bool)) :
    (instrument b N).mass (V a b x) S =
      (instrument b N).mass (flow (fun _ => 0) a b x) S := by
  obtain ⟨p,hp⟩ := (propagates_iff V).mp hV
  let F := flow (fun _ => 0) a b
  let J := F.symm.trans (V a b)
  have hJ (z : State) : ∀ᵐ k : ℝ, J z k = (p b k * conj (p a k)) • z k := by
    filter_upwards [hp.action a b (F.symm z),flow_ae (fun _ => 0) a b (F.symm z)]
      with k hv ht
    change F (F.symm z) k = _ at ht
    rw [F.apply_symm_apply,sub_self,mul_zero,phase_zero,one_smul] at ht
    change V a b (F.symm z) k = _
    rw [hv,← ht]
  have hj : J (F x) = V a b x := by rw [show J (F x) = V a b (F.symm (F x)) from rfl,
    F.symm_apply_apply]
  rw [← hj]
  exact mass_comm b J (scalar_comm hJ b) (F x) S

theorem uniform_propagation (hV : Propagates V) (a : ℝ) {K : Set State} {J : Set ℝ}
    (hK : IsCompact K) (hJ : IsCompact J) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ x ∈ K, ∀ b ∈ J, risk b ε N (V a b x) < δ := by
  filter_upwards [uniform_history (history (r := fun _ => 0) continuous_const)
    a hK hJ hε hδ] with N hn x hx b hb
  unfold risk
  rw [mass_invariant hV]
  exact hn x hx b hb

#print axioms mass_invariant
#print axioms uniform_propagation

end ADM.Gowdy.VolumeUV.Field
