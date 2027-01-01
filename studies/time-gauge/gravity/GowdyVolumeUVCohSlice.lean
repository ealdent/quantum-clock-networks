import GowdyVolumeUVCohLimit
import GowdyVolumeUVGeoArea
import GowdyVolumeUVInfer

/-! # Disjoint instantaneous domains and independence of the momentum phase -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Coherence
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
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


open Product (entry entry_ket entry_le entry_inner)
variable {x y z w : Radiation} {n : ℕ}

open ArealEnergy (integrable_norm_sq integral_norm_sq)
variable {X Y Z : State}


def slice (s b : ℝ) := {X : State | ∃ Y, (frame b X,Y) ∈ instantaneous s b}
def prepared (s b : ℝ) := {X : State | frame b X ∈ allData s b}

theorem prepared_dense (s b : ℝ) : Dense (prepared s b) :=
  (allData_dense s b).preimage (frame b).toHomeomorph.isOpenMap

theorem prepared_in_slice (s b : ℝ) : prepared s b ⊆ slice s b :=
  by
    intro X h
    change frame b X ∈ allData s b at h
    have hd := (mem_allData.mp h) b
    exact ⟨_,differentiable_row_at hd⟩

theorem in_slice {X : State} (hx : X ∈ prepared s a) (b : ℝ) :
    flow (fun t => s*t) a b X ∈ prepared s b := by
  have h := (orbit_mem s a b (frame a X)).mpr hx
  rwa [orbit,inFrame_apply,LinearIsometryEquiv.symm_apply_apply] at h

theorem slice_limit (hx : X ∈ slice s b) (hn : X ≠ 0) :
    Tendsto (fun n => read n X) atTop (𝓝 (shearScale b)) := by
  obtain ⟨Y,hY⟩ := hx
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    read_limit hY ((map_ne_zero_iff _ (frame b).injective).mpr hn)

theorem slice_unique {s' : ℝ} (ha : X ∈ slice s a) (hb : X ∈ slice s' b) (hn : X ≠ 0) :
    a = b :=
  shearScale_anti.injective (tendsto_nhds_unique (slice_limit ha hn) (slice_limit hb hn))

theorem phase_free (n : ℕ) (x : Radiation) {c : ℂ} (hc : ‖c‖ = 1) :
    modeValue n (c • x) (c • x) = modeValue n x x := by
  rw [modeValue,modeValue,map_smul,inner_smul_left,inner_smul_right,← mul_assoc (conj c),
    mul_comm (conj c),Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
  simp

variable {V : ℝ → ℝ → Op State} {P : ℝ → ℝ → ℂ}

theorem phase_invariant (h : Realizes V P) (a b : ℝ) (n : ℕ) (X : State) :
    read n (V a b X) = read n (flow (fun t => s*t) a b X) := by
  have hp : ∀ᵐ k : ℝ, ‖V a b X k‖ = ‖flow (fun t => s*t) a b X k‖ ∧
      modeValue n (V a b X k) (V a b X k) =
      modeValue n (flow (fun t => s*t) a b X k) (flow (fun t => s*t) a b X k) := by
    filter_upwards [h.action a b X,h.unit a,h.unit b,flow_ae (fun t => s*t) a b X]
      with k hk ha hb he
    have ht : ‖P b k * conj (P a k)‖ = 1 := by rw [norm_mul,RCLike.norm_conj,ha,hb,one_mul]
    rw [hk,he,phase_free _ _ ht,phase_free _ _ (phase_norm _),norm_smul,norm_smul,ht,phase_norm]
    exact ⟨rfl,rfl⟩
  unfold read output mass
  congr 1
  · exact integral_congr_ae (hp.mono fun k hk => by dsimp only; rw [hk.2])
  · exact integral_congr_ae (hp.mono fun k hk => by dsimp only; rw [hk.1])

#print axioms prepared_dense
#print axioms prepared_in_slice
#print axioms in_slice
#print axioms slice_limit
#print axioms slice_unique
#print axioms phase_free
#print axioms phase_invariant

end ADM.Gowdy.VolumeUV.Coherence
