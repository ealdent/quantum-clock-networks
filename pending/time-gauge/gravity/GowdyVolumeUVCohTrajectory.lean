import GowdyVolumeUVCohSlice

/-! # Log area along every admissible propagation of regular initial data -/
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


variable {V : ℝ → ℝ → Op State} {P : ℝ → ℝ → ℂ}

theorem trajectory (h : Propagates V) (hx : X ∈ prepared s a) (hn : X ≠ 0) (b : ℝ) :
    Tendsto (fun n => read n (V a b X)) atTop (𝓝 (shearScale b)) := by
  obtain ⟨P,hP⟩ := (propagates_iff V).mp h
  simp_rw [phase_invariant (s := s) hP a b _ X]
  exact slice_limit (prepared_in_slice s b (in_slice hx b))
    ((map_ne_zero_iff _ (flow (fun t => s*t) a b).injective).mpr hn)

theorem ordered (h : Propagates V) (hx : X ∈ prepared s a) (hn : X ≠ 0)
    {b c : ℝ} (hbc : b < c) :
    ∀ᶠ n in atTop, read n (V a c X) < read n (V a b X) :=
  (trajectory h hx hn c).eventually_lt (trajectory h hx hn b) (shearScale_anti hbc)

theorem decode (h : Propagates V) (hx : X ∈ prepared s a) (hn : X ≠ 0) (b : ℝ) :
    Tendsto (fun n => -Real.log (16*Real.pi * read n (V a b X))) atTop (𝓝 b) := by
  have he : 16*Real.pi * shearScale b = Real.exp (-b) := by
    unfold shearScale
    field_simp
  have ht := (trajectory h hx hn b).const_mul (16 * Real.pi)
  rw [he] at ht
  simpa using (ht.log (Real.exp_pos _).ne').neg

#print axioms trajectory
#print axioms ordered
#print axioms decode

end ADM.Gowdy.VolumeUV.Coherence
