import TorusQuantumGrow

/-! # Exact comparison of normalized matrix entries across cutoffs and chart centers -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 990000

variable {S T : Finset Site} {s t c r : ℝ} (b : ScaleTT.Frame) (ρ : Width)

variable (u : TorusModuli.Chart S s c) (v : TorusModuli.Chart T t c) (k : S ⊆ T)

theorem kernel_cutoff (hu : Inside s u.t ((r,0,0) : Input S))
    (hv : Inside t v.t ((r,0,0) : Input T)) :
    kernel b ρ v ∘ raise (modeIn k) =ᶠ[𝓝 (origin r)] kernel b ρ u := by
  have hd : ∀ᶠ z in 𝓝 (origin r), Inside s u.t (decode b ρ S z) :=
    (decode b ρ S).continuous.continuousAt.eventually (by rw [decode_origin]; exact hu.nhds)
  have he : ∀ᶠ z in 𝓝 (origin r), Inside t v.t (decode b ρ T (raise (modeIn k) z)) :=
    ((decode b ρ T).continuous.comp (raise (modeIn k)).continuous).continuousAt.eventually
      (by rw [Function.comp_apply,raise_origin,decode_origin]; exact hv.nhds)
  filter_upwards [hd,he] with z hz hy
  have hh := H_eq_of_fields v u hy hz rfl
    (by rw [decode_grow]; exact field_grow k _)
    (by rw [decode_grow]; exact field_grow k _)
  rw [Function.comp_apply,kernel,kernel,hh,radial,radial,normSq_raise]

theorem matrix_cutoff (hu : Inside s u.t ((r,0,0) : Input S))
    (hv : Inside t v.t ((r,0,0) : Input T)) (μ ν : Occ S) :
    matrix b ρ v r (μ.map (modeIn k)) (ν.map (modeIn k)) = matrix b ρ u r μ ν :=
  entry_raise_germ (modeIn k) μ ν (kernel_origin_smooth b ρ v hv)
    (kernel_cutoff b ρ u v k hu hv)

theorem matrix_independent (w : TorusModuli.Chart S t c)
    (hu : Inside s u.t ((r,0,0) : Input S)) (hw : Inside t w.t ((r,0,0) : Input S))
    (μ ν : Occ S) : matrix b ρ u r μ ν = matrix b ρ w r μ ν := by
  have e : (modeIn (Finset.Subset.refl S) : Mode S → Mode S) = id :=
    funext modeIn_refl
  simpa only [e,Multiset.map_id] using matrix_cutoff b ρ w u (Finset.Subset.refl S) hw hu μ ν

#print axioms kernel_cutoff
#print axioms matrix_cutoff
#print axioms matrix_independent

end ADM.Quantum.TorusQuantum
