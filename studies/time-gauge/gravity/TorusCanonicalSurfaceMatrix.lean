import TorusCanonicalSurfaceEntry

/-! # The finite transition rule agrees exactly with the Hilbert-space generator -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

open scoped Classical
open ADM.Slice.WaveSharp (Momentum)
open ADM.Slice.WaveSharp.Particles (amp)
open Fock (incl embed slots WaveMode)
open Fock.Convention (convert V VCore packet packet_sum packet_zero)
open Fock.Bounded (project project_entry)
open AntiWick (basis basis_left)
open ADM.Slice.WaveSharp.Particles (term trunc_apply eval_continuous raise_apply
  lower_apply field_limit)

theorem term_eq (A : Fock.Mode → ℂ) (n : ℕ) (μ : Fock.Occ) (ν : Multiset WaveMode)
    (k : Momentum) :
    term (Fock.reindex A) k (Fock.vector (project n (waveBasis ν))) μ =
      entryTerm A n μ (slots ν) k := by
  simp only [term,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    raise_apply,lower_apply]
  have hk (σ : Fock.Occ) :
      Fock.j (Fock.vector (project n (waveBasis ν))) σ = cutKet n (slots ν) σ :=
    cutKet_eq n ν σ
  unfold entryTerm
  erw [hk,hk]
  rfl

theorem field_eq (A : Fock.Mode → ℂ) (ha : Summable (fun k => ‖A k‖^2))
    (n : ℕ) (μ : Fock.Occ) (ν : Multiset WaveMode) :
    Fock.j (Fock.field A ha (Fock.vector (project n (waveBasis ν)))) μ =
      ∑ k ∈ μ.toFinset ∪ (slots ν).toFinset, entryTerm A n μ (slots ν) k := by
  have h := ((eval_continuous μ).tendsto _).comp
    (field_limit (Fock.reindex_sum ha) (Fock.vector (project n (waveBasis ν))))
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (μ.toFinset ∪ (slots ν).toFinset)] with L hL
  simp only [Function.comp_apply,trunc_apply,lp.coeFn_sum,Finset.sum_apply,term_eq]
  exact Finset.sum_subset hL (fun _ _ hk => entryTerm_zero A n μ (slots ν) hk)

/-- Each chart matrix element is a finite sum over the union of its two
occupations. All other signed modes have rigorously zero contribution. -/
theorem Source.matrix (q : Source) (n : ℕ) (μ ν : Multiset WaveMode) :
    ⟪waveBasis μ,convert (q.field n) (waveBasis ν)⟫_ℂ = entry q.array n μ ν := by
  rw [q.chart_field,← incl.inner_map_map,waveBasis_apply μ,Fock.tower_basis,basis_left,
    Fock.Bounded.B_apply,project_entry,entry]
  split
  · exact field_eq (packet q.array) (packet_sum q.sum) n (slots μ) ν
  rfl

#print axioms field_eq
#print axioms Source.matrix
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
