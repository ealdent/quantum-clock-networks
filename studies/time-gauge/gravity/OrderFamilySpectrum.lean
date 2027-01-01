import OrderFamilyBase

/-! # One finite scalar spectrum for an entire sequence of insertions -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {v w : E} {d : ℝ} {P : ℤ → Prop}

theorem uniform_support (f : ℝ → Output) (s : Finset ℤ) (h : ∀ i, P i → i ∈ s)
    (k : ∀ j, Spectrum d P (fun t => f t j)) :
    Spectrum d (fun _ => True) f := by
  have a (j : ℕ) : ∃ u : ℤ → Values, ∀ t, f t j = ∑ i ∈ s, character d i t • u i := by
    obtain ⟨r,hr,b,e⟩ := k j
    refine ⟨fun i => if i ∈ r then b i else 0,fun t => ?_⟩
    have sub : r ⊆ s := fun i hi => h i (hr i hi)
    rw [←Finset.sum_subset sub (fun i _ o => by simp [o])]
    exact (e t).trans (Finset.sum_congr rfl fun i hi => by simp only [if_pos hi])
  choose u hu using a
  refine ⟨s,by simp,fun i j => u j i,fun t => ?_⟩
  funext j
  rw [Finset.sum_apply]
  exact hu j t

def finite : Submodule ℂ E where
  carrier := {v | Spectrum 1 (fun _ => True) (fun s => view (spin s v))}
  zero_mem' := by
    change Spectrum 1 _ (fun s => view (spin s 0))
    simp only [map_zero]
    exact Spectrum.zero
  add_mem' := by
    intro p q h k
    change Spectrum 1 _ (fun s => view (spin s (p+q)))
    simp only [map_add]
    exact Spectrum.add h k
  smul_mem' := by
    intro b p h
    change Spectrum 1 _ (fun s => view (spin s (b • p)))
    simp only [map_smul]
    exact Spectrum.map h (b • LinearMap.id)

theorem from_spin {i : ℤ} (h : Projection.Eigen spin 1 i v) : v ∈ finite := by
  change Spectrum 1 _ (fun s => view (spin s v))
  simp only [h _,map_smul]
  exact Spectrum.term _ (j := i) trivial

theorem by_spin {M : E → Prop} (h : v ∈ finite)
    (zero : M 0) (add : ∀ {x y}, M x → M y → M (x+y))
    (term : ∀ i w, Projection.Eigen spin 1 i w → M w) : M v :=
  spin_flow.split view faithful (P := fun _ => True) ⊤ (fun _ _ => trivial)
    (p := v) trivial h zero (fun a b => add a b) (fun i _ x _ e => term i x e)

theorem sweep_finite (δ : ℕ → ℤ) (t : ℝ) (h : v ∈ finite) : sweep δ t v ∈ finite := by
  refine by_spin (M := fun p => sweep δ t p ∈ finite) h ?_ ?_ ?_
  · change sweep δ t 0 ∈ finite
    rw [map_zero]; exact finite.zero_mem
  · intro x y hx hy
    rw [map_add]
    exact finite.add_mem hx hy
  · intro i w hw
    apply from_spin (i := i)
    rw [spin_iff]
    intro j
    rw [sweep_at]
    exact (((spin_iff.mp hw) j).comm (fun s => rho_pre s t)).scale _

#print axioms by_spin
#print axioms sweep_finite
#print axioms uniform_support
#print axioms from_spin
end Family
end Order

end ADM.Quantum.Response
