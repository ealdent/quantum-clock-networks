import KineticOrder
import FrozenLower
import WaveOrder

/-! # When the joint polynomial kernel is zero

The potential has to change in at least one direction at each
configuration for at least one of the generators. The choice may
depend on the configuration. Under this condition a common invariant
subspace of bounded polynomial order is zero. -/

noncomputable section
namespace Wheeler.Calculus
open Poly Domain
variable {Q L V P ι : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
variable {C : Calculus Q L V P} {k : ℕ} {F : Poly L}

theorem Locality.potential_below (d : C.Locality) (n : C.Normal) (hn : n.Differential)
    (hf : C.Below k F) (hh : C.Below k (Poly.H n.N n.U F)) :
    C.Below k (.mul (.atom n.U) F) := by
  have hk : C.Below k (kin n.N F) := d.zero_kinetic (d.zero_next hf) hn
  apply (hh.add hk).congr d
  intro q
  simp only [val, Poly.H, ev_add, ev_mul, ev_lit]
  ring

/-- A pointwise test on the collection of multiplication potentials. -/
def Detects (n : ι → C.Normal) : Prop :=
  ∀ q, ∃ i w, C.dirAt q w (n i).U ≠ 0

variable (n : ι → C.Normal)

theorem Locality.reduce_real (d : C.Locality)
    (hd : ∀ i, (n i).Differential) (ht : Detects n)
    (hf : C.Below (k+1) F) (hh : ∀ i, C.Below (k+1) (Poly.H (n i).N (n i).U F)) :
    C.Below k F := by
  intro q
  obtain ⟨i,w,hw⟩ := ht q
  exact C.lower_order q (n i).U F k w hw (hf q) (d.potential_below _ (hd i) hf (hh i) q)


theorem Locality.reduce (d : C.Locality) (hd : ∀ i, (n i).Differential) (ht : Detects n)
    {f : Wave C.value} (hf : f ∈ C.layer (k+1))
    (hh : ∀ i, H d (n i) f ∈ C.layer (k+1)) : f ∈ C.layer k := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ f
  rw [d.mem_layer] at hf ⊢
  simp only [H_wave, d.mem_layer] at hh
  exact ⟨d.reduce_real n hd ht hf.1 (fun i => (hh i).1),
    d.reduce_real n hd ht hf.2 (fun i => (hh i).2)⟩

variable (d : C.Locality) (hd : ∀ i, (n i).Differential) (ht : Detects n)
include hd ht

/-- No eigenvector, with arbitrary eigenvalues, is a nonzero wave in
the polynomial domain. -/
theorem Locality.no_eigen {f : Wave C.value} {r : ι → ℂ}
    (h : ∀ i, H d (n i) f = r i • f) : f = 0 := by
  obtain ⟨m,hm⟩ := d.exhaust f
  induction m with
  | zero => rwa [C.layer_zero] at hm
  | succ m ih =>
    apply ih
    apply d.reduce n hd ht hm
    intro i
    rw [h]
    exact Submodule.smul_mem _ _ hm

theorem Locality.joint_zero {f : Wave C.value}
    (h : ∀ i, H d (n i) f = 0) : f = 0 :=
  d.no_eigen n hd ht (r := fun _ => 0) (by simpa only [zero_smul])

theorem Locality.no_bounded_invariant (W : Submodule ℂ (Wave C.value))
    (hb : W ≤ C.layer k)
    (hi : ∀ i f, f ∈ W → H d (n i) f ∈ W) : W = ⊥ := by
  induction k with
  | zero => rw [C.layer_zero] at hb; exact bot_unique hb
  | succ k ih => exact ih (fun f hf => d.reduce n hd ht (hb hf) (fun i => hb (hi i f hf)))

theorem Locality.no_finite_invariant (W : Submodule ℂ (Wave C.value))
    (hw : W.FG) (hi : ∀ i f, f ∈ W → H d (n i) f ∈ W) : W = ⊥ := by
  obtain ⟨_,hb⟩ := d.finite_layer W hw
  exact d.no_bounded_invariant n hd ht W hb hi

#print axioms Locality.reduce
#print axioms Locality.joint_zero
#print axioms Locality.no_eigen
#print axioms Locality.no_finite_invariant
end Wheeler.Calculus
