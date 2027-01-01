import DeSitterPhysicalRegroup
import DeSitterPhysicalEvolution

/-! # Exact equivalence to the singly indexed evolution, including phases -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open Grouping

variable (e : Catalog)

def interleaved : Enumeration := (Nat.divModEquiv 2).trans (reindex e)

theorem interleaved_number (i : ℕ) (b : Fin 2) :
    waveNumber (interleaved e) (2*i+b.val) = k e i := by
  have h : 2*i + b.val = (Nat.divModEquiv 2).symm (i,b) := by
    change 2*i+b.val = i*2+b.val
    rw [Nat.mul_comm]
  rw [h,waveNumber,interleaved,Equiv.trans_apply,Equiv.apply_symm_apply,reindex_freq]

theorem regroup_vacuum : regroup Fock.vacuumKet = Physical.vacuumKet :=
  regroup_ket (Product.reference Position.h)

private theorem regroup_ext {A : DeSitter.Unitary} {B : Op}
    (h : ∀ f : Single, regroup (A (Product.ket f)) = B (Product.ket (bundle f)))
    (x : Sector) : regroup (A x) = B (regroup x) := by
  refine Product.induction (P := fun y => regroup (A y) = B (regroup y)) x
    (isClosed_eq (regroup.continuous.comp A.continuous) (B.continuous.comp regroup.continuous))
    (fun f => by dsimp only; rw [h,regroup_ket]) (by simp) ?_ ?_
  · intro a b ha hb
    rw [map_add,map_add,map_add,map_add,ha,hb]
  · intro c a ha
    rw [map_smul,map_smul,map_smul,map_smul,ha]

/-- The sine and cosine displacements have precisely slots 2i and 2i+1. -/
theorem regroup_local (i : ℕ) (z : Weyl.Label) (x : Sector) :
    regroup (Fock.Local (2*i) z.q z.p (Fock.Local (2*i+1) z.r z.s x)) =
      Physical.Local i z (regroup x) := by
  apply regroup_ext (A := (Fock.Local (2*i+1) z.r z.s).trans (Fock.Local (2*i) z.q z.p))
    (B := Physical.Local i z)
  intro f
  rw [LinearIsometryEquiv.trans_apply,Fock.Local,Fock.Local,Physical.Local,Product.site_ket,
    Product.site_ket,regroup_ket,Product.site_ket]
  apply congrArg Product.ket
  apply Subtype.ext
  funext j
  simp only [bundle_val,Product.change_apply,Finset.mem_singleton]
  by_cases he : j = i
  · subst j
    simp [Weyl.W₂,Weyl.pair_ket₂]
  · simp [he,show 2*j ≠ 2*i+1 by omega,show 2*j+1 ≠ 2*i by omega]

variable (c t : ℝ)

theorem plane_eq (i : ℕ) (b : Fin 2) :
    DeSitter.plane (interleaved e) c t (2*i+b.val) = one e c t i := by
  have hm : DeSitter.column (interleaved e) c t (2*i+b.val) = column e c t i := by
    rw [DeSitter.column,interleaved_number,column_eq]
  have hu (M N : Step) (he : M = N) (h : M.det = 1) (h' : N.det = 1) :
      Weyl.U M h = Weyl.U N h' := by subst N; rfl
  unfold one DeSitter.plane Fock.plane
  exact hu _ _ hm _ _

theorem regroup_cutoff (n : ℕ) (x : Sector) :
    regroup (Product.cutoff Position.h (DeSitter.plane (interleaved e) c t) (2*n) x) =
      Product.cutoff Position₂.h (two e c t) n (regroup x) := by
  apply regroup_ext
  intro f
  rw [Product.cutoff_ket,regroup_ket,Product.cutoff_ket]
  apply congrArg Product.ket
  apply Subtype.ext
  funext i
  simp only [bundle_val,Product.change_apply,Finset.mem_range]
  have h₀ : DeSitter.plane (interleaved e) c t (2*i) = one e c t i := plane_eq e c t i 0
  have h₁ : DeSitter.plane (interleaved e) c t (2*i+1) = one e c t i := plane_eq e c t i 1
  simp only [show 2*i < 2*n ↔ i < n by omega,show 2*i+1 < 2*n ↔ i < n by omega,h₀,h₁]
  split <;> simp only [two,Weyl.pair_ket₂]

theorem regroup_prepare (x : Sector) :
    regroup (DeSitter.prepare (interleaved e) c t x) = prepare e c t (regroup x) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hl := regroup.continuous.continuousAt.tendsto.comp
    ((Product.implement_tendsto _ _ (DeSitter.allowed (interleaved e) c t) x).comp ht)
  exact tendsto_nhds_unique (hl.congr' (Eventually.of_forall (fun n => regroup_cutoff e c t n x)))
    (Product.implement_tendsto _ _ (allowed e c t) (regroup x))

theorem regroup_state :
    regroup (vacuum (interleaved e) c t) = (state e c t).val := by
  rw [vacuum,regroup_prepare,regroup_vacuum,state_val]

theorem regroup_evolution (s : ℝ) (x : Sector) :
    regroup (DeSitter.evolution (interleaved e) c s t x) = evolve e c s t (regroup x) := by
  have h : regroup ((DeSitter.prepare (interleaved e) c s).symm x) =
      (prepare e c s).symm (regroup x) := by
    apply (prepare e c s).injective
    rw [← regroup_prepare,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  rw [DeSitter.evolution,evolve,Product.between,Product.between,
    LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,regroup_prepare,h]

theorem restricted_model (s : ℝ) (x : fixed e) :
    DeSitter.evolution (interleaved e) c s t (regroup.symm x.val) =
      regroup.symm (evolution e c s t x).val := by
  apply regroup.injective
  rw [regroup_evolution,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply,evolution_val]

#print axioms regroup_local
#print axioms regroup_cutoff
#print axioms regroup_prepare
#print axioms regroup_state
#print axioms regroup_evolution
#print axioms restricted_model

end ADM.Quantum.HJ.Flow.DeSitter.Torus
