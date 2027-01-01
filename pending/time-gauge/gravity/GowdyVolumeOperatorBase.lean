import GowdyVolumeCurrentCore
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # Signed scale momentum as a linear partial map

The maximal graph uses the almost-everywhere multiplication identity on
the two Hilbert vectors. The restricted graph also requires its first
component to be a finite-band packet divisible by signed scale.
-/
noncomputable section
namespace ADM.Gowdy.VolumeOperator
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeFlow VolumeTrace VolumeCurrent
open ArealFree (W)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {x y z w : Kin E}

theorem unique (h : TimesK x y) (h' : TimesK x w) : y = w := by
  apply Lp.ext
  filter_upwards [h,h'] with k hk hk'
  exact hk.symm.trans hk'

theorem times_zero : TimesK (0 : Kin E) 0 := by
  filter_upwards [Lp.coeFn_zero E 2 (volume : Measure ℝ)] with k hk
  rw [hk,Pi.zero_apply,smul_zero]

theorem symmetric (h : TimesK x y) (h' : TimesK z w) : ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,h'] with k hk hk'
  rw [← hk,← hk',inner_smul_left,inner_smul_right,Complex.conj_ofReal]

private def pairs (D : Submodule ℂ (Kin E)) : Submodule ℂ (Kin E × Kin E) where
  carrier := {p | p.1 ∈ D ∧ TimesK p.1 p.2}
  add_mem' := fun ⟨hx,hr⟩ ⟨hy,hs⟩ => ⟨D.add_mem hx hy,times_add hr hs⟩
  zero_mem' := ⟨D.zero_mem,times_zero⟩
  smul_mem' := fun c _ ⟨hx,hr⟩ => ⟨D.smul_mem c hx,times_smul c hr⟩

private theorem pairs_graph (D : Submodule ℂ (Kin E)) :
    (pairs D).toLinearPMap.graph = pairs D := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ ⟨_,h⟩ he
  change x = 0 at he
  subst x
  exact unique h times_zero

/-- Multiplication by the real variable k on its maximal Hilbert domain. -/
def K (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    LinearPMap ℂ (Kin E) (Kin E) := (pairs ⊤).toLinearPMap

/-- Restriction to the packets used for the volume-current formula. -/
def coreK (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    LinearPMap ℂ (Kin E) (Kin E) := (pairs core).toLinearPMap

theorem graph_iff : (x,w) ∈ (K E).graph ↔ TimesK x w := by
  rw [K,pairs_graph]
  exact ⟨And.right,fun h => ⟨Submodule.mem_top,h⟩⟩

theorem core_graph_iff : (x,w) ∈ (coreK E).graph ↔ x ∈ core ∧ TimesK x w := by
  rw [coreK,pairs_graph]
  rfl

theorem domain_iff : x ∈ (K E).domain ↔ ∃ w, TimesK x w := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr fun _ => graph_iff

theorem core_le : coreK E ≤ K E := by
  apply LinearPMap.le_of_le_graph
  rintro ⟨x,w⟩ hw
  exact graph_iff.mpr (core_graph_iff.mp hw).2

theorem core_domain : (coreK E).domain = core := by
  ext x
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨w,hw⟩
    exact (core_graph_iff.mp hw).1
  intro hx
  obtain ⟨z,hz,R,hR,hb,hb'⟩ := hx
  obtain ⟨w,hw,_⟩ := multiply hR hb
  exact ⟨w,core_graph_iff.mpr ⟨⟨z,hz,R,hR,hb,hb'⟩,hw⟩⟩

theorem dense_domain : Dense ((K E).domain : Set (Kin E)) := by
  refine core_dense.mono ?_
  intro x hx
  change x ∈ core at hx
  rw [← core_domain] at hx
  obtain ⟨w,hw⟩ := LinearPMap.mem_domain_iff.mp hx
  exact domain_iff.mpr ⟨w,(core_graph_iff.mp hw).2⟩

theorem formal : (K E).IsFormalAdjoint (K E) := by
  have h (x : (K E).domain) : TimesK x.val (K E x) :=
    graph_iff.mp ((K E).mem_graph_iff.mpr ⟨x,rfl,rfl⟩)
  exact fun x y => symmetric (h x) (h y)

#print axioms unique
#print axioms times_zero
#print axioms symmetric
#print axioms K
#print axioms coreK
#print axioms graph_iff
#print axioms core_graph_iff
#print axioms domain_iff
#print axioms core_le
#print axioms core_domain
#print axioms dense_domain
#print axioms formal

end ADM.Gowdy.VolumeOperator
