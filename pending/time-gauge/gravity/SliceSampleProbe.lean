import SliceSampleTest

/-! # The lifted convergence holds through products of coefficients and directional generators -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Sample
open Pair Shift Hardy
variable {f : Frame} {S : Finset X} {V' : Surface → Surface}
variable {Z W : ℕ → ↥(domain f S Space)} {Ψ Φ : ↥(domain f S H)}

theorem Approaches.at_eval (hz : Approaches Z Ψ) (A : Surface) :
    Tendsto (fun n => (Z n).val A - lift n (Ψ.val A)) atTop (𝓝 0) := by
  simpa only [raise_apply,atSurface,LinearMap.coe_mk,AddHom.coe_mk] using hz (atSurface f S A)

theorem Approaches.diff (hz : Approaches Z Ψ) (hw : Approaches W Φ) :
    Approaches (fun n => Z n - W n) (Ψ-Φ) := by
  intro p
  have ht := (hz p).sub (hw p)
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  simp only [map_sub]
  abel

theorem Approaches.scale (hz : Approaches Z Ψ) (c : ℂ) :
    Approaches (fun n => c • Z n) (c • Ψ) := by
  intro p
  have ht := (hz p).const_smul c
  rw [smul_zero] at ht
  exact ht.congr fun n => by simp only [map_smul,smul_sub]

theorem Approaches.total {ι : Type*} [Fintype ι] {T : ℕ → ι → ↥(domain f S Space)}
    {V : ι → ↥(domain f S H)} (h : ∀ i, Approaches (fun n => T n i) (V i)) :
    Approaches (fun n => ∑ i, T n i) (∑ i, V i) := by
  intro p
  have ht := tendsto_finset_sum Finset.univ (fun i _ => h i p)
  simpa only [Finset.sum_const_zero,map_sum,Finset.sum_sub_distrib] using ht

theorem Approaches.direction (hz : Approaches Z Ψ) (h : ℝ) (hv : Direction f S V') :
    Approaches (fun n => generator Space h hv (Z n)) (generator H h hv Ψ) :=
  fun p => hz (p.before h hv)

theorem Approaches.apply_fiber {D : Op Space} {A : Op H}
    (hz : Approaches Z Ψ) (hc : Approx D A) :
    Approaches (fun n => post f S D (Z n)) (post f S A Ψ) := by
  intro p
  have he := ((D.continuous.tendsto _).comp (hz p)).add (hc.strong (p.read H Ψ))
  rw [map_zero,zero_add] at he
  refine he.congr fun n => ?_
  simp only [Function.comp_apply,p.natural,map_sub,raise_apply,sub_add_sub_cancel]

theorem Approaches.vanish (hz : Approaches Z 0) (p : Probe f S) :
    Tendsto (fun n => p.read Space (Z n)) atTop (𝓝 0) := by
  simpa only [map_zero,sub_zero] using hz p

#print axioms Approaches.at_eval
#print axioms Approaches.diff
#print axioms Approaches.scale
#print axioms Approaches.total
#print axioms Approaches.direction
#print axioms Approaches.apply_fiber
#print axioms Approaches.vanish

end Sample

end ADM.Slice
