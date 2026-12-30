import OrderSpectrum

/-! # Dilation separates grades inside the invariant algebraic domain -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Projection
variable {V F : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]

def Eigen (T : ℝ → Module.End ℂ V) (d : ℝ) (j : ℤ) (p : V) :=
  ∀ t, T t p = character d j t • p

variable {T : ℝ → Module.End ℂ V} {d : ℝ} {i j : ℤ} {p q : V}

theorem Eigen.scale (h : Eigen T d i p) (b : ℂ) : Eigen T d i (b • p) := by
  intro t
  rw [map_smul,h t,smul_comm]

theorem Eigen.add (h : Eigen T d i p) (k : Eigen T d i q) : Eigen T d i (p+q) := by
  intro t
  rw [map_add,h t,k t,smul_add]

structure Flow (T : ℝ → Module.End ℂ V) (d : ℝ) : Prop where
  unit : T 0 = 1
  add : ∀ s t, T (s+t) = T s * T t
  nonzero : d ≠ 0

variable (view : V →ₗ[ℂ] F) (faithful : Function.Injective view)
variable (h : Flow T d) (W : Submodule ℂ V) (hw : ∀ p ∈ W, T 1 p ∈ W)

include h hw faithful in
theorem Flow.extract (s : Finset ℤ) (hi : i ∈ s) (a : ℤ → F)
    (hp : p ∈ W) (e : ∀ t, view (T t p) = ∑ j ∈ s, character d j t • a j) :
    ∃ q ∈ W, Eigen T d i q ∧ view q = a i := by
  induction s using Finset.strongInductionOn generalizing a p with
  | _ s ih =>
    by_cases t : ∀ j ∈ s, j = i
    · have hs : s = {i} := Finset.ext fun j => by
        rw [Finset.mem_singleton]
        exact ⟨t j,fun k => k.symm ▸ hi⟩
      simp only [hs,Finset.sum_singleton] at e
      have v := e 0
      rw [h.unit,Module.End.one_apply,char_origin,one_smul] at v
      refine ⟨p,hp,fun u => faithful ?_,v⟩
      rw [e,map_smul,v]
    push_neg at t
    obtain ⟨j,hj,hji⟩ := t
    let y := T 1 p - character d j 1 • p
    let b (k : ℤ) := (character d k 1 - character d j 1) • a k
    have hy : y ∈ W := W.sub_mem (hw p hp) (W.smul_mem _ hp)
    have f (t : ℝ) : view (T t y) = ∑ k ∈ s.erase j, character d k t • b k := by
      rw [show T t y = T (t+1) p - character d j 1 • T t p by
        rw [h.add,Module.End.mul_apply]; exact (map_sub _ _ _).trans (by rw [map_smul])]
      rw [map_sub,map_smul,e,e,Finset.smul_sum,←Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ hj]
      simp only [char_translation,b,smul_smul,sub_smul,smul_sub]
      simp only [mul_comm (character d j 1),sub_self,zero_add]
    obtain ⟨w,hw',he,ev⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
      (Finset.mem_erase.mpr ⟨Ne.symm hji,hi⟩) b hy f
    let x := character d i 1 - character d j 1
    have hx : x ≠ 0 := sub_ne_zero.mpr (char_distinct h.nonzero hji.symm)
    refine ⟨x⁻¹ • w,W.smul_mem _ hw',he.scale _,?_⟩
    rw [map_smul,ev]
    exact inv_smul_smul₀ hx (a i)

variable {T : ℝ → Module.End ℂ V} {d : ℝ} {P : ℤ → Prop} {p : V}

include faithful in
theorem Flow.split (h : Flow T d) (W : Submodule ℂ V) (hw : ∀ p ∈ W, T 1 p ∈ W)
    (hp : p ∈ W) (e : Spectrum d P (fun t => view (T t p)))
    {R' : V → Prop} (zero : R' 0) (add : ∀ {v w}, R' v → R' w → R' (v+w))
    (term : ∀ i, P i → ∀ v ∈ W, Eigen T d i v → R' v) : R' p := by
  obtain ⟨s,hs,a,e⟩ := e
  have k : ∀ i, ∃ v, i ∈ s → v ∈ W ∧ Eigen T d i v ∧ view v = a i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨v,hv,k,l⟩ := h.extract view faithful W hw s hi a hp e
      exact ⟨v,fun _ => ⟨hv,k,l⟩⟩
    · exact ⟨0,fun b => (hi b).elim⟩
  choose v hv using k
  have f : p = ∑ i ∈ s, v i := by
    apply faithful
    have b := e 0
    simp only [h.unit,Module.End.one_apply,char_origin,one_smul] at b
    rw [b,map_sum]
    exact Finset.sum_congr rfl fun i hi => (hv i hi).2.2.symm
  rw [f]
  exact Finset.sum_induction v R' (fun _ _ => add) zero fun i hi =>
    term i (hs i hi) _ (hv i hi).1 (hv i hi).2.1

#print axioms Flow.extract
#print axioms Flow.split
end Projection
end Order

end ADM.Quantum.Response
