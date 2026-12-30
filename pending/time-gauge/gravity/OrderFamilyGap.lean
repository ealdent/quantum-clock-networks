import OrderFamilyRemainder

/-! # A lower grade cannot be hidden in higher powers even modulo specialization -/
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
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

theorem gap {V : Type} [AddCommGroup V] [Module ℂ V] {x : V} (lt : k < n)
    (h : Spectrum (-1/3) (fun i => n ≤ i) (fun t => amp k t • x)) : x = 0 := by
  obtain ⟨s,hs,a,e⟩ := h
  induction s using Finset.strongInductionOn generalizing a x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simpa only [amp,char_origin,one_smul,Finset.sum_empty] using e 0
    have hkj := lt.trans_le (hs j hj)
    let c := amp k 1 - amp j 1
    have hc : c ≠ 0 := sub_ne_zero.mpr (char_distinct (by norm_num) hkj.ne)
    suffices u : c • x = 0 from (smul_eq_zero.mp u).resolve_left hc
    apply ih (s.erase j) (Finset.erase_ssubset hj) (fun i hi => hs i (Finset.mem_of_mem_erase hi))
      (fun i => (amp i 1 - amp j 1) • a i)
    intro t
    have f : amp k t • (c • x) = amp k (t+1) • x - amp j 1 • amp k t • x := by
      rw [amp,amp,char_translation]
      unfold c amp
      module
    simp only [f,e,Finset.smul_sum,←Finset.sum_sub_distrib]
    rw [←Finset.add_sum_erase _ _ hj]
    simp only [amp,char_translation,smul_smul,sub_smul,smul_sub]
    simp only [mul_comm (character (-1/3) j 1),sub_self,zero_add]

theorem Small.spectrum (h : Small S n p) :
    Spectrum (-1/3) (fun i => n ≤ i) (fun t => S.null.mkQ (sweep S.base t p)) := by
  induction h with
  | discard h =>
    have e (t : ℝ) : S.null.mkQ (sweep S.base t _) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (S.sweep_null t _ h)
    simp only [e]
    exact Spectrum.zero
  | term d g =>
    simp only [g.eigen _,map_smul]
    exact Spectrum.term _ d
  | add _ _ u v =>
    simp only [map_add]
    exact u.add v

theorem Block.separated (h : Block S k p) (e : Small S n p) (lt : k < n) : p ∈ S.null := by
  have b := e.spectrum
  simp only [h.eigen _,map_smul] at b
  exact (Submodule.Quotient.mk_eq_zero _).mp (gap lt b)

#print axioms gap
#print axioms Small.spectrum
#print axioms Block.separated
end Family
end Order

end ADM.Quantum.Response
