import DiffJetLeading
import DiffJetShears

/-! # Computing the last coordinate and testing equality through order three -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

namespace Sharp

theorem first_jet (a : ℝ) : Same 3 (0:Point) (lift (first a)) id := by
  let r := fun t : ℝ => Real.sin t ^ 4
  have hr : ContDiff ℝ 3 r := Real.contDiff_sin.pow _
  have he : Same 3 0 r (fun _ => 0) := by
    intro i hi
    apply ContinuousMultilinearMap.ext
    intro v
    have ee : iteratedDeriv i r 0 = 0 := quartic_lower (by omega)
    have ez : iteratedDeriv i (fun _ : ℝ => (0:ℝ)) 0 = 0 := by
      by_cases h : i = 0
      · subst i; rfl
      rw [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_const_of_ne h]
      rfl
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,ee,ez]
  let p : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let L : ℝ →L[ℝ] Point := (ContinuousLinearMap.id ℝ ℝ).smulRight (a • TorusSpace.axis 1)
  have he' : Same 3 (p 0) r (fun _ => 0) := by rw [map_zero]; exact he
  have e := he'.pre (f := ⇑p) (x := (0:Point)) hr.contDiffAt contDiffAt_const
    p.contDiff.contDiffAt
  have e' := e.post (g := ⇑L) L.contDiff.contDiffAt (hr.comp p.contDiff).contDiffAt contDiffAt_const
  have e'' := (Same.refl 3 (0:Point) id).add e' contDiffAt_id contDiffAt_id
    (L.contDiff.comp (hr.comp p.contDiff)).contDiffAt
    (show ContDiffAt ℝ 3 (fun _ : Point => L 0) 0 from contDiffAt_const)
  have q : (fun z => id z + (⇑L ∘ r ∘ ⇑p) z) = lift (first a) := by
    funext z i
    by_cases hi : i = 1 <;> simp [p,L,r,TorusSpace.axis,lift_first,hi,eq_comm,mul_comm]
  rw [q] at e''
  simpa only [Function.comp_def,map_zero,id_eq,add_zero] using e''

theorem coordinate_line {u : Point → Point} {n : ℕ}
    (h : ContDiffAt ℝ n u 0) (z : Point) :
    iteratedFDeriv ℝ n u 0 (fun _ => z) 2 = iteratedDeriv n (fun t : ℝ => u (t • z) 2) 0 := by
  let p : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have e := on_line (p.contDiff.contDiffAt.comp _ h) z
  rw [p.iteratedFDeriv_comp_left h le_rfl] at e
  simpa only [zero_add] using e.symm

theorem cut_id (z : Point) : cut 4 id (0:Point) z = z := by
  rw [cut_apply,sum_range_succ',sum_range_succ']
  have he (i : ℕ) : iteratedFDeriv ℝ (i+1+1) id (0:Point) = 0 :=
    id_higher (by omega) _
  simp only [he,ContinuousMultilinearMap.zero_apply,smul_zero,sum_const_zero,
    iteratedFDeriv_zero_apply,id_eq,sub_zero,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,
    inv_one,one_smul,add_zero,zero_add]
  change iteratedFDeriv ℝ 1 id (0:Point) (fun _ => z) = z
  rw [iteratedFDeriv_one_apply,fderiv_id,ContinuousLinearMap.id_apply]

theorem cut_last {u : Point → Point} (h : ContDiffAt ℝ 4 u 0) (z : Point)
    (he : ∀ i : ℕ, i ≤ 4 →
      iteratedDeriv i (fun t : ℝ => u (t • z) 2) 0 = iteratedDeriv i (fun t : ℝ => (t • z) 2) 0) :
    cut 4 u (0:Point) z 2 = z 2 := by
  have e : cut 4 u (0:Point) z 2 = cut 4 id (0:Point) z 2 := by
    rw [cut_apply,cut_apply,sum_apply,sum_apply]
    apply sum_congr rfl
    intro i hi
    have hn : i ≤ 4 := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [Pi.smul_apply,Pi.smul_apply,sub_zero,coordinate_line (h.of_le (by exact_mod_cast hn)),
      coordinate_line (n := i) contDiffAt_id]
    exact congrArg _ (he i hn)
  rw [e,cut_id]

theorem axis_last {f : Point → Point} (hf : ContDiffAt ℝ 8 f 0) (h₀ : f 0 = 0)
    {u : Point → Point} (hu : ∀ z, cut 4 u 0 z 2 = z 2) (v : Point) :
    axis 4 8 f u 0 v 2 = iteratedDeriv 8 (fun t : ℝ => f (t • v) 2) 0 := by
  rw [axis_eq 4 hf u v (by decide),frame,h₀,
    coordinate_line ((cut_smooth _ _ _).contDiffAt.comp _ hf)]
  simp only [Function.comp_apply,hu]

#print axioms first_jet
#print axioms cut_last
#print axioms axis_last
end Sharp
end Three
end ADM.DiffJet
