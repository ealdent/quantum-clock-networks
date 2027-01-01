import SplitRepairTree
import SplitRepairCommute

/-! # Exact permutation symmetry and trace tests for arbitrary safe inner trees -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick TorusSpace Finset
open SplitWick.Domain.Spatial (Translation)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat

namespace W

/-- Constant outer translations can be reordered even before the limit,
with no condition on the inner operator. -/
theorem wrap_perm {xs ys : List (Vec R)} (h : xs.Perm ys)
    (hx : ∀ Y ∈ xs, Translation Y) (t : SplitLimit.Tree Slot) (j : ℕ) :
    quantum j (wrap DFix xs t) = quantum j (wrap DFix ys t) := by
  induction h with
  | nil => rfl
  | cons Y _ ih =>
    have he := ih fun Z hz => hx Z (List.mem_cons_of_mem _ hz)
    simp only [wrap,List.foldr_cons,quantum] at he ⊢
    rw [he]
  | swap X Y xs =>
    have he := act_swap (shiftFix_commute (hx Y List.mem_cons_self)
      (hx X (List.mem_cons_of_mem _ List.mem_cons_self)) j)
      (quantum j (wrap DFix xs t))
    simpa only [wrap,List.foldr_cons,quantum,DFix,act_def] using he
  | trans h _ ih ik => exact (ih hx).trans (ik fun Y hY => hx Y (h.mem_iff.mpr hY))

end W

namespace Repeat

private theorem center_zero (X : Vec R) (n : ℕ) : (∑ y, centerWeight X n y) = 0 := by
  simpa only [mul_one,sub_self,mul_zero,sum_const_zero] using center_sum X (fun _ : Cell n => 1)

theorem shiftFix_stationary {X : Vec R} (hx : Translation X) (j : ℕ) :
    act shiftTrace (W.action (shiftFix X) j) = 0 := by
  rw [W.shiftFix_translation hx]
  exact stationary (trace_system j) _ (center_zero X _)

theorem shiftFix_vacuum {X : Vec R} (hx : Translation X) (j : ℕ)
    (Q : Chart (W.index j) Slot) :
    vacuum (act (W.action (shiftFix X) j) (Q.wick (Fock (W.index j)))) = 0 := by
  have hp : (grid (W.index j) (shiftFix X)).On (fun l => 2 ≤ l.length) := by
    refine (mixed_shiftFix _ _).mono ?_
    rintro _ ⟨_,_,rfl,_⟩
    exact le_rfl
  change vacuum (act ((grid (W.index j) (shiftFix X)).wick (Fock _)) _) = 0
  rw [vact,act_def,(shiftFix_exact hx _ Q).result (W.quantum_law _ _),smul_smul,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  exact W.wick_vacuum _ (W.outer_words hp _ _)

/-- Every number of homogeneous trace commutators gives zero in the
vacuum whenever the outer shift is constant and the inner tree is safe. -/
theorem shiftFix_trace {X : Vec R} (hx : Translation X) {t : SplitLimit.Tree Slot}
    (ht : W.Safe t) (j m : ℕ) :
    vacuum ((act shiftTrace)^[m] (W.quantum j (.fork (DFix X) t))) = 0 := by
  change vacuum ((act shiftTrace)^[m] (act (W.action (shiftFix X) j) (W.quantum j t))) = 0
  rw [act_iter (shiftFix_stationary hx j),ht.eqn,(trace_system j).iter]
  exact shiftFix_vacuum hx j _

theorem fixed_trace_zero {X : Vec R} (hx : Translation X) (j : ℕ) :
    tested (nested (W.action (shiftFix X) j) (uniform j)) = 0 := by
  rw [W.shiftFix_translation hx]
  exact (double_trace_zero j _ (center_zero X _)).mpr (center_odd X _)

end Repeat

#print axioms W.wrap_perm
#print axioms Repeat.shiftFix_stationary
#print axioms Repeat.shiftFix_vacuum
#print axioms Repeat.shiftFix_trace
#print axioms Repeat.fixed_trace_zero
end ADM.Split
