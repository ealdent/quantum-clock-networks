import DiffJetCanonical

/-! # Naturality of the normalized derivatives under translations of both coordinates -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {a x : E} {b : F} {c : G} {k n : ℕ} {f g : E → F} {u v : F → G}

def Translates (f g : E → F) (a : E) (b : F) : Prop := ∀ z, g (z + a) = f z + b

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem Translates.comp (hu : Translates u v b c) (hf : Translates f g a b) :
    Translates (u ∘ f) (v ∘ g) a c := by
  intro z
  rw [Function.comp_apply,hf,hu]
  rfl

theorem Translates.higher (h : Translates f g a b) (hf : ContDiffAt ℝ n f x) (hn : n ≠ 0) :
    iteratedFDeriv ℝ n g (x+a) = iteratedFDeriv ℝ n f x := by
  rw [← iteratedFDeriv_comp_add_right,show (fun z => g (z+a)) = (fun z => f z + b)
    from funext h,iteratedFDeriv_add_apply' hf contDiffAt_const,iteratedFDeriv_const_of_ne hn]
  exact add_zero _

theorem Translates.first (h : Translates f g a b) (hf : ContDiffAt ℝ 1 f x) :
    fderiv ℝ g (x+a) = fderiv ℝ f x := by
  ext z
  simpa only [iteratedFDeriv_one_apply] using
    congrArg (fun p : E [×1]→L[ℝ] F => p (fun _ => z)) (h.higher (n := 1) hf (by decide))

theorem Translates.cut (h : Translates f g a b) (hf : ContDiffAt ℝ k f x) :
    Translates (DiffJet.cut k f x) (DiffJet.cut k g (x+a)) a b := by
  intro z
  rw [cut_apply,cut_apply,sum_range_succ',sum_range_succ']
  simp only [iteratedFDeriv_zero_apply,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,
    add_sub_add_right_eq_sub,h x,add_assoc]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hn : i+1 ≤ k := mem_range.mp hi
  rw [h.higher (hf.of_le (by exact_mod_cast hn)) (Nat.succ_ne_zero i)]

theorem Translates.approx (h : Translates f g a b) (L : F →L[ℝ] E) (k : ℕ) (x : E) :
    Translates (DiffJet.approx f x L k) (DiffJet.approx g (x+a) L k) b a := by
  intro z
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [DiffJet.approx,stationary,ih,h _,map_add]
    abel

theorem Translates.reverseJet (h : Translates f g a b) (hf : ContDiffAt ℝ k f x)
    (hk : 1 ≤ k) :
    Translates (DiffJet.reverseJet k f x) (DiffJet.reverseJet k g (x+a)) b a := by
  have hi : ContDiffAt ℝ 1 f x := hf.of_le (by exact_mod_cast hk)
  unfold DiffJet.reverseJet
  rw [h.first hi]
  exact (h.cut hf).approx _ _ _

theorem Translates.localTerm (h : Translates f g a b) (hf : ContDiffAt ℝ n f x)
    (hk : 1 ≤ k) (lo : k ≤ n) :
    DiffJet.localTerm k n g (x+a) = DiffJet.localTerm k n f x := by
  have hk' : ContDiffAt ℝ k f x := hf.of_le (by exact_mod_cast lo)
  have hu : ContDiffAt ℝ k (DiffJet.reverseJet k f x) (f x) := by
    have e := cut_same hk'
    exact e.value ▸ approx_smooth (f := DiffJet.cut k f x) (x := x) (k := k)
      (cut_smooth _ _ _).contDiffAt (fderiv ℝ f x).inverse k
  have hv := ((h.reverseJet hk' hk).cut hu).comp h
  unfold DiffJet.localTerm frame
  rw [h x]
  exact hv.higher ((cut_smooth _ _ _).contDiffAt.comp _ hf) (Nat.ne_of_gt (hk.trans lo))

#print axioms Translates.higher
#print axioms Translates.cut
#print axioms Translates.reverseJet
#print axioms Translates.localTerm
end ADM.DiffJet
