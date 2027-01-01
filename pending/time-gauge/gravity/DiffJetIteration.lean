import DiffJetAdvance

/-! # Computing an inverse jet by a finite iteration with a fixed linear inverse -/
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

variable {k m n : ℕ} {x : E} {f f' : E → F} {g g' : F → G} {u u' : F → E} {v v' : G → E}

def stationary (f : E → F) (L : F →L[ℝ] E) (z : E) := z - L (f z)

/-- No limit. Each iteration produces one additional correct order. -/
def approx (f : E → F) (x : E) (L : F →L[ℝ] E) : ℕ → F → E
  | 0 => fun _ => x
  | m+1 => fun y => L y + stationary f L (approx f x L m y)

theorem approx_at (f : E → F) (x : E) (L : F →L[ℝ] E) (m : ℕ) :
    approx f x L m (f x) = x := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [approx,ih,stationary,add_sub_cancel]

theorem stationary_smooth (hf : ContDiffAt ℝ k f x) (L : F →L[ℝ] E) :
    ContDiffAt ℝ k (stationary f L) x :=
  contDiffAt_id.sub (L.contDiff.contDiffAt.comp x hf)

theorem approx_smooth (hf : ContDiffAt ℝ k f x) (L : F →L[ℝ] E) (m : ℕ) :
    ContDiffAt ℝ k (approx f x L m) (f x) := by
  induction m with
  | zero => exact contDiffAt_const
  | succ m ih =>
    have h : ContDiffAt ℝ k (stationary f L) (approx f x L m (f x)) := by
      rw [approx_at]; exact stationary_smooth hf L
    exact L.contDiff.contDiffAt.add (h.comp _ ih)

theorem stationary_derivative (hf : DifferentiableAt ℝ f x) {L : F →L[ℝ] E}
    (hL : L.comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E) :
    fderiv ℝ (stationary f L) x = 0 := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).sub (L.hasFDerivAt.comp x hf.hasFDerivAt)
  change fderiv ℝ (id - L ∘ f) x = _
  rw [hd.fderiv,hL,sub_self]

theorem approx_left (hf : ContDiffAt ℝ k f x) {L : F →L[ℝ] E}
    (hL : L.comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E) :
    Same k x (approx f x L k ∘ f) id := by
  induction k with
  | zero => exact Same.zero rfl
  | succ m ih =>
    have hm : (m : WithTop ℕ∞) ≤ ↑(m+1 : ℕ) := by exact_mod_cast Nat.le_succ m
    have e := ih (hf.of_le hm)
    have hs := (approx_smooth hf L m).comp _ hf
    have hd := stationary_derivative
      (hf.differentiableAt (by exact_mod_cast Nat.succ_pos m)) hL
    have es := e.advance (g := stationary f L)
      (by rw [e.value]; exact stationary_smooth hf L) hs contDiffAt_id (by rw [e.value]; exact hd)
    have hl : ContDiffAt ℝ (m+1 : ℕ) (⇑L ∘ f) x := L.contDiff.contDiffAt.comp _ hf
    have hs' : ContDiffAt ℝ (m+1 : ℕ) (stationary f L ∘ (approx f x L m ∘ f)) x :=
      ContDiffAt.comp x (by rw [e.value]; exact stationary_smooth hf L) hs
    have eq := (Same.refl _ _ (⇑L ∘ f)).add es hl hl hs' (stationary_smooth hf L)
    have e' : (fun z => (⇑L ∘ f) z + (stationary f L ∘ id) z) = id := by
      funext z
      simp only [Function.comp_apply,id_eq,stationary,add_sub_cancel]
    rw [e'] at eq
    exact eq

/-- A left inverse jet with invertible linear part is a two-sided inverse jet. -/
theorem inverts_of_left (hf : ContDiffAt ℝ k f x) (hu : ContDiffAt ℝ k u (f x))
    (hl : Same k x (u ∘ f) id) (hi : (fderiv ℝ f x).IsInvertible) (hk : 1 ≤ k) :
    Inverts k x f u := by
  have hx : u (f x) = x := hl.value
  have hfu : ContDiffAt ℝ k f (u (f x)) := by rw [hx]; exact hf
  have dh := hl.first hk
  rw [fderiv_comp _ (hu.differentiableAt (by exact_mod_cast hk))
    (hf.differentiableAt (by exact_mod_cast hk)),fderiv_id] at dh
  have hr : (fderiv ℝ f x).comp (fderiv ℝ u (f x)) = ContinuousLinearMap.id ℝ F := by
    obtain ⟨A, hA⟩ := hi
    rw [← hA] at dh ⊢
    ext y
    have ey := DFunLike.congr_fun dh (A.symm y)
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearMap.id_apply] at ey
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.id_apply,ey,ContinuousLinearEquiv.apply_symm_apply]
  let W := approx u (f x) (fderiv ℝ f x) k
  have hw : Same k (f x) (W ∘ u) id := approx_left hu hr
  have hw' : ContDiffAt ℝ k W (u (f x)) := approx_smooth hu _ _
  have hW : Same k x W f :=
    (hl.post (g := W) hw' (hu.comp _ hf) contDiffAt_id).symm.trans
      (hw.pre (hw'.comp _ hu) contDiffAt_id hf)
  have hW' : Same k (u (f x)) f W := by rw [hx]; exact hW.symm
  exact ⟨hf,hu,hl,(hW'.pre hfu hw' hu).trans hw⟩

#print axioms stationary_derivative
#print axioms approx_left
#print axioms inverts_of_left
end ADM.DiffJet
