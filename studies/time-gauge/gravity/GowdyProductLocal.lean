import GowdyProductLimit
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Single-site matrix elements, phases and reflections -/
noncomputable section
namespace ADM.Gowdy.Product
open Set Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {h : Vacuum H}

theorem ext_ket {x y : Space h} (he : ∀ f : Word h, ⟪ket f,x⟫_ℂ = ⟪ket f,y⟫_ℂ) :
    x = y := by
  refine ext_inner_left ℂ fun v => ?_
  refine induction (P := fun w => ⟪w,x⟫_ℂ = ⟪w,y⟫_ℂ) v
    (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) he (by simp) ?_ ?_
  · intro a b ha hb
    rw [inner_add_left,inner_add_left,ha,hb]
  · intro c a ha
    rw [inner_smul_left,inner_smul_left,ha]

theorem site_refl (h : Vacuum H) (i : ℕ) (x : Space h) :
    site h i (LinearIsometryEquiv.refl ℂ H) x = x := by
  have he : site h i (LinearIsometryEquiv.refl ℂ H) = LinearIsometryEquiv.refl ℂ (Space h) := by
    apply ket_ext
    intro f
    rw [site_ket,LinearIsometryEquiv.coe_refl,id_eq]
    apply congrArg ket
    apply Subtype.ext
    funext n
    simp [change_apply]
  rw [he,LinearIsometryEquiv.coe_refl,id_eq]

theorem site_trans (h : Vacuum H) (i : ℕ) (W V : Op H) :
    site h i (W.trans V) = (site h i W).trans (site h i V) := by
  apply ket_ext
  intro f
  simp only [LinearIsometryEquiv.trans_apply,site_ket]
  apply congrArg ket
  apply Subtype.ext
  funext n
  by_cases hn : n = i <;> simp [change_apply, hn]

theorem site_factor (f g : Word h) (i : ℕ) :
    ∃ z : ℂ, ∀ W : Op H,
      ⟪ket g,site h i W (ket f)⟫_ℂ = z * ⟪g.val i,W (f.val i)⟫_ℂ := by
  let N := max (i+1) (max (level f) (level g))
  have hn : i ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_succ_le (le_max_left _ _))
  have hg (n : ℕ) (hN : N ≤ n) := after_level g n
    ((le_max_right (level f) _).trans ((le_max_right _ _).trans hN))
  refine ⟨∏ n ∈ (Finset.range N).erase i, ⟪g.val n,f.val n⟫_ℂ,fun W => ?_⟩
  have hf (n : ℕ) (hN : N ≤ n) :
      (change {i} (fun _ => W) f).val n = h.val := by
    have hi : i < n := (Finset.mem_range.mp hn).trans_le hN
    rw [change_apply,if_neg (show n ∉ ({i} : Finset ℕ) by simp [hi.ne']),
      after_level f n ((le_max_left _ (level g)).trans ((le_max_right _ _).trans hN))]
  rw [site_ket,inner_ket _ _ hg hf, ← Finset.prod_erase_mul _ _ hn]
  congr 1
  · refine Finset.prod_congr rfl fun n ha => ?_
    simp [change_apply,(Finset.mem_erase.mp ha).1]
  · simp [change_apply]

theorem site_smul (h : Vacuum H) (i : ℕ) (W V : Op H) (c : ℂ)
    (he : ∀ x, W x = c • V x) (x : Space h) :
    site h i W x = c • site h i V x := by
  refine induction (P := fun y => site h i W y = c • site h i V y) x
    (isClosed_eq (site h i W).continuous
      (continuous_const_smul c |>.comp (site h i V).continuous)) ?_ (by simp) ?_ ?_
  · intro f
    refine ext_ket fun g => ?_
    obtain ⟨z,hz⟩ := site_factor f g i
    rw [inner_smul_right,hz,hz,he,inner_smul_right,mul_left_comm]
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,smul_add]
  · intro r a ha
    rw [map_smul,map_smul,ha,smul_comm]

def mirror (v : H) : Op H := (ℂ ∙ v).reflection

theorem mirror_apply (v : H) (hv : ‖v‖ = 1) (w : H) :
    mirror v w = (2 * ⟪v,w⟫_ℂ) • v - w := by
  rw [mirror,Submodule.reflection_singleton_apply,hv]
  simp [two_smul,two_mul,add_smul]

theorem mirror_fixes (h : Vacuum H) (i : ℕ) :
    site h i (mirror h.val) (ket (reference h)) = ket (reference h) := by
  rw [site_ket]
  apply congrArg ket
  apply Subtype.ext
  funext n
  simp [change_apply,reference,mirror_apply _ h.property,vacuum_inner,two_smul]

theorem mirror_intertwines (h : Vacuum H) (U : Op H) (x : H) :
    U (mirror h.val x) = mirror (U h.val) (U x) := by
  rw [mirror_apply _ h.property,mirror_apply _ ((U.norm_map _).trans h.property),
    map_sub,map_smul,U.inner_map_map]

theorem mirror_site (h : Vacuum H) (U : Op H) (i : ℕ) (f : Word h)
    (hf : f.val i = h.val) :
    site h i (mirror (U h.val)) (ket f) =
      (2 * ⟪U h.val,h.val⟫_ℂ) • site h i U (ket f) - ket f := by
  refine ext_ket fun g => ?_
  obtain ⟨z,hz⟩ := site_factor f g i
  have hid := hz (LinearIsometryEquiv.refl ℂ H)
  rw [site_refl,LinearIsometryEquiv.coe_refl,id_eq] at hid
  rw [inner_sub_right,inner_smul_right,hz,hz,hid,hf,mirror_apply _ ((U.norm_map _).trans h.property),
    inner_sub_right,inner_smul_right]
  ring

#print axioms ext_ket
#print axioms site_trans
#print axioms site_smul
#print axioms mirror_site
end ADM.Gowdy.Product
