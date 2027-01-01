import DeSitterPhysicalShift

/-! # Unitary grouping of adjacent oscillators on the completed product -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

namespace Grouping
open Product
abbrev Single := Product.Word Position.h
abbrev Double := Product.Word Position₂.h
abbrev Paired := Product.Space Position₂.h

def bundle (f : Single) : Double := by
  refine ⟨fun i => Weyl.ket₂ (f.val (2*i)) (f.val (2*i+1)),level f,?_⟩
  intro i hi
  dsimp only
  rw [after_level f (2*i) (by omega),after_level f (2*i+1) (by omega)]
  rfl

theorem bundle_val (f : Single) (i : ℕ) : (bundle f).val i =
    Weyl.ket₂ (f.val (2*i)) (f.val (2*i+1)) := rfl

theorem group_prod (a : ℕ → ℂ) (n : ℕ) :
    (∏ i ∈ Finset.range n, a (2*i) * a (2*i+1)) = ∏ j ∈ Finset.range (2*n), a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,Nat.mul_succ,Finset.prod_range_succ,Finset.prod_range_succ,mul_assoc]

theorem gram (f g : Single) : Product.kernel (bundle f) (bundle g) = Product.kernel f g := by
  let n := max (level f) (level g)
  have hf (j : ℕ) (hj : 2*n ≤ j) := after_level f j (by unfold n at hj; omega)
  have hg (j : ℕ) (hj : 2*n ≤ j) := after_level g j (by unfold n at hj; omega)
  have hb (a : Single) (h : ∀ j ≥ 2*n, a.val j = Position.h.val) (i : ℕ) (hi : n ≤ i) :
      (bundle a).val i = Position₂.h.val := by
    rw [bundle_val,h (2*i) (by omega),h (2*i+1) (by omega)]
    rfl
  rw [kernel_eq _ _ (hb f hf) (hb g hg),kernel_eq _ _ hf hg]
  simp only [bundle_val,Weyl.inner_ket₂]
  exact group_prod (fun j => ⟪f.val j,g.val j⟫_ℂ) n

private theorem lin_inner (x y : Formal Position.h) :
    ⟪Finsupp.linearCombination ℂ (Product.ket ∘ bundle) x,
      Finsupp.linearCombination ℂ (Product.ket ∘ bundle) y⟫_ℂ = Product.form x y := by
  simp only [Finsupp.linearCombination_apply,Function.comp_apply,Finsupp.sum,Product.form]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left,inner_smul_right,inner_ket_kernel,gram,mul_assoc]

private def raw : Formal Position.h →ₗᵢ[ℂ] Paired where
  toLinearMap := Finsupp.linearCombination ℂ (Product.ket ∘ bundle)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),lin_inner]
    rfl

private def extend : Sector →L[ℂ] Paired :=
  raw.toContinuousLinearMap.extend (embed Position.h).toContinuousLinearMap (embed_dense _)
    (embed Position.h).isometry.isUniformInducing

private theorem extend_embed (x : Formal Position.h) : extend (embed Position.h x) = raw x :=
  ContinuousLinearMap.extend_eq _ (embed Position.h).toContinuousLinearMap
    (embed_dense _) (embed Position.h).isometry.isUniformInducing x

def join : Sector →ₗᵢ[ℂ] Paired where
  toLinearMap := extend.toLinearMap
  norm_map' x := by
    change ‖extend x‖ = ‖x‖
    refine (embed_dense Position.h).induction_on x
      (isClosed_eq extend.continuous.norm continuous_norm) fun a => ?_
    rw [extend_embed,raw.norm_map,(embed Position.h).norm_map]

theorem join_ket (f : Single) : join (Product.ket f) = Product.ket (bundle f) := by
  change extend (embed Position.h (Finsupp.single f 1)) = _
  rw [extend_embed]
  change Finsupp.linearCombination ℂ (Product.ket ∘ bundle) (Finsupp.single f 1) = _
  rw [Finsupp.linearCombination_single,one_smul]
  rfl

/-- A product word of elementary pairs can be unpacked after choosing the
vacuum itself as the pair decomposition of every unexcited tail site. -/
theorem elementary (f : Double)
    (hf : ∀ i, ∃ x y, f.val i = Weyl.ket₂ x y) : ∃ g, bundle g = f := by
  choose x y h using hf
  let a := fun i => if i < level f then x i else Position.h.val
  let b := fun i => if i < level f then y i else Position.h.val
  let g : Single := ⟨fun j => if j%2=0 then a (j/2) else b (j/2),2*level f,by
    intro j hj
    simp [a,b,show ¬j/2 < level f by omega]⟩
  refine ⟨g,Subtype.ext (funext fun i => ?_)⟩
  rw [bundle_val]
  have h₀ : g.val (2*i) = a i := by simp [g]
  have h₁ : g.val (2*i+1) = b i := by
    change (if (2*i+1)%2=0 then a ((2*i+1)/2) else b ((2*i+1)/2)) = b i
    rw [if_neg (by omega),show (2*i+1)/2 = i by omega]
  rw [h₀,h₁]
  by_cases hi : i < level f
  · simp [a,b,hi,h i]
  · simp only [a,b,if_neg hi,after_level f i (le_of_not_gt hi)]
    rfl

theorem onto : Function.Surjective join := by
  let S := LinearMap.range join.toLinearMap
  have hc : IsClosed (S : Set Paired) := join.isometry.isClosedEmbedding.isClosed_range
  have aux (n : ℕ) (f : Double) (h : ∀ i ≥ n, ∃ x y, f.val i = Weyl.ket₂ x y) :
      Product.ket f ∈ S := by
    induction n generalizing f with
    | zero =>
      obtain ⟨g,rfl⟩ := elementary f (fun i => h i (Nat.zero_le i))
      exact ⟨Product.ket g,join_ket g⟩
    | succ n ih =>
      have hx (v : Weyl.H₂) : slot f n v ∈ S := by
        refine Weyl.ket₂_induction v (P := fun v => slot f n v ∈ S)
          (hc.preimage (slot f n).continuous) ?_ (by dsimp only; rw [map_zero]; exact S.zero_mem)
          (fun x y hx hy => by dsimp only; rw [map_add]; exact S.add_mem hx hy)
          (fun c x hx => by dsimp only; rw [map_smul]; exact S.smul_mem _ hx)
        intro x y
        rw [slot_apply]
        apply ih
        intro i hi
        rcases hi.eq_or_lt with h' | h'
        · subst i
          exact ⟨x,y,by simp [fill]⟩
        · simpa only [fill,if_neg h'.ne'] using h i h'
      simpa only [slot_self] using hx (f.val n)
  intro x
  exact Product.induction (P := fun y => y ∈ S) x hc (fun f => aux (level f) f
    (fun i hi => ⟨Weyl.vacuum,Weyl.vacuum,by rw [after_level f i hi]; rfl⟩))
    S.zero_mem (fun _ _ => S.add_mem) (fun c _ => S.smul_mem c)

def regroup : Sector ≃ₗᵢ[ℂ] Paired := LinearIsometryEquiv.ofSurjective join onto

theorem regroup_ket (f : Single) : regroup (Product.ket f) = Product.ket (bundle f) := join_ket f

#print axioms gram
#print axioms join_ket
#print axioms onto
#print axioms regroup_ket
end Grouping

end ADM.Quantum.HJ.Flow.DeSitter.Torus
