import ScalarWardPositive

/-! # Collapsing one Gram leg to a single scalar profile -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

variable {l : Filter ℕ} [l.NeBot] {J : Functional (Both ι)}
local notation "L" => (Sum.inl : ι → Both ι)
local notation "R₂" => (Sum.inr : ι → Both ι)

variable [Fintype ι]

theorem transfer (hs : Invariant (L o) q J) (hj : Limit T l J) (hc : Caps T)
    (hk : (slots (L o)).layer 2 ⊓ patch q ≤ LinearMap.ker J)
    (hi : i ≠ o) (ha : q*a=a) {f g : ι → R} (hf : fixed q f) (hg : fixed q g)
    (hfi : a*f i=f i) :
    J (pure (glue f g)) = J (pure (glue (Ordered.join i o a f) g)) := by
  let z := glue (Function.update f i a) g
  have ht : InPatch q (pure z) := by
    apply InPatch.tensor
    intro j
    cases j with
    | inl k =>
      change q * Function.update f i a k = _
      by_cases h : k=i
      · subst k
        exact (congrArg (q*·) (Function.update_self i a f)).trans
          (ha.trans (Function.update_self i a f).symm)
      exact (congrArg (q*·) (Function.update_of_ne h a f)).trans
        ((hf k).trans (Function.update_of_ne h a f).symm)
    | inr k => exact hg k
  have e := hs.slide hj hc hk i (f i) ht
  have el : Function.update z (L i) (f i * z (L i)) = glue f g := by
    funext k
    cases k with
    | inl k =>
      by_cases h : k=i
      · subst k
        rw [Function.update_self]
        change f i * Function.update f i a i = f i
        rw [Function.update_self,mul_comm,hfi]
      rw [Function.update_of_ne (by simp [h])]
      exact Function.update_of_ne h a f
    | inr k => rw [Function.update_of_ne (by simp)]; rfl
  have er : Function.update z (L o) (f i * z (L o)) = glue (Ordered.join i o a f) g := by
    funext k
    cases k with
    | inl k =>
      by_cases h : k=o
      · subst k
        rw [Function.update_self]
        change f i * Function.update f i a o = Ordered.join i o a f o
        rw [Function.update_of_ne hi.symm,Ordered.join,Function.update_self]
      rw [Function.update_of_ne (by simp [h])]
      exact (Function.update_of_ne h (f i*f o) (Function.update f i a)).symm
    | inr k => rw [Function.update_of_ne (by simp)]; rfl
  rwa [slide_pure,slide,el,er,map_sub,sub_eq_zero] at e

theorem collapse (hs : Tracks q T) (hj : Limit T l J) (hu : l ≤ atTop) (hc : Caps T)
    (hk : (slots (L o)).layer 2 ⊓ patch q ≤ LinearMap.ker J)
    (ha : q*a=a) {g : ι → R} (hg : fixed q g)
    (S : Finset ι) (f : ι → R) (hf : fixed q f)
    (ho : o ∉ S) (hfo : a*f o=f o) (hfr : ∀ k ∈ S, a*f k=f k)
    (hfm : ∀ k ∉ S, k ≠ o → f k=a) : J (pure (glue f g)) = 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have hv : Vanish T f := by
      have e : Function.update (fun _ => a) o (f o) = f := by
        funext k
        by_cases h : k=o
        · subst k; rw [Function.update_self]
        rw [Function.update_of_ne h,hfm _ (Finset.notMem_empty _) h]
      simpa only [e] using leaf_vanish hs o ha hfo
    apply tendsto_nhds_unique (hj _)
    simp only [linear_pure,kernel_apply,fst_glue,snd_glue]
    exact (hc g).inner_zero (Tendsto.mono_left hv hu)
  | @insert i S hi ih =>
    have hi' : i ≠ o := fun h => ho (Finset.mem_insert.mpr (.inl h.symm))
    rw [transfer (hj.invariant o hu hs) hj hc hk hi' ha hf hg
      (hfr _ (Finset.mem_insert_self _ _))]
    apply ih
    · intro k
      by_cases h : k=o
      · rw [h,Ordered.join,Function.update_self,← mul_assoc,hf i]
      rw [Ordered.join,Function.update_of_ne h]
      by_cases h' : k=i
      · rw [h',Function.update_self,ha]
      rw [Function.update_of_ne h',hf]
    · exact fun h => ho (Finset.mem_insert_of_mem h)
    · rw [Ordered.join,Function.update_self,mul_left_comm a,hfo]
    · intro k hk
      have hn : k ≠ o := fun h => ho (Finset.mem_insert_of_mem (h ▸ hk))
      have hm : k ≠ i := fun h => hi (h ▸ hk)
      rw [Ordered.join,Function.update_of_ne hn,Function.update_of_ne hm,
        hfr _ (Finset.mem_insert_of_mem hk)]
    · intro k hk hn
      rw [Ordered.join,Function.update_of_ne hn]
      by_cases hm : k=i
      · rw [hm,Function.update_self]
      rw [Function.update_of_ne hm,hfm _ (by simp [hm,hk]) hn]

theorem on_patch (o : ι) (hs : Tracks q T) (he : Center o T) (hl : Leg o T)
    (hc : Caps T) (hr : Lower T) (ha : q*a=a) {f : ι → R} (hf : fixed a f) :
    Vanish T f := by
  by_cases hn : ∃ i, i ≠ o
  · obtain ⟨i,hi⟩ := hn
    unfold Vanish Fades
    rw [tendsto_iff_ultrafilter]
    intro u hu
    obtain ⟨J,hj⟩ := extract hc u
    obtain ⟨_,hm⟩ := hj.order hu (kernel_collar hi hc he hl) (hr.equibounded hc).growth
    have eq := (hj.invariant o hu hs).two hm
    have hq : fixed q f := fun k => fix_extend ha (hf k)
    have hz := collapse hs hj hu hc eq ha hq (Finset.univ.erase o) f hq
      (by simp) (hf o) (fun k _ => hf k) (by intro k hk hn; simp [hn] at hk)
    have e := hj (pure (glue f f))
    simp only [hz,linear_pure,kernel_apply,fst_glue,snd_glue,real_inner_self_eq_norm_sq] at e
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using e.sqrt
  have ho : Function.update (fun _ => a) o (f o) = f := by
    funext j
    have h : j=o := by by_contra e; exact hn ⟨j,e⟩
    rw [h,Function.update_self]
  simpa only [ho] using leaf_vanish hs o ha (hf o)

#print axioms collapse
#print axioms on_patch
end ADM.Quantum.ScalarWard.Depth
