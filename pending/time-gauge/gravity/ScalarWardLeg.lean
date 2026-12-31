import ScalarWardKernel

/-! # From one middle exchange test to localization of the doubled kernel -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

variable {j : ι} {S : Finset ι} {u : R} {r t : ℝ}

def Leg (o : ι) (T : Net ι E) : Prop :=
  ∀ j, ∀ u r t, 0 ≤ r → r < t → ∀ f,
    Near u r (f o) → Far u t (f j) → Vanish T f

def Gone (o : ι) (T : Net ι E) (S : Finset ι) : Prop :=
  o ∈ S → ∀ b f, Split S b f → Vanish T f

theorem together (ih : ∀ K ⊂ S, Gone o T K) (ho : o ∈ S) (hj : j ∈ S)
    (hr : 0 ≤ r) (ht : r < t) {f : ι → R} (hs : Split S b f)
    (hn : Near u r (f o)) (hf : Far u t (f j)) : Vanish T f := by
  have finish : ∀ r t : ℝ, 0 ≤ r → r < t → ∀ g, Split S b g →
      Near u r (g o) → Far u t (g j) →
      (∀ k ∈ S, Near u r (g k) ∨ Far u t (g k)) → Vanish T g := by
    intro r t hr ht g hs hn hf hc
    by_cases he : g j = 0
    · exact vanish_zero j he
    obtain ⟨K,hk,hs',h₁,h₂⟩ := hs.refine hr ht hc
    have hlt : K ⊂ S := (Finset.ssubset_iff_of_subset hk).mpr ⟨j,hj,h₂ j hj hf he⟩
    exact ih K hlt (h₁ _ ho hn) _ _ hs'
  apply fragment finish ((S.erase o).erase j) (by simp) (by simp) hr ht f hs hn hf
  intro k hk hk'
  by_cases e : k = o
  · subst k
    exact .inl hn
  by_cases e' : k = j
  · subst k
    exact .inr hf
  exact (hk' (by simp [e,e',hk])).elim

theorem blocked_leg (ih : ∀ K ⊂ S, Gone o T K)
    (ho : o ∈ S) {f : ι → R} (h : Split S b f) :
    Leg ⟨o,ho⟩ (block T S (shrink 1 b) f) := by
  intro j u r t hr ht v hn hf
  apply together (j:=j.val) (u:=u) ih ho j.property hr ht (h.block v)
  · exact (plug_mem _ _ f v ⟨o,ho⟩).symm ▸ hn.mul (shrink 1 b)
  · rw [plug_mem]
    exact hf.mul (shrink 1 b)

theorem center_block (he : Center o T) (ho : o ∈ S) (b : R) (f : ι → R) :
    Center ⟨o,ho⟩ (block T S b f) := by
  intro g h hd
  obtain ⟨u,r,t,ht,hn,hf⟩ := hd
  have en := (plug_mem S b f g ⟨o,ho⟩)
  have ef := (plug_mem S b f h ⟨o,ho⟩)
  change plug S b f g o = _ at en
  change plug S b f h o = _ at ef
  have w := he (plug S b f g) (plug S b f h)
    ⟨u,r,t,ht,by rw [en]; exact Near.mul hn b,by rw [ef]; exact Far.mul hf b⟩
  simp only [block_apply,plug_update]
  rwa [en,ef] at w

theorem across (hio : i ≠ o) (hc : Caps T) (he : Center o T) (hl : Leg o T)
    (hr : 0 ≤ r) (ht : r < t) {f : Both ι → R}
    (hn : Near u r (fst f o)) (hf : Far u t (snd f o)) : Vanish (kernel T) f := by
  let l := (2*r+t)/3
  let p := (r+2*t)/3
  have h₁ : r < l := by unfold l; linarith
  have h₂ : l < p := by unfold l p; linarith
  have h₃ : p < t := by unfold p; linarith
  let a := gate u l p * fst f i
  apply vanishing_split (.inl i) a
  · let w := Function.update (fst f) i a
    have hw : w o = fst f o := Function.update_of_ne hio.symm _ _
    have hw' : Near u p (w i) := by
      rw [show w i = a from Function.update_self ..]
      exact gate_near (hr.trans h₁.le) h₂ _ _
    have hsw : Vanish T (Function.update w o (snd f o)) := by
      apply hl i (gate u p t) 0 1 le_rfl zero_lt_one
      · rw [Function.update_self]
        intro x hx
        rw [gate_out (hr.trans (h₁.trans h₂).le) h₃ (hf x hx),abs_zero]
      · rw [Function.update_of_ne hio]
        intro x hx
        rw [gate_in (hr.trans (h₁.trans h₂).le) h₃ (hw' x hx),abs_one]
    have hd := he w (snd f) ⟨u,r,t,ht,by rw [hw]; exact hn,hf⟩
    have hz := hd.add ((hc (Function.update (snd f) o (w o))).inner_zero hsw)
    simp only [sub_add_cancel,add_zero] at hz
    simp only [Vanish,Fades,kernel_apply,fst_left,snd_left]
    simpa only [norm_zero] using hz.norm
  · have hz : Vanish T (Function.update (fst f) i (fst f i-a)) := by
      apply hl i u r l hr h₁
      · rw [Function.update_of_ne hio.symm]
        exact hn
      rw [Function.update_self]
      exact gate_far (hr.trans h₁.le) h₂ _ _
    simp only [Vanish,Fades,kernel_apply,fst_left,snd_left]
    simpa only [norm_zero] using ((hc (snd f)).inner_zero hz).norm

theorem kernel_collar [Fintype ι] (hio : i ≠ o) (hc : Caps T)
    (he : Center o T) (hl : Leg o T) : Localizes (.inl o) (kernel T) := by
  apply collar_of_separation
  intro j _ u f hn hf
  cases j with
  | inl j =>
    have hv := hl j u 1 (5/2) zero_le_one (by norm_num) (fst f) hn hf
    simpa only [Vanish,Fades,kernel_apply,norm_zero] using ((hc (snd f)).inner_zero hv).norm
  | inr j =>
    by_cases e : j=o
    · subst j
      exact across hio hc he hl zero_le_one (by norm_num : (1:ℝ)<5/2) (u:=u) hn hf
    let a := gate u (3/2) 2 * snd f o
    apply vanishing_split (.inr o) a
    · have hv : Vanish T (Function.update (snd f) o a) := by
        apply hl j u 2 (5/2) (by norm_num) (by norm_num)
        · rw [Function.update_self]
          exact gate_near (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num : (3:ℝ)/2 < 2) _ _
        rw [Function.update_of_ne e]
        exact hf
      simp only [Vanish,Fades,kernel_apply,fst_right,snd_right]
      have h := ((hc (fst f)).inner_zero hv).norm
      rw [norm_zero] at h
      apply h.congr'
      filter_upwards with n
      rw [real_inner_comm]
    · apply across hio hc he hl zero_le_one (by norm_num : (1:ℝ)<3/2) (u:=u)
      · rw [fst_right]
        exact hn
      rw [snd_right,Function.update_self]
      exact gate_far (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num : (3:ℝ)/2 < 2) _ _

#print axioms blocked_leg
#print axioms kernel_collar
end ADM.Quantum.ScalarWard.Depth
