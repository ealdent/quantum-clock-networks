import JetWardLimitFragment

/-! # Separation from any single spectator suffices for the full diagonal -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Ordered
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] {o i j : ι}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E} {S : Finset ι} {b u : R} {r t : ℝ}

def Contact (o i : ι) (T : Net ι E) : Prop :=
  ∀ f, Apart (f o) (f i) → Vanish T f

def Dead (o i : ι) (T : Net ι E) (S : Finset ι) : Prop :=
  o ∈ S → i ∈ S → ∀ b f, Split S b f → Vanish T f

omit [DecidableEq ι] in
theorem vanish_zero {f : ι → R} (j : ι) (hj : f j = 0) : Vanish T f := by
  unfold Vanish Fades
  simp only [fun n => (T n).map_coord_zero (m:=f) j hj,norm_zero]
  exact tendsto_const_nhds

theorem cluster (hd : Contact o i T)
    (ih : ∀ K ⊂ S, Dead o i T K)
    (ho : o ∈ S) (hi : i ∈ S) (hj : j ∈ S)
    (hr : 0 ≤ r) (ht : r < t) {f : ι → R} (hs : Split S b f)
    (hn : Near u r (f o)) (hf : Far u t (f j)) : Vanish T f := by
  have finish : ∀ r t : ℝ, 0 ≤ r → r < t → ∀ g, Split S b g →
      Near u r (g o) → Far u t (g j) →
      (∀ k ∈ S, Near u r (g k) ∨ Far u t (g k)) → Vanish T g := by
    intro r t hr ht g hs hn hf hc
    by_cases he : g j = 0
    · exact vanish_zero j he
    obtain ⟨K,hk,hs',h₁,h₂⟩ := hs.refine hr ht hc
    rcases hc i hi with hin|hout
    · have hlt : K ⊂ S := (Finset.ssubset_iff_of_subset hk).mpr ⟨j,hj,h₂ j hj hf he⟩
      exact ih K hlt (h₁ _ ho hn) (h₁ _ hi hin) _ _ hs'
    · exact hd g ⟨u,r,t,ht,hn,hout⟩
  apply fragment finish ((S.erase o).erase j) (by simp) (by simp) hr ht f hs hn hf
  intro k hk hk'
  by_cases e : k = o
  · subst k
    exact .inl hn
  by_cases e' : k = j
  · subst k
    exact .inr hf
  exact (hk' (by simp [e,e',hk])).elim

variable [Fintype ι]

theorem collar_of_separation
    (hw : ∀ j : ι, j ≠ o → ∀ (u : R) (f : ι → R),
      Near u 1 (f o) → Far u (5/2) (f j) → Vanish T f) : Localizes o T := by
  intro u z
  let m : Finset ι → ι → R := fun S k =>
    if k = o then Pulse.mark.pull u * z k
    else if k ∈ S then Pulse.wide.pull u * z k else z k
  have h (S : Finset ι) : Fades fun n => T n (m ∅) - T n (m S) := by
    induction S using Finset.induction_on with
    | empty => simp only [Fades,sub_self,norm_zero]; exact tendsto_const_nhds
    | @insert k S hk ih =>
      by_cases he : k = o
      · have ht : m (insert k S) = m S := by
          funext j
          by_cases e : j = o
          · simp [m,e]
          · simp [m,e,he]
        rw [ht]
        exact ih
      let v := Function.update (m S) k (z k - Pulse.wide.pull u*z k)
      have hv : Vanish T v := by
        apply hw k he u
        · intro x hx
          have e : v o = Pulse.mark.pull u * z o := by
            unfold v
            rw [Function.update_of_ne (Ne.symm he)]
            simp [m]
          rw [e,map_mul,Pulse.eval_pull] at hx
          exact Pulse.mark_on (left_ne_zero_of_mul hx)
        · intro x hx
          by_contra! hn
          rw [show v k = _ from Function.update_self _ _ _,map_sub,map_mul,
            Pulse.eval_pull,Pulse.wide_full hn.le,one_mul,sub_self] at hx
          exact hx rfl
      have e₁ : Function.update (m S) k (z k) = m S := by
        have e : z k = m S k := by simp [m,he,hk]
        rw [e,Function.update_eq_self]
      have e₂ : Function.update (m S) k (Pulse.wide.pull u*z k) = m (insert k S) := by
        funext j
        by_cases e : j = k
        · subst j
          simp [m,he]
        rw [Function.update_of_ne e]
        simp [m,e]
      have ht (n : ℕ) : T n (m ∅) - T n (m (insert k S)) =
          T n (m ∅) - T n (m S) + T n v := by
        unfold v
        rw [MultilinearMap.map_update_sub,e₁,e₂]
        abel
      simp_rw [ht]
      exact ih.add hv
  have he₁ : spot o u*z=m ∅ := by
    funext k
    by_cases he : k=o <;> simp [spot,m,he]
  have he₂ : mask (collars o) u*z=m Finset.univ := by
    funext k
    by_cases he : k=o <;> simp [mask,collars,m,he]
  rw [he₁,he₂]
  exact h _

#print axioms cluster
#print axioms collar_of_separation
end ADM.Quantum.JetWard.Regulated.Ordered
