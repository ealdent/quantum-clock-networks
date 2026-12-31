import JetWardLimitContact

/-! # Disjoint tests localize the actual binary and ternary brackets -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1350000

private theorem mark_wide (u f g : R) :
    Apart (Pulse.mark.pull u*f) (g - Pulse.wide.pull u*g) := by
  refine ⟨u,1,5/2,by norm_num,?_,?_⟩
  · intro x h
    rw [map_mul,Pulse.eval_pull] at h
    exact Pulse.mark_on (left_ne_zero_of_mul h)
  · intro x h
    by_contra! hn
    rw [map_sub,map_mul,Pulse.eval_pull,Pulse.wide_full hn.le,one_mul,sub_self] at h
    exact h rfl

private theorem mark_bridge (u f g : R) :
    Apart (Pulse.mark.pull u*f) (g - Pulse.bridge.pull u*g) := by
  refine ⟨u,1,3/2,by norm_num,?_,?_⟩
  · intro x h
    rw [map_mul,Pulse.eval_pull] at h
    exact Pulse.mark_on (left_ne_zero_of_mul h)
  · intro x h
    by_contra! hn
    rw [map_sub,map_mul,Pulse.eval_pull,Pulse.bridge_full hn.le,one_mul,sub_self] at h
    exact h rfl

private theorem bridge_wide (u f g : R) :
    Apart (Pulse.bridge.pull u*f) (g - Pulse.wide.pull u*g) := by
  refine ⟨u,2,5/2,by norm_num,?_,?_⟩
  · intro x h
    rw [map_mul,Pulse.eval_pull] at h
    exact Pulse.bridge_on (left_ne_zero_of_mul h)
  · intro x h
    by_contra! hn
    rw [map_sub,map_mul,Pulse.eval_pull,Pulse.wide_full hn.le,one_mul,sub_self] at h
    exact h rfl

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E}

theorem localize_two (ha : ∀ f g, Apart f g →
    Fades (fun n => (A n).bracket f g (A n).seed)) : Localizes 0 (fun n => (A n).two) := by
  intro u f
  have he (n : ℕ) :
      (A n).two (spot 0 u*f) - (A n).two (mask (collars 0) u*f) =
      (A n).bracket (Pulse.mark.pull u*f 0) (f 1 - Pulse.wide.pull u*f 1) (A n).seed := by
    simp [Stage.two_apply,Stage.bracket_apply,spot,mask,collars,map_sub]
    abel
  simp_rw [he]
  exact ha _ _ (mark_wide _ _ _)

theorem localize_three (ha : ∀ f g, Apart f g → ∀ h,
    Fades (fun n => (A n).nest f g h)) : Localizes 0 (fun n => (A n).three) := by
  intro u q
  let f := Pulse.mark.pull u*q 0
  let g := Pulse.wide.pull u*q 1
  let b := Pulse.bridge.pull u*g
  let h := q 2 - Pulse.wide.pull u*q 2
  have he (n : ℕ) :
      (A n).three (spot 0 u*q) - (A n).three (mask (collars 0) u*q) =
      (A n).nest f (q 1 - g) (q 2) + ((A n).nest f (g-b) h +
        ((A n).nest f h b - (A n).nest b h f)) := by
    have h02 : (2:Fin 3) ≠ 0 := by decide
    have hf : (A n).three (spot 0 u*q) = (A n).nest f (q 1) (q 2) := by
      simp [Stage.three_apply,spot,f,h02]
    have hg : (A n).three (mask (collars 0) u*q) =
        (A n).nest f g (Pulse.wide.pull u*q 2) := by
      simp [Stage.three_apply,mask,collars,f,g,h02]
    rw [hf,hg,Stage.nest_sub,← Stage.nest_split]
  simp_rw [he]
  have h₁ := (ha _ _ (mark_wide u (q 0) (q 1))) (q 2)
  have h₂ := (ha _ _ (mark_bridge u (q 0) g)) h
  have h₃ := (ha _ _ (mark_wide u (q 0) (q 2))) b
  have h₄ := (ha _ _ (bridge_wide u g (q 2))) f
  exact h₁.add (h₂.add (h₃.sub h₄))

theorem Separated.two (ha : Separated A) : Localizes 0 (fun n => (A n).two) :=
  localize_two fun f g h => (ha f g h).1

theorem Separated.three (ha : Separated A) : Localizes 0 (fun n => (A n).three) :=
  localize_three fun f g h => (ha f g h).2

theorem two_limit (ha : WeakLocal A) (hb : Caps (fun n => (A n).two))
    (hg : Growth (fun n => (A n).two)) (hs : Spatial (fun n => (A n).two))
    (f g : R) : Fades (fun n => (A n).bracket f g (A n).seed) :=
  pair hb hg ha.separated.two hs (fun n => (A n).alternating) f g

theorem three_limit (ha : WeakLocal A) (hb : Caps (fun n => (A n).three))
    (hg : Growth (fun n => (A n).three)) (hs : Spatial (fun n => (A n).three))
    (f g h : R) : Fades (fun n => (A n).nest f g h) :=
  tree 0 (by decide) hb hg ha.separated.three hs ![f,g,h]

#print axioms Separated.three
#print axioms two_limit
#print axioms three_limit
end ADM.Quantum.JetWard.Regulated
