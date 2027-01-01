import ScalarWardLocal

/-!
# From exchange of disjoint commutators to the scalar law at the middle

Individually unbounded orderings are allowed. Every estimate here is on a
commutator vector, a matrix element of two of them or the cutoff error in
one such vector.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Commutator
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]


variable {A : Scheme E}

variable {f g h l u v r s : R}

theorem bounded (hc : Second A 2) (f g h l : R) :
    Capped (fun n => vector A n f g h l) := hc f g [h,l] rfl

theorem Ward.cut₂ (hw : Ward A) {a : R} (he : Apart f (g-a*g)) (h l : R) :
    Fades (fun n => vector A n f g h l - vector A n f (a*g) h l) := by
  have hh := hw.off _ _ he [h,l] rfl
  convert hh using 1
  funext n
  simp only [vector,Stage.bracket_apply,map_sub,LinearMap.sub_apply]
  abel

theorem Ward.cut₃ (hw : Ward A) {a : R} (he : Apart f (h-a*h)) (g l : R) :
    Fades (fun n => vector A n f g h l - vector A n f g (a*h) l) := by
  simpa only [vector,Stage.word,map_sub,LinearMap.sub_apply] using hw.far he g l

theorem Ward.separate (hw : Ward A) (hc : Second A 2) (hb : Between A)
    (hu : Apart f u) (g h l v r s : R) :
    Tendsto (fun n => ⟪vector A n f g h l,vector A n u v r s⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨a,b,ha,hb',hf,hu',hab⟩ := masks hu
  have h₀ := hb.swap hu (hf v) (hu' g) (hab g v) (a*h) l r s
  have h₁ := (bounded hc f (a*g) r s).inner_zero (hw.far (reverse (hu' h)) (b*v) l)
  have h₂ := (hw.cut₂ (hb' v) r s).matrix (bounded hc f (a*g) (a*h) l)
  have h₃ := (bounded hc u v r s).inner_zero (hw.cut₃ (ha h) (a*g) l)
  have h₄ := (bounded hc u v r s).inner_zero (hw.cut₂ (ha g) h l)
  have e := (((h₀.add h₁).add h₂).add h₃).add h₄
  simp only [add_zero] at e
  apply e.congr'
  filter_upwards with n
  simp only [inner_sub_left,inner_sub_right]
  ring

theorem Ward.center (hw : Ward A) (hc : Second A 2) (hb : Between A) :
    Depth.Center (0 : Fin 4) (out A 2) := by
  intro f g hg
  have row (a b : Fin 4 → R) (he : Apart (a 0) (b 0)) :
      Tendsto (fun n => ⟪out A 2 n a,out A 2 n b⟫_ℝ) atTop (𝓝 0) := by
    simp only [out_vec]
    exact hw.separate hc hb he _ _ _ _ _ _
  have e := (row f g hg).sub (row (Function.update f 0 (g 0)) (Function.update g 0 (f 0))
    (by simpa only [Function.update_self] using reverse hg))
  rwa [sub_zero] at e

theorem Ward.vanish (hw : Ward A) (hc : Second A 2) (hr : Lower (out A 2)) (hb : Between A)
    (f g : R) (w : List R) (he : w.length = 2) :
    Fades (fun n => (A n).bracket f g ((A n).word w)) := by
  obtain ⟨h,l,rfl⟩ := List.length_eq_two.mp he
  have e := Depth.vanish (out_caps hc) hr hw.tracks (hw.center hc hb) ![f,g,h,l]
  simpa [out_vec,vector] using e

theorem commutator_only (hw : Ward A) (hc : Second A 2) (hr : Smeared A)
    (h₀ : WeakAt A 4 2) (h₁ : WeakAt A 3 3)
    (f g : R) (w : List R) (he : w.length = 2) :
    Fades (fun n => (A n).bracket f g ((A n).word w)) :=
  hw.vanish hc (exchange_regular hr _ _).lower (between h₀ h₁) f g w he

#print axioms Ward.separate
#print axioms Ward.center
#print axioms Ward.vanish
#print axioms commutator_only
end ADM.Quantum.ScalarWard.Commutator
