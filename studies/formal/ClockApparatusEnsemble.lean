import Formal.ClockApparatusPool

/-!
Block diagonal tests may know the classical label.
They only have to reproduce the stated local effect on
average. Each reference block is independently centered.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

open Witness Offset
def shuffle (I X Y : Type) : I × X × Y ≃ X × I × Y where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (H : Operator X) (f : I → Reference Y) (w : I → ℂ) (h : weight w = 1)

omit [Fintype X] in
theorem component_law (u : X × I × Y → ℂ) (i : I) :
    slice (shuffle I X Y) (joined H (pooled f w h).law u) i =
      joined H (f i).law (slice (shuffle I X Y) u i) -
        ((f i).center:ℂ) • slice (shuffle I X Y) u i := by
  funext ⟨x,y⟩
  change H (fun z => u (z,i,y)) x + origin (f i) (fun z => u (x,i,z)) y =
    (H (fun z => u (z,i,y)) x + (f i).law (fun z => u (x,i,z)) y) -
    ((f i).center:ℂ)*u (x,i,y)
  rw [origin_action,Witness.miss,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable (T : I → Operator (X × Y))
omit [Fintype X] in
theorem pool_test (t : ∀ i, Commute (joined H (f i).law) (T i)) :
    Commute (joined H (pooled f w h).law) (byLabel (shuffle I X Y) T) := by
  apply LinearMap.ext
  intro u
  have e (i : I) :
      slice (shuffle I X Y) (joined H (pooled f w h).law (byLabel (shuffle I X Y) T u)) i =
      slice (shuffle I X Y) (byLabel (shuffle I X Y) T (joined H (pooled f w h).law u)) i := by
    rw [component_law,inside,inside,component_law,map_sub,map_smul,commute_apply _ _ (t i)]
  funext ⟨x,i,y⟩
  exact congrFun (e i) (x,y)

theorem pool_mean (u : X → ℂ) :
    mean (byLabel (shuffle I X Y) T) (product u (pooled f w h).state) =
      ∑ i, Complex.normSq (w i) * mean (T i) (product u (f i).state) := by
  rw [split_mean]
  refine sum_congr rfl fun i _ => ?_
  have e : slice (shuffle I X Y) (product u (pooled f w h).state) i =
      w i • product u (f i).state := by
    funext ⟨x,y⟩
    exact mul_left_comm _ _ _
  rw [e,scaled_mean]

def average (M : Operator X) :=
  ∃ T : I → Operator (X × Y),
    (∀ i, Effect (T i)) ∧ (∀ i, Commute (joined H (f i).law) (T i)) ∧
    ∀ u, (∑ i, Complex.normSq (w i) * mean (T i) (product u (f i).state)) = mean M u

theorem pooled_effect (M : Operator X) (z : average H f w M) : (pooled f w h).realizes H M := by
  obtain ⟨V,g,c,b⟩ := z
  refine ⟨byLabel (shuffle I X Y) V,byLabel_effect _ _ g,pool_test H f w h V c,?_⟩
  intro u
  rw [pool_mean,b]

end ClockNetwork.Apparatus
