import ScalarWardTrade

/-!
# A third active slot turns a pair trade into a vanishing cross term

The whole pair changes legs, leaving that third slot behind on a separate
support. No individual ordering of the commutator is tested or bounded.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type} [DecidableEq ι] {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

variable {j : ι} {S : Finset ι}

theorem Trade.separate (hd : Trade o i T) (hc : Caps T) (hl : Leg o T)
    (hi : i ≠ o) (hjo : j ≠ o) (hji : j ≠ i)
    {f g : ι → R} (he : Apart (f o) (g o)) :
    Tendsto (fun n => ⟪T n f,T n g⟫_ℝ) atTop (𝓝 0) := by
  obtain ⟨a,b,ha,hb,h₀,h₁,h₂⟩ := Commutator.masks he
  let F := Function.update f i (a*f i)
  let G := Function.update g i (b*g i)
  let U := Function.update F j (a*F j)
  have hF : F o=f o := Function.update_of_ne hi.symm _ _
  have hG : G o=g o := Function.update_of_ne hi.symm _ _
  have hU : U o=f o := (Function.update_of_ne hjo.symm _ _).trans hF
  have hUi : U i=a*f i := (Function.update_of_ne hji.symm _ _).trans (Function.update_self ..)
  have hGi : G i=b*g i := Function.update_self ..
  have hUj : U j=a*F j := Function.update_self ..
  have hp := hd U G (by rwa [hU,hG]) (by rw [hU,hGi]; exact h₀ _)
    (by rw [hUi,hG]; exact h₁ _) (by rw [hUi,hGi]; exact h₂ _ _)
  have hv : Fades (fun n => T n (barter o i U G)) := by
    apply hl.away (j:=j)
    rw [barter,Function.update_of_ne hi.symm,Function.update_self,hG,
      Function.update_of_ne hji,Function.update_of_ne hjo,hUj]
    exact Commutator.reverse (h₁ _)
  have hz := (hc (barter o i G U)).inner_zero hv
  have hx : Fades (fun n => T n F - T n U) := hl.keep hjo (by rw [hF]; exact ha _)
  have hy : Fades (fun n => T n f - T n F) := hl.keep hi (ha _)
  have hw : Fades (fun n => T n g - T n G) := hl.keep hi (hb _)
  have h := (((hp.add hz).add (hw.matrix (hc U))).add ((hc g).inner_zero hx)).add
    ((hc g).inner_zero hy)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards with n
  simp only [inner_sub_left,inner_sub_right]
  ring

theorem Trade.center (hd : Trade o i T) (hc : Caps T) (hl : Leg o T)
    (hi : i ≠ o) (hjo : j ≠ o) (hji : j ≠ i) : Center o T := by
  intro f g he
  have h := (hd.separate hc hl hi hjo hji he).sub (hd.separate hc hl hi hjo hji
    (f:=Function.update f o (g o)) (g:=Function.update g o (f o))
    (by rw [Function.update_self,Function.update_self]; exact Commutator.reverse he))
  rwa [sub_zero] at h

#print axioms Trade.separate
#print axioms Trade.center
end ADM.Quantum.ScalarWard.Depth
