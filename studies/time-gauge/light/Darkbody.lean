import Litbody

/- **The conditions of `Litbody.Lit` can be met.** This is the simplest case: a body with one level and no light at all. It shows only that the conditions do not contradict each other. It says nothing about real light. -/
namespace Darkbody
open MeasureTheory ContinuousLinearMap
open OneTime (turn)
open Courses Meanbound Bodycourse Drifting Litbody

theorem dark_course : Course (Measure.dirac ()) (fun _ z => z) (fun _ => LinearIsometryEquiv.refl ℂ ℂ) (fun _ => (0 : ℂ →L[ℂ] ℂ)) (fun _ => (1 : ℂ)) (fun _ => 0) 0 0 where
  keeps := fun _ => MeasurePreserving.id _
  start := fun _ => rfl
  goes := fun _ _ _ => rfl
  sym := fun _ => map_zero _
  inside := memLp_const 1
  whole := by simp
  small := memLp_const 0
  rest := by simp
  moves := fun z t => by
    have e : (fun t : ℝ => (LinearIsometryEquiv.refl ℂ ℂ).symm (along (fun _ z => z) (fun _ : Unit => (1 : ℂ)) 0 z t)) = fun _ => 1 := funext fun t => by
      simp [along, turn]
      rfl
    rw [e]
    simpa using hasDerivAt_const t (1 : ℂ)

theorem dark_lit : Lit (Measure.dirac ()) (fun _ z => z) (fun _ => LinearIsometryEquiv.refl ℂ ℂ) (fun _ => 0) (fun _ => (1 : ℂ)) (fun _ => 0) 0 0 0 ⊤ (fun _ => 0) 0 0 0 0 1 1 where
  course := dark_course
  law := fun v t => by simpa using hasDerivAt_const t v
  self := map_zero _
  seen :=
    { flow := measurable_snd, state := stronglyMeasurable_const, remainder := stronglyMeasurable_const, forces := stronglyMeasurable_const, size := measurable_const, pos := fun _ => le_rfl, force := fun _ => by simp,
      field := fun u _ _ => by simp [Atmost], d0 := le_rfl, K0 := le_rfl }
  inD := fun _ => Submodule.mem_top
  g0 := le_rfl
  A0 := le_rfl
  potential := ⟨fun _ _ => 0, fun z u => hasDerivAt_const u _, stronglyMeasurable_const, by simp [Atmost]⟩
  L0 := le_rfl
  s0 := one_pos
  sT := le_rfl
  turns := fun u _ _ => by simp [Atmost]

theorem dark_still : Hardly (Measure.dirac ()) (fun _ z => z) (fun _ : Unit => (1 : ℂ)) 1 0 := fun u _ _ => by simp [Atmost, gone]

#print axioms dark_course
#print axioms dark_lit
#print axioms dark_still
end Darkbody
