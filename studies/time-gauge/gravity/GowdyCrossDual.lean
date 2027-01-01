import GowdyCrossDualPotential

/-! # The conserved jump and the criterion for a periodic dual

A periodic input can have a nonzero dual jump. The obstruction is
the total canonical scalar momentum. Both the base point and the
observation point can be chosen anywhere at positive time. -/

noncomputable section
namespace ADM.Gowdy.Cross
open MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 760000

variable {f ψ χ : Field} {s t : ℝ}

open Real

private theorem spatial_jump (h : Dual f ψ) (hp : Periodic f) (hψ : Regular ψ)
    (hs : 0 < s) (x : ℝ) :
    ψ (s,x+2*π) - ψ (s,x) = ψ (s,2*π) - ψ (s,0) := by
  let g := fun y => ψ (s,y+2*π) - ψ (s,y)
  have hd (y : ℝ) (_ : y ∈ uIcc 0 x) : HasDerivAt g 0 y := by
    have d : HasDerivAt (fun a => ψ (s,a+2*π)) (dx ψ (s,y+2*π) * 1) y :=
      (hψ.x (s,y+2*π) hs).comp (h₂ := fun a => ψ (s,a)) y
        ((hasDerivAt_id' y).add_const (2*π))
    have e := d.sub (hψ.x (s,y) hs)
    rw [mul_one,h.x (s,y+2*π) hs,h.x (s,y) hs] at e
    simp only [hp.time s hs y,sub_self] at e
    exact e
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ))
    hd intervalIntegrable_const
  simpa [g,sub_eq_zero] using he.symm

theorem Dual.jump (h : Dual f ψ) (hf : Smooth2 f) (hp : Periodic f) (hψ : Regular ψ)
    (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ψ (t,x+2*π) - ψ (t,x) = ∫ y in 0..2*π, s * dt f (s,y) := by
  have he : (∫ u in s..t, u * dx f (u,x+2*π)) = ∫ u in s..t, u * dx f (u,x) := by
    apply intervalIntegral.integral_congr
    intro u hu
    exact congrArg (u * ·) (hp.space hf.regular u (time_pos hs ht hu) x)
  rw [h.time_difference hf hψ hs ht,h.time_difference hf hψ hs ht] at he
  rw [h.space_difference hf hψ hs,← spatial_jump h hp hψ hs x]
  linarith only [he]

theorem Dual.periodic_iff (h : Dual f ψ) (hf : Smooth2 f) (hp : Periodic f)
    (hψ : Regular ψ) (hs : 0 < s) :
    Periodic ψ ↔ (∫ x in 0..2*π, s * dt f (s,x)) = 0 := by
  constructor
  · intro k
    rw [← h.jump hf hp hψ hs hs 0,k s hs 0,sub_self]
  intro hz t ht x
  exact sub_eq_zero.mp ((h.jump hf hp hψ hs ht x).trans hz)

theorem dual_jump (hf : Smooth2 f) (hw : Solves f) (hp : Periodic f)
    (hs : 0 < s) (ht : 0 < t) (c x : ℝ) :
    dual f s c (t,x+2*π) - dual f s c (t,x) = ∫ y in 0..2*π, s * dt f (s,y) :=
  (dual_dual hf hw hs c).jump hf hp (dual_smooth hf hw hs c).regular hs ht x

theorem dual_periodic_iff (hf : Smooth2 f) (hw : Solves f) (hp : Periodic f)
    (hs : 0 < s) (c : ℝ) :
    Periodic (dual f s c) ↔ (∫ x in 0..2*π, s * dt f (s,x)) = 0 :=
  (dual_dual hf hw hs c).periodic_iff hf hp (dual_smooth hf hw hs c).regular hs

theorem dual_conserved (hf : Smooth2 f) (hw : Solves f) (hp : Periodic f)
    (hs : 0 < s) (ht : 0 < t) :
    (∫ x in 0..2*π, t * dt f (t,x)) = ∫ x in 0..2*π, s * dt f (s,x) := by
  have h := dual_dual hf hw hs 0
  rw [h.space_difference hf (dual_smooth hf hw hs 0).regular ht]
  simpa only [zero_add] using dual_jump hf hw hp hs ht 0 0

/-- A regular dual can exist only for a solution of the original wave equation. -/
theorem Dual.compatibility (h : Dual f ψ) (hf : Regular f) (hψ : Regular ψ) : Solves f := by
  intro p hp
  have ht : dt (fun q => q.1 * dt f q) p = 1 * dt f p + p.1 * dt (dt f) p :=
    ((hasDerivAt_id' p.1).mul (hf.tt p hp)).deriv
  have hx : dx (fun q => q.1 * dx f q) p = p.1 * dx (dx f) p :=
    ((hf.xx p hp).const_mul p.1).deriv
  have he := hψ.mixed p hp
  rw [dt_congr h.x p hp,dx_congr h.t p hp,ht,hx] at he
  rw [wave]
  field_simp
  linear_combination he

theorem exists_periodic_dual_iff (hf : Smooth2 f) (hp : Periodic f)
    (hs : 0 < s) (c : ℝ) :
    (∃ ψ : Field, Smooth2 ψ ∧ Dual f ψ ∧ Periodic ψ ∧ ψ (s,0) = c) ↔
      Solves f ∧ (∫ x in 0..2*π, s * dt f (s,x)) = 0 := by
  constructor
  · rintro ⟨ψ,hψ,h,hp',_⟩
    exact ⟨h.compatibility hf.regular hψ.regular,(h.periodic_iff hf hp hψ.regular hs).mp hp'⟩
  rintro ⟨hw,hz⟩
  exact ⟨dual f s c,dual_smooth hf hw hs c,dual_dual hf hw hs c,
    (dual_periodic_iff hf hw hp hs c).mpr hz,dual_base f s c⟩

#print axioms Dual.jump
#print axioms Dual.periodic_iff
#print axioms dual_jump
#print axioms dual_periodic_iff
#print axioms dual_conserved
#print axioms Dual.compatibility
#print axioms exists_periodic_dual_iff

end ADM.Gowdy.Cross
