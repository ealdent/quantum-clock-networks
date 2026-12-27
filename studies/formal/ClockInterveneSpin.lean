import Formal.ClockInterveneResponse

/-! Exact two-level degrees of freedom inside the guarded Hamiltonian.
At the five sites on which the route guard does not depend, the visible
Z bit is conjugate to a signed flip. These identities hold on the full
512-dimensional space. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Finset
open scoped ComplexConjugate

def FreeSite (i : Site) := (∀ x, enabled i x = true) ∧
  ∀ j x, enabled j (StillGround.flip i x) = enabled j x

theorem hands : FreeSite K ∧ FreeSite Q ∧ FreeSite B ∧ FreeSite X₁ ∧ FreeSite X₂ := by
  refine ⟨⟨fun _ => rfl,?_⟩,⟨fun _ => rfl,?_⟩,⟨fun _ => rfl,?_⟩,
    ⟨fun _ => rfl,?_⟩,⟨fun _ => rfl,?_⟩⟩
  all_goals intro j x; cases j <;> rfl

abbrev spin (i : Site) := S polynomial i
def dial (i : Site) (f : Vector) : Vector := fun x => sign (x i) * f x

theorem linear_H (f g : Vector) (a b : ℂ) (x : Bits) :
    device (fun y => a * f y + b * g y) x = a * device f x + b * device g x :=
  congrFun (H_linear polynomial enabled a b f g) x

theorem spin_self (i : Site) (f : Vector) : spin i (spin i f) = f :=
  flip_involutive polynomial i f

theorem dial_self (i : Site) (f : Vector) : dial i (dial i f) = f := by
  funext x
  simp [dial,← mul_assoc,sign_sq]

theorem spin_dial (i : Site) (f : Vector) :
    spin i (dial i f) = -dial i (spin i f) := by
  funext x
  simp only [spin,S,dial,Pi.neg_apply,show StillGround.flip i x i = !(x i)
    by simp [StillGround.flip]]
  cases x i <;> simp [sign]

theorem other_dial {i j : Site} (h : j ≠ i) (f : Vector) :
    spin j (dial i f) = dial i (spin j f) := by
  funext x
  simp only [spin,S,dial,show StillGround.flip j x i = x i by simp [StillGround.flip,h.symm]]
  ring

theorem spin_H {i : Site} (hi : FreeSite i) (f : Vector) :
    device (spin i f) = spin i (device f) := by
  have h (j : Site) (x : Bits) :
      G polynomial enabled j (spin i f) x = spin i (G polynomial enabled j f) x := by
    by_cases e : enabled j x = true
    · simpa only [G,e,hi.2,if_true,spin,S] using
        congrFun (flip_commute polynomial j i f) x
    simp [G,e,spin,S,hi.2]
  funext x
  change (∑ j, P polynomial enabled j (spin i f) x) =
    phase polynomial i x * ∑ j, P polynomial enabled j f (StillGround.flip i x)
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [P,h]
  simp only [spin,S,P]
  ring

theorem dial_H {i : Site} (hi : FreeSite i) (f : Vector) :
    device (dial i f) = dial i (device f) + dial i (spin i f) := by
  funext x
  suffices (∑ j, (P polynomial enabled j (dial i f) x -
      sign (x i) * P polynomial enabled j f x)) = dial i (spin i f) x by
    rw [sum_sub_distrib, ← Finset.mul_sum] at this
    rw [sub_eq_iff_eq_add] at this
    change (∑ j, P polynomial enabled j (dial i f) x) =
      sign (x i) * (∑ j, P polynomial enabled j f x) + dial i (spin i f) x
    rw [this, add_comm]
  rw [sum_eq_single i]
  · simp only [P,G,hi.1,if_true,show S polynomial i (dial i f) =
      -dial i (spin i f) from spin_dial i f]
    simp only [dial,spin,Pi.neg_apply]
    ring
  · intro j _ ne
    simp only [P,G,show S polynomial j (dial i f) = dial i (spin j f) from other_dial ne f]
    simp only [dial,spin]
    split <;> ring
  · simp

theorem spin_hermitian {i : Site} (hi : FreeSite i) (f g : Vector) :
    bracket f (spin i g) = bracket (spin i f) g := by
  have h (u : Vector) : G polynomial enabled i u = spin i u := by
    funext x
    simp [G,hi.1,spin]
  simpa only [h] using guarded_hermitian polynomial enabled i f g stable

theorem dial_hermitian (i : Site) (f g : Vector) :
    bracket f (dial i g) = bracket (dial i f) g := by
  unfold bracket
  exact sum_congr rfl fun _ _ => by simp [dial]; ring

theorem lower_to_ground {f : Vector} (hf : device f = f) {i : Site} (hi : FreeSite i) :
    device (dial i (f - spin i f)) = 0 := by
  have one : device (f-spin i f) = f-spin i f := by
    have h : device (f-spin i f) = device f - device (spin i f) := by
      simpa [sub_eq_add_neg] using H_linear polynomial enabled 1 (-1) f (spin i f)
    rw [h,spin_H hi,hf]
  have two : spin i (f-spin i f) = spin i f - f := by
    have h : spin i (f-spin i f) = spin i f - spin i (spin i f) := by
      funext x
      simp [spin,S,mul_sub]
    rw [h,spin_self]
  rw [dial_H hi,one,two]
  funext x
  simp [dial]
  ring

end ClockNetwork.Intervene.Relay
