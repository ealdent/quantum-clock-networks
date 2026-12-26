import Formal.ClockInterveneSpin

/-! Project the acceptance observable applied to the ground state onto
energy one. The route-dependent remainder is exactly orthogonal to *all*
energy-one states, including the ones outside the label code. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Complex Finset
open scoped ComplexConjugate

variable {g f : Vector}

theorem ground_form (h : device g = 0) :
    ∃ c : ℂ, ∀ x, g x = c * sign (polynomial x) :=
  (kernel_iff polynomial enabled g stable connected).mp h

theorem ground_flip (h : device g = 0) (i : Site) : spin i g = g := by
  obtain ⟨c,u⟩ := ground_form h
  funext x
  simp only [spin,S,phase,u]
  rw [mul_mul_mul_comm, sign_sq]
  ring

theorem ground_orthogonal (a : device g = 0) (b : device f = 0) (i : Site) :
    bracket (dial i g) f = 0 := by
  obtain ⟨c,u⟩ := ground_form a
  obtain ⟨d,v⟩ := ground_form b
  let p (x : Bits) := conj (dial i g x) * f x
  have h (x : Bits) : p (StillGround.flip i x) = -p x := by
    simp only [p,dial,u,v,show StillGround.flip i x i = !(x i) by simp [StillGround.flip],
      map_mul,sign_real]
    cases x i <;> cases polynomial x <;> cases polynomial (StillGround.flip i x) <;>
      simp [sign]
  have t : (∑ x, p (StillGround.flip i x)) = ∑ x, p x := Equiv.sum_comp (switchEquiv i) p
  simp only [h,sum_neg_distrib] at t
  change (∑ x, p x) = 0
  linear_combination -t/2

theorem orthogonal_energies (a : device g = 0) (b : device f = f) :
    bracket g f = 0 := by
  have k : bracket g (device f) = bracket (device g) f :=
    hermitian_H polynomial enabled g f stable
  rw [a,b] at k
  simpa [bracket] using k

theorem residual_zero (a : device g = 0) (b : device f = f)
    {i : Site} (hi : FreeSite i) (ne : i ≠ D) :
    bracket (dial i (dial D g)) f = 0 := by
  let v := dial i (dial D g)
  have s : spin i v = -v := by
    unfold v
    rw [spin_dial,other_dial ne,ground_flip a]
  have m := ground_orthogonal a (lower_to_ground b hi) D
  rw [dial_hermitian] at m
  have r : bracket v (f-spin i f) = bracket v f - bracket v (spin i f) := by
    simp [bracket,mul_sub,sum_sub_distrib]
  change bracket v (f-spin i f) = 0 at m
  rw [r,spin_hermitian hi,s] at m
  have n : bracket (-v) f = -bracket v f := by simp [bracket,sum_neg_distrib]
  rw [n] at m
  change bracket v f = 0
  linear_combination m/2

def visible (e : Bool) (g : Vector) : Vector :=
  fun x => (sign (x X₁) + sign e * sign (x X₂))/2 * g x

def reflected (e : Bool) (g : Vector) : Vector := fun x => g (reflectBits e x)

theorem split_reflection (a : device g = 0) (e : Bool) (x : Bits) :
    reflected e g x = visible e g x +
      (dial X₁ (dial D g) x - sign e * dial X₂ (dial D g) x)/2 := by
  have h : g (reflectBits e x) =
      sign (x (source (x D))) * sign (x D && e) * g x := by
    obtain ⟨c,t⟩ := ground_form a
    rw [t,t,← change_sign]
    linear_combination -c * sign (polynomial (reflectBits e x)) * sign_sq (polynomial x)
  rw [reflected,h]
  cases d : x D <;> simp [visible,dial,d,source,show sign false = 1 by rfl,show sign true = -1 by rfl] <;> ring

theorem projected (a : device g = 0) (b : device f = f) (e : Bool) :
    bracket (reflected e g) f = bracket (visible e g) f := by
  have h₁ := residual_zero a b hands.2.2.2.1 (by decide)
  have h₂ := residual_zero a b hands.2.2.2.2 (by decide)
  calc
    _ = bracket (visible e g) f + ((2 : ℂ)⁻¹) *
        (bracket (dial X₁ (dial D g)) f - sign e * bracket (dial X₂ (dial D g)) f) := by
      simp only [bracket, Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [split_reflection a]
      simp only [map_add,map_div₀,map_sub,map_mul,sign_real,map_ofNat]
      ring
    _ = _ := by rw [h₁,h₂]; ring

theorem visible_mass (a : device g = 0) (e : Bool) :
    StillGround.mass (visible e g) = StillGround.mass g / 2 := by
  obtain ⟨c,h⟩ := ground_form a
  let p := fun x => normSq (visible e g x)
  have pair (x : Bits) : p x + p (StillGround.flip X₁ x) = normSq (g x) := by
    simp only [p,visible,h,map_mul,signs,
      show StillGround.flip X₁ x X₁ = !(x X₁) by rfl, show StillGround.flip X₁ x X₂ = x X₂ by rfl]
    cases e <;> cases x X₁ <;> cases x X₂ <;> norm_num [sign]
  have t := congrArg (fun f : Bits → ℝ => ∑ x, f x) (funext pair)
  dsimp only at t
  rw [sum_add_distrib, show (∑ x, p (StillGround.flip X₁ x)) = ∑ x, p x from
    Equiv.sum_comp (switchEquiv X₁) p] at t
  change (∑ x, p x) = (∑ x, normSq (g x)) / 2
  linarith

end ClockNetwork.Intervene.Relay
