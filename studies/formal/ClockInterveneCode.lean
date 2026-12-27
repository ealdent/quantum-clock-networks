import Formal.ClockInterveneControls
import Formal.ClockStillRead

/-! Two logical question coordinates of the original Hamiltonian.
No physical term is released. The pulse commands are ordinary translations
in these coordinates. The energy is the number of minus signs in their
Fourier basis. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open scoped ComplexConjugate
open StillModel StillModel.Site StillGround Finset Complex

abbrev Labels := Bool → Bool → ℂ

def normalizer : ℂ := ((Real.sqrt 2 / 16 : ℝ) : ℂ)

theorem normalizer_sq : normSq normalizer = 1/128 := by
  rw [normalizer,normSq_ofReal,← pow_two,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

def encode (f : Labels) : Vector :=
  fun x => normalizer * f (x X₁) (x X₂) * sign (polynomial x)

def push (i j : Bool) (f : Labels) : Labels := fun a b => f (a ^^ i) (b ^^ j)

def size (f : Labels) := ∑ i, ∑ j, normSq (f i j)

theorem counts (u : Bool → Bool → ℝ) :
    (∑ x : Bits, u (x X₁) (x X₂)) = 128 * ∑ a, ∑ b, u a b := by
  let f (x : Bits) := u (x X₁) (x X₂)
  have h (x : Bits) :
      f x + f (StillGround.flip X₁ x) + f (StillGround.flip X₂ x) +
      f (StillGround.flip X₁ (StillGround.flip X₂ x)) = ∑ a, ∑ b, u a b := by
    simp [f, StillGround.flip]
    cases x X₁ <;> cases x X₂ <;> simp <;> ring
  have a := congrArg (fun g : Bits → ℝ => ∑ x, g x) (funext h)
  change (∑ x, f x) = _
  dsimp only at a
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    StillModel.count, nsmul_eq_mul] at a
  have b (i : Site) (g : Bits → ℝ) :
      (∑ x, g (StillGround.flip i x)) = ∑ x, g x := Equiv.sum_comp (switchEquiv i) g
  rw [b X₂ (fun x => f (StillGround.flip X₁ x)), b X₁ f, b X₂ f] at a
  norm_num at a ⊢
  linarith

theorem encoded_norm (f : Labels) : mass (encode f) = size f := by
  simp only [mass, encode, map_mul, normalizer_sq, signs, mul_one, ← Finset.mul_sum]
  rw [counts (fun a b => normSq (f a b))]
  unfold size
  ring

theorem drive_labels (i j : Bool) (f : Labels) : drive i j (encode f) = encode (push i j f) := by
  have h (d : Bool) (g : Labels) :
      pulse d (encode g) = encode (push (!d) d g) := by
    funext x
    simp only [pulse,S,phase,encode]
    rw [mul_mul_mul_comm, sign_sq, mul_one]
    cases d <;> simp [source,StillGround.flip,push] <;> ring
  cases i <;> cases j <;> simp [drive,h] <;> congr 1 <;> funext a b <;> simp [push]

def smallH (f : Labels) : Labels := fun a b => f a b - (f (!a) b + f a (!b))/2

theorem encoded_law (f : Labels) : device (encode f) = encode (smallH f) := by
  funext x
  have off (i : Site) (a : i ≠ X₁) (b : i ≠ X₂) : P polynomial enabled i (encode f) x = 0 := by
    have h : S polynomial i (encode f) x = encode f x := by
      simp only [S,phase,encode,show StillGround.flip i x X₁ = x X₁ by
        simp [StillGround.flip, Ne.symm a], show StillGround.flip i x X₂ = x X₂ by
        simp [StillGround.flip, Ne.symm b]]
      rw [mul_mul_mul_comm, sign_sq]
      ring
    simp [P,G,h]
  have e : (univ : Finset Site) = {D,B,X₁,X₂,A₁,A₂,Q,K,W} := by decide
  unfold device H
  rw [e]
  simp [off]
  have a : S polynomial X₁ (encode f) x = encode (push true false f) x :=
    congrFun (drive_labels true false f) x
  have b : S polynomial X₂ (encode f) x = encode (push false true f) x :=
    congrFun (drive_labels false true f) x
  simp only [P,G,enabled,if_true,a,b]
  simp [encode,push,smallH]
  ring

def dm (f : Vector) : Kernel := fun x y => f x * conj (f y)

theorem dm_trace {f : Vector} (n : mass f = 1) : normalized (dm f) := by
  unfold normalized dm
  simpa [mass,mul_conj] using congrArg ofReal n

theorem eigen_stationary {f : Vector} {E : ℝ}
    (h : ∀ x, device f x = E * f x) : Stationary (dm f) := by
  have conj_rule (x : Bits) : device (fun z => conj (f z)) x = conj (device f x) := by
    simp only [device,H,map_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold P G S phase
    split <;> simp [map_ofNat]
  intro x y
  change device (fun z => f z * conj (f y)) x - device (fun z => f x * conj (f z)) y = 0
  rw [show (fun z => f z * conj (f y)) = fun z => conj (f y) * f z from
    funext fun _ => mul_comm _ _, scale_device, scale_device (f x) (fun z => conj (f z)),
    conj_rule,h,h,map_mul,conj_ofReal]
  ring

/-- Actual X measurements give the original two route amplitudes for
each label. Reading no question labels means summing over all of them. -/
theorem measured (f : Labels) (d i j q k b a u w : Bool) :
    StillRead.read (encode f) d i j q k b a u w =
      if b = d ∧ a = (d && j) ∧ u = (!d && i) ∧ w = (d && k && !q) then
        4 * (normalizer * f i j) else 0 := by
  exact StillRead.amplitude (fun _ => normalizer * f i j) d i j q k b a u w

end ClockNetwork.Intervene.Relay
