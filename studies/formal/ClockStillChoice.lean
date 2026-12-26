import Formal.ClockStillModel

/-! Removing precisely one penalty frees a logical qubit. A symmetry
exchanges it with another local bit, with neither a blank nor a discard.
The symmetry touches the route mode D. -/
noncomputable section
namespace ClockNetwork.StillChoice
open StillGround StillModel StillModel.Site

def released (i : Site) (x : Bits) := if i = Q then false else enabled i x

theorem stable_free : Stable released := by
  intro i x
  simp only [released, stable i x]

def code (c : Bool → ℂ) : Ket Site := fun x => c (x Q) * sign (polynomial x)

theorem free (f : Ket Site) :
    H polynomial released f = 0 ↔ ∃ c, f = code c := by
  have e := slice_kernel_iff polynomial released f stable_free D Q (by decide)
    (fun _ => rfl) (fun _ => rfl) (by
      intro j hj hq x
      cases j <;> first | rfl | contradiction)
  simpa only [code, funext_iff] using e

def put (x : Bits) (r : Bool) : Bits := fun i => if i = Q then r else x i

@[simp] theorem put_q (x : Bits) (r : Bool) : put x r Q = r := rfl
@[simp] theorem put_id (x : Bits) : put x (x Q) = x := by
  funext i
  cases i <;> rfl
@[simp] theorem put_twice (x : Bits) (r s : Bool) : put (put x r) s = put x s := by
  funext i
  cases i <;> rfl

def arm (r : Bool) (a : ℂ) := code (fun b => if b = r then a else 0)

/-- The extra constraint is just the Z pin at Q. -/
theorem pinned (f : Ket Site) (r : Bool) :
    (H polynomial released f = 0 ∧ ∀ x, x Q ≠ r → f x = 0) ↔ ∃ a, f = arm r a := by
  rw [free]
  constructor
  · rintro ⟨⟨c,rfl⟩, h⟩
    refine ⟨c r, ?_⟩
    funext x
    by_cases eq : x Q = r
    · simp [code, arm, eq]
    · rw [h x eq]
      simp [code, arm, eq]
  · rintro ⟨a,rfl⟩
    exact ⟨⟨_,rfl⟩, fun x hx => by simp [arm, code, hx]⟩

/-- The sign correction references only D,K,W in addition to the
two exchanged registers Q and R. -/
def correction (x : Bits) (r : Bool) :=
  sign (((x Q) ^^ r) && x D && x K && x W)

theorem ratio (x : Bits) (r : Bool) :
    correction x r = sign (polynomial x) * sign (polynomial (put x r)) := by
  by_cases eq : r = x Q
  · subst r
    rw [put_id, sign_sq]
    simp [correction, sign]
  · have hr : r = !x Q := by cases h : x Q <;> cases r <;> simp_all
    have hp : put x r = StillGround.flip Q x := by
      funext j
      cases j <;> first | rfl | exact hr
    rw [hp, ← sign_xor, difference Q x rfl]
    simp [correction, rule, hr]

abbrev Pair := Bool → Ket Site

def exchange (f : Pair) : Pair := fun r x => correction x r * f (x Q) (put x r)

theorem reversible (f : Pair) : exchange (exchange f) = f := by
  funext r x
  simp only [exchange, ratio, put_q, put_twice, put_id]
  rw [← mul_assoc, mul_comm (sign (polynomial (put x r))) (sign (polynomial x)),
    mul_mul_mul_comm, sign_sq, sign_sq, one_mul, one_mul]

theorem linear (a b : ℂ) (f g : Pair) :
    exchange (a • f + b • g) = a • exchange f + b • exchange g := by
  funext r x
  simp only [exchange, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

def reindex : (Bool × Bits) ≃ (Bool × Bits) where
  toFun p := (p.2 Q, put p.2 p.1)
  invFun p := (p.2 Q, put p.2 p.1)
  left_inv := by rintro ⟨r,x⟩; simp
  right_inv := by rintro ⟨r,x⟩; simp

theorem isometry (f : Pair) :
    ∑ r, mass (exchange f r) = ∑ r, mass (f r) := by
  have h := Equiv.sum_comp reindex (fun p => Complex.normSq (f p.1 p.2))
  have s (x : Bits) (r : Bool) : Complex.normSq (correction x r) = 1 := by
    unfold correction sign
    split <;> simp
  simpa [mass, exchange, s, reindex, Fintype.sum_prod_type] using h

/-- Even correlated amplitudes are simply transposed on the two
logical registers. This result holds for arbitrary extra spectator indices
by applying it separately to each coefficient. -/
theorem encoded (c : Bool → Bool → ℂ) :
    exchange (fun r => code (c r)) = fun r => code (fun q => c q r) := by
  funext r x
  simp only [exchange, ratio, code, put_q]
  rw [mul_mul_mul_comm, sign_sq, mul_one, mul_comm]

theorem replace (r : Bool) (c : Bool → ℂ) :
    exchange (fun s => if s = r then code c else 0) = fun s => arm r (c s) := by
  have h := encoded (fun s q => if s = r then c q else 0)
  have e : (fun s => if s = r then code c else 0) =
      fun s => code (fun q => if s = r then c q else 0) := by
    funext s x
    split <;> simp [code]
  rw [e]
  exact h

theorem preserved (f : Pair) (h : ∀ r, H polynomial released (f r) = 0) :
    ∀ r, H polynomial released (exchange f r) = 0 := by
  choose c hc using fun r => (free (f r)).mp (h r)
  rw [funext hc, encoded]
  exact fun _ => (free _).mpr ⟨_, rfl⟩

private theorem unchanged (i : Site) (x : Bits) (r : Bool) :
    released i (put x r) = released i x := by
  cases i <;> rfl

private theorem commute_bit (i : Site) (f : Pair) (r : Bool) (x : Bits) :
    G polynomial released i (exchange f r) x =
      correction x r * G polynomial released i (f (x Q)) (put x r) := by
  by_cases e : released i x = true
  · have h : i ≠ Q := by rintro rfl; contradiction
    have keep : StillGround.flip i x Q = x Q := by simp [StillGround.flip, Ne.symm h]
    have move : put (StillGround.flip i x) r = StillGround.flip i (put x r) := by
      funext j
      by_cases a : j = Q <;> simp [StillGround.flip, put, a, Ne.symm h]
    simp only [G, unchanged, e, if_true, S, exchange, ratio, phase, keep, move]
    let a := sign (polynomial x)
    let b := sign (polynomial (StillGround.flip i x))
    let c := sign (polynomial (put x r))
    let d := sign (polynomial (StillGround.flip i (put x r)))
    let t := f (x Q) (StillGround.flip i (put x r))
    change a*b*(b*d*t) = a*c*(c*d*t)
    rw [show a*b*(b*d*t) = (b*b)*(a*d*t) by ring, show b*b=1 from sign_sq _,
      show a*c*(c*d*t) = (c*c)*(a*d*t) by ring, show c*c=1 from sign_sq _]
  · simp [G, unchanged, e, exchange]

/-- This is a symmetry on the entire space, including excited states,
of the law with just the Q term removed. -/
theorem symmetry (f : Pair) (r : Bool) :
    H polynomial released (exchange f r) = exchange (fun s => H polynomial released (f s)) r := by
  funext x
  change (∑ i, P polynomial released i (exchange f r) x) =
    correction x r * ∑ i, P polynomial released i (f (x Q)) (put x r)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [P, commute_bit, exchange]
  ring

end ClockNetwork.StillChoice
