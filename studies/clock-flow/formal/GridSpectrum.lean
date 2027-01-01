import ClockFlow.Latch
import ClockFlow.FunctionTest

/-! The alarm implication through uniqueness of the wrapped spectral law.
I n f is integration of z^n f(z) over a probability on the unit circle. -/
noncomputable section
namespace ClockFlow.Latch
open Filter Topology Calibration
variable {K : Set ℂ} [CompactSpace K]

structure Moments (K : Set ℂ) [CompactSpace K] where
  I : ℤ → C(K,ℂ) → ℂ
  cont : ∀ i, Continuous (I i)
  add : ∀ i f g, I i (f+g) = I i f + I i g
  scale : ∀ i r f, I i ((ContinuousMap.const K r)*f) = r * I i f
  up : ∀ i f, I i (coord K*f) = I (i+1) f
  down : ∀ i f, I i (star (coord K)*f) = I (i-1) f

theorem unique {a b : Moments K} (f : C(K,ℂ)) :
    ∀ i g, (∀ j, a.I j g = b.I j g) → a.I i (f*g) = b.I i (f*g) := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro i g e
    rw [a.scale,b.scale,e]
  | id =>
    intro i g e
    rw [a.up,b.up,e]
  | star_id =>
    intro i g e
    rw [a.down,b.down,e]
  | add f z p q =>
    intro i g e
    rw [add_mul,a.add,b.add,p i g e,q i g e]
  | mul f z p q =>
    intro i g e
    rw [mul_assoc]
    exact p i _ fun j => q j g e
  | frequently f hf =>
    intro i g e
    have m : Continuous (fun q : C(K,ℂ) => a.I i (q*g)) :=
      (a.cont i).comp (continuous_id.mul continuous_const)
    have n : Continuous (fun q : C(K,ℂ) => b.I i (q*g)) :=
      (b.cont i).comp (continuous_id.mul continuous_const)
    apply (isClosed_eq m n).mem_of_frequently_of_tendsto
      (f := _root_.id) (b := 𝓝 f) _ tendsto_id
    exact hf.mono fun _ w => w i g e

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M : H → H} {v : ℤ → Unit → H} {a b : Moments K}

theorem wrapped (g : Grid v M) (meas : ∀ n, a.I n 1 = inner ℂ (v 0 ()) (v n ()))
    (norm : a.I 0 1 = 1) (haar : ∀ n, b.I n 1 = if n = 0 then 1 else 0)
    (f : C(K,ℂ)) : a.I 0 f = b.I 0 f := by
  have z (n : ℤ) : a.I n 1 = b.I n 1 := by
    rw [haar]
    split_ifs with e
    · exact e ▸ norm
    rw [meas]
    exact all_dates g (Ne.symm e) () ()
  simpa using unique (a := a) (b := b) f 0 1 z

/-- For a continuous tent bounded above by fractional energy,
its uniform integral is (1-δ)/2. Endpoints join at zero. -/
theorem threshold {E : ℝ} (g : Grid v M)
    (meas : ∀ n, a.I n 1 = inner ℂ (v 0 ()) (v n ()))
    (norm : a.I 0 1 = 1) (haar : ∀ n, b.I n 1 = if n = 0 then 1 else 0)
    (tents : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ f, (a.I 0 f).re ≤ E ∧ (b.I 0 f).re = (1-δ)/2) : 1/2 ≤ E := by
  by_contra! fail
  obtain ⟨δ,h,k⟩ := exists_between (lt_min (by linarith : 0 < 1-2*E) zero_lt_one)
  obtain ⟨f,y,n⟩ := tents δ h (lt_min_iff.mp k).2
  rw [wrapped g meas norm haar,n] at y
  linarith [(lt_min_iff.mp k).1]

end ClockFlow.Latch
