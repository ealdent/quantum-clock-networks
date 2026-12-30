import ModularTime.OrderedRecords
import ModularTime.PositiveFrequency

noncomputable section
namespace ModularTime.Words
variable {A : Type*} [Ring A] {S : Set A} {a b : A} {m n i j : ℕ}

variable {u : ℝ → A →+* A} {φ ψ : A →+ ℂ}

def residual (u : ℝ → A →+* A) (φ : A →+ ℂ) (x y : A) (t : ℝ) :=
  φ (u t x * y) - φ x * φ y

/-- Matrix coefficient version of the spectrum condition. With sign
convention u t x = exp(-itH) x exp(itH), subtracting the ground component
leaves a Fourier transform carried by strictly positive energies. -/
structure Vacuum (u : ℝ → A →+* A) (φ : A →+ ℂ) : Prop where
  stationary : ∀ x y t, φ (y * u t x) = φ (u (-t) y * x)
  spectrum : ∀ x y, High (residual u φ x y)

theorem Vacuum.high (p : Vacuum u φ) (q : Vacuum u ψ)
    (hx : φ a = ψ a) (hy : φ b = ψ b) :
    High (fun t => (φ-ψ) (u t a*b)) := by
  have h := (p.spectrum a b).sub (q.spectrum a b)
  simpa only [Pi.sub_def,residual,hx,hy,sub_sub_sub_cancel_right,
    AddMonoidHom.sub_apply] using h

def Vacuum.split (p : Vacuum u φ) (q : Vacuum u ψ)
    (z : ∀ a, u 0 a = a) (closed : ∀ t x, x ∈ S → u t x ∈ S) :
    Split S (φ-ψ) where
  shift := u
  letters := closed
  separate := by
    intro x y hx hy test
    rw [AddMonoidHom.sub_apply,sub_eq_zero] at hx hy
    have rev (t : ℝ) : (φ-ψ) (y * u t x) = (φ-ψ) (u (-t) y * x) := by
      simp only [AddMonoidHom.sub_apply,p.stationary x y,q.stationary x y]
    simp only [rev] at test
    have e := (p.high q hx hy).split (p.high q hy hx) test
    simpa only [z] using e

/-- Depth is preserved, without a gap, moment bound, dimension estimate
or a nonresonance assumption. Use the product algebra for two candidate
models. A letter is the pair of corresponding signed questions. -/
theorem tomography (p : Vacuum u φ) (q : Vacuum u ψ)
    (z : ∀ a, u 0 a = a) (closed : ∀ t x, x ∈ S → u t x ∈ S)
    (data : ∀ k ≤ n, ∀ x, Record S k x → φ x = ψ x)
    (e : m ≤ n) (h : Word S m a) : φ a = ψ a := by
  apply sub_eq_zero.mp
  apply ordered (p.split q z closed) _ h e
  intro k l x w
  rw [AddMonoidHom.sub_apply,data k l _ w,sub_self]
end ModularTime.Words
