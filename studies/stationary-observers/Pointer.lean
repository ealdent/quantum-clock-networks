import Std

/- Three physical fragments can agree on an algebra of readable records.
   x represents a vector or a matrix of supported columns. Distinct fragments'
   actions commute as operators. This is the algebraic part of pointer recovery.
   The last section handles flip testing in the trace of a stationary sector. -/
open Lean.Grind Std
namespace Pointer
variable {K : Type} [Ring K]
theorem commute_on_state {a b c d x : K}
    (copya : a*x = c*x) (copyb : b*x = d*x)
    (ad : a*d = d*a) (bc : b*c = c*b) (cd : c*d = d*c) :
    a*b*x = b*a*x := by
  calc
    a*b*x = a*(b*x) := by grind
    _ = a*(d*x) := by rw [copyb]
    _ = d*(a*x) := by rw [← Semiring.mul_assoc,ad,Semiring.mul_assoc]
    _ = d*(c*x) := by rw [copya]
    _ = c*(d*x) := by rw [← Semiring.mul_assoc,← cd,Semiring.mul_assoc]
    _ = c*(b*x) := by rw [copyb]
    _ = b*(c*x) := by rw [← Semiring.mul_assoc,← bc,Semiring.mul_assoc]
    _ = b*(a*x) := by rw [copya]
    _ = b*a*x := by grind

theorem product_copied {a b c d x : K}
    (ca : a*x = c*x) (cb : b*x = d*x)
    (ad : a*d = d*a) (cc : c*d*x=d*c*x) :
    a*b*x = c*d*x := by
  calc
    a*b*x = a*(d*x) := by rw [← cb]; grind
    _ = d*(a*x) := by rw [← Semiring.mul_assoc,ad,Semiring.mul_assoc]
    _ = d*(c*x) := by rw [ca]
    _ = c*d*x := by grind

theorem commute_on_generated {a b c d y x : K}
    (ca : a*x = c*x) (cb : b*x = d*x)
    (ad : a*d = d*a) (bc : b*c = c*b) (cd : c*d = d*c)
    (ay : a*y = y*a) (by' : b*y = y*b) :
    a*b*(y*x) = b*a*(y*x) := by
  have h := commute_on_state ca cb ad bc cd
  calc
    a*b*(y*x) = y*(a*b*x) := by rw [← Semiring.mul_assoc, Semiring.mul_assoc a b y, by', ← Semiring.mul_assoc a y b,ay]; grind
    _ = y*(b*a*x) := by rw [h]
    _ = b*a*(y*x) := by rw [← Semiring.mul_assoc (b*a) y x, Semiring.mul_assoc b a y,ay,← Semiring.mul_assoc b y a, by']; grind

theorem active_symmetry {x z f p : K} (fx : f*x=x)
    (fz : f*z = -(z*f)) (fp : f*p=p*f) :
    f*((1+z)*p*x)=(1-z)*p*x := by
  calc
    f*((1+z)*p*x)=(f+f*z)*p*x := by grind
    _ = (f-z*f)*p*x := by rw [fz]; grind
    _ = (1-z)*p*(f*x) := by rw [Semiring.mul_assoc (f-z*f) p x, Semiring.mul_assoc (1-z) p (f*x), ← Semiring.mul_assoc p f x, ← fp]; grind
    _ = (1-z)*p*x := by rw [fx]

theorem controlled_swap {p f z : K}
    (pp : p*p=p) (ff : f*f=1)
    (pf : p*f=f*p) (pz : p*z=z*p) (fz : f*z=-(z*f)) :
    let u := (1-p)+p*f
    u*u=1 ∧ u*z*u = (1-p-p)*z := by
  have t : p*f*p*f=p := by
    calc
      p*f*p*f = p*p*(f*f) := by rw [Semiring.mul_assoc p f p,← pf]; grind
      _ = p := by rw [pp,ff,Semiring.mul_one]
  have r : p*f*z*p*f = -(p*z) := by
    calc
      p*f*z*p*f = p*(f*z)*p*f := by grind
      _ = p*(-(z*f))*p*f := by rw [fz]
      _ = -(z*(p*f*p*f)) := by
        calc
          _ = -(p*z*f*p*f) := by grind
          _ = _ := by rw [pz]; grind
      _ = -(p*z) := by rw [t,pz]
  have h1 : p*f*p=p*f := by
    calc
      p*f*p = p*p*f := by rw [Semiring.mul_assoc,← pf,← Semiring.mul_assoc]
      _ = _ := by rw [pp]
  have h2 : p*z*p=p*z := by
    calc
      p*z*p = p*p*z := by rw [Semiring.mul_assoc,← pz,← Semiring.mul_assoc]
      _ = _ := by rw [pp]
  have h3 : p*f*z*p=p*f*z := by
    calc
      p*f*z*p = p*f*p*z := by rw [Semiring.mul_assoc (p*f) z p,← pz,← Semiring.mul_assoc (p*f) p z]
      _ = _ := by rw [h1]
  dsimp
  constructor
  · calc
      _ = 1 - p - p + p*f + p*f + p*p - p*p*f - p*f*p + p*f*p*f := by grind
      _ = 1 := by rw [t,h1,pp]; grind
  · calc
      _ = z - p*z - z*p + p*f*z + z*p*f + p*z*p - p*z*p*f - p*f*z*p + p*f*z*p*f := by grind
      _ = _ := by rw [r,h2,h3,← pz]; grind

theorem trace_bias {f z p : K} (tr : K → Rat)
    (cyc : ∀ a b, tr (a*b) = tr (b*a)) (neg : ∀ a, tr (-a) = -tr a)
    (ff : f*f=1) (fz : f*z = -(z*f)) (fp : f*p=p*f) :
    tr (z*p) = 0 := by
  have e : tr (z*p) = -tr (z*p) := by
    calc
      tr (z*p) = tr (f*(f*(z*p))) := by rw [← Semiring.mul_assoc,ff,Semiring.one_mul]
      _ = tr (f*(z*p)*f) := cyc _ _
      _ = tr (-(z*(f*p)*f)) := by rw [← Semiring.mul_assoc f z p,fz]; congr 1; grind
      _ = tr (-(z*p*(f*f))) := by rw [fp]; congr 1; grind
      _ = -tr (z*p) := by rw [ff,Semiring.mul_one,neg]
  grind

#print axioms commute_on_state
#print axioms product_copied
#print axioms commute_on_generated
#print axioms active_symmetry
#print axioms controlled_swap
#print axioms trace_bias
end Pointer
