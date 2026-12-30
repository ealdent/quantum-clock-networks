import ModularTime.ChainPrefix
import ModularTime.ChainResolve

noncomputable section
namespace ModularTime.Harmonics
open Real Set Filter Topology
open Finset
open scoped ComplexConjugate

variable {p n d : ℕ} {a b e t B : ℝ} {u v : ℂ} {x y : ℕ → ℝ}
  {M N f g : Seq}

/-- A first-return series at the currently examined layer. Only its
constant term and the real part of its next term are used. -/
structure Reading (n : ℕ) (e a : ℝ) (x : ℕ → ℝ) (t : ℝ) (f : Seq) : Prop where
  real : (f 0).re=C n t
  imag : (f 0).im= -e*a*S n t
  next : (f 1).re= -(S n t)^2*series x t

theorem Reading.bond {V : Type*} [AddCommGroup V] [Module ℂ V] {s : Site V}
    {r l w : ℂ} (h : Bond s r l w) (c : r.re=C n t) (q : r.im= -e*a*S n t)
    (m : l*w=((-(1-a^2)*(S n t)^2:ℝ):ℂ))
    (d : (1-a^2)*(h.tail.first 0).re=series x t) : Reading n e a x t s.first := by
  refine ⟨by rw [h.first,c],by rw [h.first,q],?_⟩
  rw [show (1:ℕ)=0+1 by rfl,h.first_later,m,h.mid_returns.first,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,← d]
  ring

theorem Reading.final {V : Type*} [AddCommGroup V] [Module ℂ V] {s : Site V}
    {r : ℂ} (h : s.A s.e=r • s.e) (c : r.re=C n t) (q : r.im= -e*a*S n t) :
    Reading n e a (fun _ => 0) t s.first := by
  obtain ⟨i,j⟩ := terminal h
  refine ⟨by rw [i,c],by rw [i,q],?_⟩
  simp [j,series]

def phase (n : ℕ) (e : ℝ) (u v : ℂ) (t : ℝ) :=
  -e*(u.im/2+v.im*C n t)

/-- The previously hidden phase enters the next *real* moment. -/
theorem compare (pr : Prefix d M N f g (B:ℂ) u v)
    (s : e^2=1) (k : v.re=C p t) (r : Reading n e a x t f)
    (q : Reading n e b y t g) {F : ℝ → ℝ} (z : F t=phase n e u v t) :
    (M (d+1)).re - (N (d+1)).re =
    -B*S n t*(observed p n F a x t - observed p n F b y t) := by
  rw [← Complex.sub_re,pr.read]
  simp only [Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.ofReal_re,
    Complex.mul_im,Complex.add_im,Complex.sub_im,Complex.ofReal_im,
    k,r.real,r.imag,r.next,q.real,q.imag,q.next,observed,z,phase]
  rcases sq_eq_one_iff.mp s with h|h <;> rw [h] <;> ring

end ModularTime.Harmonics

