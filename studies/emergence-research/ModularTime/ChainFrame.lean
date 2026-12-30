import ModularTime.ChainDense

noncomputable section
namespace ModularTime.Harmonics
open Real Set Filter Topology
open Finset
open scoped ComplexConjugate

variable {m p n k : ℕ} {e a b : ℝ} {x y B : ℕ → ℝ} {u v r : ℝ → ℂ}
  {w : ℝ → ℝ} {M N f g : ℝ → Seq}

structure Frame (p n : ℕ) (e : ℝ) (w : ℝ → ℝ) (u v : ℝ → ℂ) : Prop where
  side : e^2=1
  prev : ∀ t, (v t).re=C p t
  dense : Dense {t | w t ≠ 0}
  signal : Signal p n (fun t => phase n e (u t) (v t) t)

def pass (m : ℕ) (a t : ℝ) := -(1-a^2)*(S m t)^2

theorem pass_ne (s : a^2<1) {t : ℝ} (b : S m t ≠ 0) : pass m a t ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt s))) (pow_ne_zero _ b)

theorem initial_frame (h : 0 < m) (l : m < n) (s : a^2 < 1) (nz : a ≠ 0)
    (re : ∀ t, (r t).re=C m t) (im : ∀ t, (r t).im= -a*S m t) :
    Frame m n (-1) (pass m a) (fun t => 2*r t) (fun t => conj (r t)) := by
  refine ⟨by norm_num,fun t => by simp [re],?_,?_⟩
  · exact (sine_dense h).mono fun _ b => pass_ne s b
  convert Signal.begin h l (neg_ne_zero.mpr nz) using 1
  funext t
  simp only [phase,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,
    Complex.conj_im,im,show C 0 t = 1 by simp [C]]
  ring

/-- One more known nonterminal layer transfers the reference through
the complex prefix and retains a dense set of usable lags. -/
theorem advance (q : Frame p n e w u v) (h : n < k) (s : a^2 < 1)
    (re : ∀ t, (r t).re=C n t) (im : ∀ t, (r t).im= -e*a*S n t) :
    Frame n k (-e) (fun t => w t*pass n a t)
      (fun t => u t+2*v t*r t) (fun t => conj (r t)) := by
  refine ⟨by rw [neg_sq,q.side],fun t => by simp [re],?_,?_⟩
  · obtain ⟨h1,h2,_⟩ := q.signal.properties
    apply (sine_inter q.dense (show 0 < n by omega)).mono
    exact fun _ b => mul_ne_zero b.2 (pass_ne s b.1)
  convert Signal.push q.signal.neg h (-a) using 1
  funext t
  simp only [phase,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.re_ofNat,
    Complex.im_ofNat,Complex.conj_im,q.prev,re,im]
  rcases sq_eq_one_iff.mp q.side with d|d <;> rw [d] <;> ring

end ModularTime.Harmonics

