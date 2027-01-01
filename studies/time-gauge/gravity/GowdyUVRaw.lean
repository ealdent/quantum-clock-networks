import GowdyUVBound

/-!
# Unscaled canonical variables at a fixed reference frequency ρk

Use the same complex coordinate q + i p/(ρk) at the two ends.
Taking ρ = 1 gives the unit reference convention. Taking ρ = s
selects the instantaneous oscillator at the initial time and keeps
that choice fixed during the evolution.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Real
set_option maxHeartbeats 920000

def physical (M : Step) (ρ k s t : ℝ) : Step :=
  ⟨(s*M.a + M.b/(2*k))/(√s*√t),
   ρ*M.b/(√s*√t),
   (s*t*M.c + (t*M.d-s*M.a)/(2*k) - M.b/(4*k^2))/(ρ*√s*√t),
   (t*M.d - M.b/(2*k))/(√s*√t)⟩

def raw (ρ k s t : ℝ) := physical (scaled k s t) ρ k s t

variable {ρ k s t : ℝ}

theorem physical_det (M : Step) (hρ : 0 < ρ) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    (physical M ρ k s t).det = M.det := by
  simp only [Step.det, physical]
  field_simp
  rw [Real.sq_sqrt ht.le, Real.sq_sqrt hs.le]
  ring

theorem raw_det (hρ : 0 < ρ) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    (raw ρ k s t).det = 1 :=
  (physical_det _ hρ hk hs ht).trans (scaled_det hk hs ht)

theorem raw_reverse (hρ : 0 < ρ) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    raw ρ k t s = (raw ρ k s t).adj := by
  rw [raw, scaled_reverse hk hs ht, raw]
  simp only [physical, Step.adj]
  congr 1 <;> field_simp <;> ring

/-- The inverse change of coordinates, evaluated on an arbitrary
solution and an arbitrary initial data vector. -/
theorem raw_action (hρ : 0 < ρ) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (f : Mode k) :
    f.q t = (raw ρ k s t).top (f.q s) (f.p s/(ρ*k)) ∧
    f.p t/(ρ*k) = (raw ρ k s t).bot (f.q s) (f.p s/(ρ*k)) := by
  obtain ⟨a,b⟩ := scaled_action hk hs ht f
  have q : f.q t = (scaled k s t).top (y f s) (v f s) / √t := by
    rw [← a, y]
    field_simp
  have r : f.p t/(ρ*k) = (√t * (scaled k s t).bot (y f s) (v f s) - f.q t/(2*k))/ρ := by
    rw [← b, v, momentum]
    field_simp
    ring
  rw [r,q]
  simp only [raw,physical,Step.top,Step.bot,y,v,momentum]
  constructor <;> field_simp <;> rw [Real.sq_sqrt hs.le]
  · ring
  · rw [Real.sq_sqrt ht.le]
    ring

theorem raw_identity (ρ : ℝ) (hk : 0 < k) (hs : 0 < s) :
    (raw ρ k s s).beta = 0 := by
  have m : scaled k s s = ⟨1,0,0,1⟩ := by
    rw [scaled, (launch_data hk hs 1 0).1, (launch_data hk hs 1 0).2,
      (launch_data hk hs 0 1).1, (launch_data hk hs 0 1).2]
  rw [raw,m]
  apply Complex.ext <;> simp [Step.beta,physical]

def realPart (M : Step) (k s t : ℝ) := s*M.a - t*M.d + M.b/k
def imaginaryPart (M : Step) (ρ k s t : ℝ) :=
  s*t/ρ*M.c + ρ*M.b + (t*M.d-s*M.a)/(2*k*ρ) - M.b/(4*k^2*ρ)

theorem raw_re (ρ : ℝ) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    (raw ρ k s t).beta.re = realPart (scaled k s t) k s t / (2*√s*√t) := by
  simp only [Step.beta, raw, physical, realPart]
  field_simp
  ring

theorem raw_im (hρ : 0 < ρ) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    (raw ρ k s t).beta.im = imaginaryPart (scaled k s t) ρ k s t / (2*√s*√t) := by
  simp only [Step.beta, raw, physical, imaginaryPart]
  field_simp
  ring

theorem raw_beta_sq (hρ : 0 < ρ) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    ‖(raw ρ k s t).beta‖ ^ 2 =
      (realPart (scaled k s t) k s t ^ 2 + imaginaryPart (scaled k s t) ρ k s t ^ 2) / (4*s*t) := by
  rw [Complex.sq_norm, Complex.normSq_apply, raw_re ρ hk hs ht, raw_im hρ hk hs ht]
  field_simp
  rw [Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]
  ring

#print axioms physical_det
#print axioms raw_det
#print axioms raw_reverse
#print axioms raw_action
#print axioms raw_identity
#print axioms raw_re
#print axioms raw_im
#print axioms raw_beta_sq

end ADM.Gowdy.UV
