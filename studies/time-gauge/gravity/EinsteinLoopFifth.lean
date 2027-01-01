import EinsteinLoopCoefficient

/-! # The odd-order mixed terms and the time commutator -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t c : ℝ} {u v w : ℝ → ℂ}

/-- Odd index `2j+1`. The sign includes all integrations by parts. -/
def oddPair (j : ℕ) (s t c : ℝ) (u v : ℝ → ℂ) : ℝ :=
  (-1:ℝ)^j * (-(contact s t c u (jet c v (j+j+1))).im)

theorem oddPair_two (s t c : ℝ) (u v : ℝ → ℂ) :
    oddPair 2 s t c u v = fifth s t c u v := by
  simp only [oddPair,show (-1:ℝ)^2=1 by norm_num,one_mul]
  rfl

theorem cost_odd (s t c : ℝ) (f : ℝ → ℂ) (g : Triad) (j : ℕ) :
    cost s t c f g (j+j+1) * (frequencies g).sum^(j+j+1+1) =
      density c g * oddPair j s t c (slow c f g) (slow c f g) := by
  have H := subtraction_incr s t c f g (j+j+1)
  have hi : Complex.I ^ (j+j+1+1) = (-1:ℂ)^j * -1 := by
    rw [show j+j+1+1=2*(j+1) by omega,pow_mul,Complex.I_sq,pow_succ]
  have hn : (-1:ℂ)^(j+j+1) = -1 := by rw [pow_succ,← two_mul,pow_mul]; simp
  rw [mul_pow,hi,hn,← Complex.ofReal_pow,
    show (-1:ℂ)^j = (↑((-1:ℝ)^j):ℂ) by push_cast; rfl] at H
  have B := congrArg Complex.im H
  simp only [mul_neg,neg_mul,one_mul,mul_one,Complex.neg_im,Complex.mul_im,Complex.mul_re,sub_zero,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,zero_mul,add_zero,zero_add] at B
  have hz : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by rw [← pow_add,← two_mul,pow_mul]; simp
  unfold cost oddPair
  linear_combination ((-1:ℝ)^j) * B +
    ((subtraction s t c f g (j+j+1+1)-subtraction s t c f g (j+j+1)).im *
     (frequencies g).sum^(j+j+1+1)) * hz

def mix (A B : ℝ) (u v : ℝ → ℂ) := fun r => (A:ℂ) * u r + (B:ℂ) * v r

theorem mix_bump (hu : Bump s t u) (hv : Bump s t v) (A B : ℝ) :
    Bump s t (mix A B u v) :=
  bump_add (bump_scale hu _) (bump_scale hv _)

theorem odd_mix_left (j : ℕ) (hu : Bump s t u) (hv : Bump s t v) (hw : Bump s t w) (c A B : ℝ) :
    oddPair j s t c (mix A B u v) w = A * oddPair j s t c u w + B * oddPair j s t c v w := by
  unfold oddPair mix
  rw [contact_add' (bump_scale hu _) (bump_scale hv _) (jet_bump hw c (j+j+1)),
    contact_scale',contact_scale',Complex.conj_ofReal,Complex.conj_ofReal]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re]; ring

theorem odd_mix_right (j : ℕ) (hu : Bump s t u) (hv : Bump s t v) (hw : Bump s t w) (c A B : ℝ) :
    oddPair j s t c w (mix A B u v) = A * oddPair j s t c w u + B * oddPair j s t c w v := by
  unfold oddPair mix
  rw [jet_add (bump_scale hu _) (bump_scale hv _),jet_scale hu,jet_scale hv,
    contact_add hw (bump_scale (jet_bump hu c (j+j+1)) _) (bump_scale (jet_bump hv c (j+j+1)) _),
    contact_scale,contact_scale]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re]; ring

def cross (j : ℕ) (s t c : ℝ) (u v : ℝ → ℂ) := oddPair j s t c u v + oddPair j s t c v u

theorem cross_mix (j : ℕ) (hu : Bump s t u) (hv : Bump s t v) (hw : Bump s t w) (c A B : ℝ) :
    cross j s t c (mix A B u v) w = A * cross j s t c u w + B * cross j s t c v w := by
  unfold cross
  rw [odd_mix_left j hu hv hw,odd_mix_right j hu hv hw]; ring

theorem cross_comm (j : ℕ) (s t c : ℝ) (u v : ℝ → ℂ) :
    cross j s t c u v = cross j s t c v u := add_comm _ _

theorem cross_path (j : ℕ) (hu : Bump s t u) (hc : c ≠ 0) :
    cross j s t c (fun r => path c r * u r) u =
      (↑(j+j+1:ℕ):ℝ) * mass s t c (jet c u j) := by
  have he := contact_even hu c 0 j
  rw [Nat.zero_add,show jet c u 0 = u from rfl] at he
  unfold cross oddPair
  rw [contact_path,jet_path hu hc,contact_add hu (path_mul (jet_bump hu c (j+j+1)) hc)
    (bump_scale (jet_bump hu c (j+j)) _),contact_scale,he,
    show (-1:ℂ)^j = (↑((-1:ℝ)^j):ℂ) by push_cast; rfl,
    show (↑(j+j+1:ℕ):ℂ) = (↑(↑(j+j+1:ℕ):ℝ):ℂ) by push_cast; rfl]
  simp only [Complex.add_im,Complex.neg_im,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  have hz : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by rw [← pow_add,← two_mul,pow_mul]; simp
  linear_combination ((↑(j+j+1:ℕ):ℝ) * mass s t c (jet c u j)) * hz

def Par (σ : ℂ) (u : ℝ → ℂ) : Prop := ∀ r, conj (u r) = σ * u r

theorem Par.mix {σ : ℂ} (hu : Par σ u) (hv : Par σ v) (A B : ℝ) :
    Par σ (Loop.mix A B u v) := by
  intro r
  simp only [Loop.mix,map_add,map_mul,Complex.conj_ofReal,hu r,hv r]; ring

theorem Par.mul_path {σ : ℂ} (hu : Par σ u) (c : ℝ) :
    Par (-σ) (fun r => path c r * u r) := by
  intro r
  rw [map_mul,path_star,hu r]; ring

theorem Par.step {σ : ℂ} (hp : Par σ u) (hu : Bump s t u) (c : ℝ) :
    Par σ (Loop.step c u) := by
  intro r
  have hh := ((contDiff_infty_iff_deriv.mp (hu.raise c).regular).1 r).hasDerivAt
  have H : HasDerivAt (fun x => conj (raise c u x)) (conj (Loop.step c u r)) r :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hh
  rw [show (fun x => conj (raise c u x)) = (fun x => σ * raise c u x) by
    funext x; rw [raise,map_mul,Complex.conj_ofReal,hp x,mul_assoc]] at H
  exact H.unique (hh.const_mul σ)

theorem Par.jet {σ : ℂ} (hp : Par σ u) (hu : Bump s t u) (c : ℝ) (n : ℕ) :
    Par σ (Loop.jet c u n) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact ih.step (jet_bump hu c n) c

theorem odd_zero (j : ℕ) (hu : Bump s t u) (c : ℝ) {σ : ℂ} (hp : Par σ u) :
    oddPair j s t c u u = 0 := by
  have hv := hp.jet hu c (j+j+1)
  have eq : contact s t c (jet c u (j+j+1)) u = contact s t c u (jet c u (j+j+1)) := by
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [raise,raise,hp r,hv r]; ring
  have G := congrArg Complex.im ((contact_star s t c u (jet c u (j+j+1))).trans eq)
  rw [Complex.conj_im] at G
  unfold oddPair
  rw [show -(contact s t c u (jet c u (j+j+1))).im = 0 by linarith,mul_zero]

#print axioms cost_odd
#print axioms odd_mix_left
#print axioms cross_path
#print axioms odd_zero
end ADM.Quantum.HJ.TensorCubic.Loop
