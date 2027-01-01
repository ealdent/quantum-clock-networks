import GravInsertionClassification
import GravInsertionHermite

/-! # Weak limits of directional Hermite tests -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480
open HalfFock (d B)
open HalfFock.Variance (poly)
open HalfFock.Moments (probeAt poly_probe pairings pairings_ne)
open HalfFock.Insertion (jetRow jet_identity jet_zero)
open TorusSpace Weight

/-- Iterated variance difference, with one bounded nonzero weight at each step.
The weights ensure weak continuity without assuming convergence of unbounded
multiplication operators. -/
def masked : ℕ → (ℕ → Space) → ℕ → Space
  | 0, U, k => U k
  | n+1, U, k =>
      (suppress X).act (masked n U (k+1)) - (attenuate X).act (masked n U k)

theorem masked_ae (n : ℕ) (U : ℕ → Space) (k : ℕ) :
    ∀ᵐ t ∂μ, masked (n+1) U k t =
      weight X t • (masked n U (k+1) t - (t:ℂ) • masked n U k t) := by
  rw [masked]
  filter_upwards [Lp.coeFn_sub ((suppress X).act (masked n U (k+1)))
        ((attenuate X).act (masked n U k)),
      (suppress X).ae_act (masked n U (k+1)),(attenuate X).ae_act (masked n U k)]
    with t e a b
  rw [e,Pi.sub_apply,a,b,smul_sub,smul_smul]
  simp only [suppress,attenuate,reading,eval_X]

variable {ι : Type*} {l : Filter ι}

theorem masked_weak {U : ι → ℕ → Space} {V : ℕ → Space}
    (h : ∀ k, Weak l (fun i => U i k) (V k)) (n k : ℕ) :
    Weak l (fun i => masked n (U i) k) (masked n V k) := by
  induction n generalizing k with
  | zero => exact h k
  | succ n ih =>
    exact ((ih (k+1)).act (suppress X).act).sub ((ih k).act (attenuate X).act)

def responses (u : Interaction) (r : Critical u) (f : R) (b : Test u) (k : ℕ) :=
  packet u r (multiply u b (scalarSection u (probeAt f (X^k))))

def rows (V : Bivariate → Space) (k : ℕ) := V (C (X^k))

theorem response_ae (u : Interaction) (r : Critical u) (f : R) (b : Test u) (n k : ℕ) :
    ∀ᵐ t ∂μ, ∀ᵐ w ∂μ, masked n (responses u r f b) k t w =
      weight X t ^ n * (jetRow f n k (surface u r w b)).eval (t:ℂ) := by
  induction n generalizing k with
  | zero =>
    simp only [masked,responses,packet_apply,pow_zero,one_mul]
    filter_upwards [J_eval (universal u r (multiply u b (scalarSection u (probeAt f (X^k)))))]
      with t ht
    filter_upwards [ht] with w hw
    rw [hw,universal_eval,physical_at]
    change (poly (surface u r w (OrderTest.times b (scalarSection u (probeAt f (X^k)))))).eval
      (t:ℂ) = _
    rw [surface_mul,scalar_right,mul_comm,jetRow]
  | succ n ih =>
    let U := responses u r f b
    filter_upwards [masked_ae n U k,ih (k+1),ih k] with t h a c
    filter_upwards [a,c,Lp.coeFn_smul (weight X t)
        (masked n U (k+1) t - (t:ℂ) • masked n U k t),
        Lp.coeFn_sub (masked n U (k+1) t) ((t:ℂ) • masked n U k t),
        Lp.coeFn_smul (t:ℂ) (masked n U k t)] with w e g x y z
    rw [h,x,Pi.smul_apply,y,Pi.sub_apply,z,Pi.smul_apply,e,g,jetRow,eval_sub,
        eval_mul,eval_X,pow_succ,smul_eq_mul,smul_eq_mul]
    ring

variable {u : Interaction} {r : Critical u} {c : ι → Test u} {V : Bivariate → Space} {f : R}

theorem Incoming.jet (h : Incoming u r l c V) (hf : B f f = 1) (n k : ℕ) :
    Weak l (fun i => masked n (responses u r f (c i)) k) (masked n (rows V) k) := by
  refine masked_weak ?_ n k
  intro j
  have a := h (scalarSection u (probeAt f (X^j)))
  rw [universal_scalar,poly_probe hf] at a
  exact a

/-- Vanishing of the order n directional derivative in the scalar cylinder algebra,
for almost every gravitational parameter. -/
def Stops (u : Interaction) (r : Critical u) (f : R) (n : ℕ) (b : Test u) :=
  ∀ᵐ w ∂μ, (d f ^ n) (surface u r w b) = 0

/-- A frequently bounded directional degree imposes exact, finite relations on
every variance column of the limit, even for a weakly convergent net. -/
theorem Incoming.stopped (h : Incoming u r l c V) (hf : B f f = 1)
    {n : ℕ} (hc : ∃ᶠ i in l, Stops u r f n (c i)) (m k : ℕ) (hm : n ≤ 2*m) :
    masked m (rows V) k = 0 := by
  have hb : ‖masked m (rows V) k‖^2 ≤ 0 := by
    apply (h.jet hf m k).bound
    refine hc.mono fun i hi => ?_
    have e : masked m (responses u r f (c i)) k = 0 := by
      apply Lp.ext
      filter_upwards [response_ae u r f (c i) m k,Lp.coeFn_zero Weighted 2 μ]
        with t a b
      rw [b,Pi.zero_apply]
      apply Lp.ext
      filter_upwards [a,hi,Lp.coeFn_zero ℂ 2 μ] with w x y z
      rw [x,jet_zero hf y m k hm,eval_zero,mul_zero,z,Pi.zero_apply]
    simp [e]
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (masked m (rows V) k)])

#print axioms masked_weak
#print axioms response_ae
#print axioms Incoming.jet
#print axioms Incoming.stopped
end ADM.Quantum.GravJoint.Local
