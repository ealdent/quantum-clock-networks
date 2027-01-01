import TorusGravitonSequenceProbe
import TorusGravitonSequenceDisturbance

/-! # Arbitrary finite sequences without re-preparation -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}

variable {K : ℝ → End} {U : ℝ → ℝ → Motion}


abbrev Word (n : ℕ) := Fin n → Bool

def nil : Instrument (Word 0) where
  op _ := 1
  amp _ := 1
  iso x y := by simp
  unit := by simp

/-- Earlier Kraus outcomes feed their unnormalized states to every later arm. -/
def script : (n : ℕ) → (Fin n → Instrument Bool) → Instrument (Word n)
  | 0, _ => nil
  | n+1, P => ((P 0).after (script n (fun i => P i.succ))).relabel
      (Fin.consEquiv (fun _ : Fin (n+1) => Bool))

theorem script_op (P : Fin (n+1) → Instrument Bool) (j : Bool) (b : Word n) (x : Hilbert) :
    (script (n+1) P).op (Fin.cons j b) x =
      (script n (fun i => P i.succ)).op b ((P 0).op j x) := by
  rw [script]
  change (((P 0).after _).op ((Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm
    ((Fin.consEquiv (fun _ : Fin (n+1) => Bool)) (j,b)))) x = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem script_amp (P : Fin n → Instrument Bool) (b : Word n) :
    (script n P).amp b = ∏ i, (P i).amp (b i) := by
  induction n with
  | zero => simp [script,nil]
  | succ n ih =>
    rw [script,Fin.prod_univ_succ]
    change (P 0).amp (b 0) * (script n _).amp (fun i => b i.succ) = _
    rw [ih]

theorem script_ideal (P : Fin n → Instrument Bool) (b : Word n) :
    (script n P).ideal b = ∏ i, (P i).ideal (b i) := by
  rw [Instrument.ideal,script_amp,norm_prod,← Finset.prod_pow]
  rfl

theorem script_close (P : Fin n → Instrument Bool) (ha : 0 ≤ a)
    (hp : ∀ i, (P i).Close x a) : (script n P).Close x (n*a) := by
  induction n with
  | zero => simp [script,nil,Instrument.Close]
  | succ n ih =>
    rw [script,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((n:ℝ)*a)]
    exact Instrument.relabel_close _ _ (Instrument.after_close _ _ ha
      (mul_nonneg (Nat.cast_nonneg _) ha) (hp 0) (ih _ fun i => hp i.succ))

/-- Each U h t takes the same launch data to the t slice. The convergence is
strong for every fixed input, uniformly over times in the window. -/
structure Tracks (T : ℝ) (K : ℝ → End) (U : ℝ → ℝ → Motion) : Prop where
  selfadjoint : ∀ h > 0, IsSelfAdjoint (K h)
  accurate : ∀ x : Hilbert, ‖x‖ = 1 → ∀ ε > 0,
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, |t| ≤ T →
      ‖K h (U h t x) - (signal t : ℂ) • U h t x‖ < ε

/-- Write the actual sequence in the common launch frame. -/
def run (M : End) (V : ℝ → Motion) (ts : Fin n → ℝ) : Instrument (Word n) :=
  script n fun i => (probe M (signal (ts i))).pull (V (ts i))

theorem run_first (M : End) (V : ℝ → Motion) (ts : Fin (n+1) → ℝ)
    (j : Bool) (b : Word n) (x : Hilbert) :
    (run M V ts).op (Fin.cons j b) x =
      (run M V (fun i => ts i.succ)).op b
        ((V (ts 0)).symm (arm M j (V (ts 0) x))) :=
  script_op (fun i => (probe M (signal (ts i))).pull (V (ts i))) j b x

theorem run_ideal (M : End) (V : ℝ → Motion) (ts : Fin n → ℝ) (b : Word n) :
    (run M V ts).ideal b = ∏ i, ‖character (signal (ts i)) (b i)‖^2 :=
  script_ideal (fun i => (probe M (signal (ts i))).pull (V (ts i))) b

/-- This bound uses only the residual on the *undisturbed* trajectory.
No post-measurement state is assumed to track the signal. -/
theorem run_close (V : ℝ → Motion) (ts : Fin n → ℝ) (hm : IsSelfAdjoint M)
    (ha : 0 ≤ a) (hr : ∀ i, ‖M (V (ts i) x) - (signal (ts i) : ℂ) • V (ts i) x‖ ≤ a) :
    (run M V ts).Close x (n*a) :=
  script_close _ ha fun i => Instrument.close_pull _ _ (probe_close hm _ _ (hr i))

theorem Tracks.run_close (p : Tracks T K U) (hx : ‖x‖ = 1) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n : ℕ, ∀ ts : Fin n → ℝ, (∀ i, |ts i| ≤ T) →
      (run (K h) (U h) ts).Close x (n*ε) := by
  filter_upwards [self_mem_nhdsWithin,p.accurate x hx ε he] with h hh hr n ts ht
  exact Sequence.run_close _ _ (p.selfadjoint h hh) he.le fun i => (hr _ (ht i)).le

#print axioms script_op
#print axioms run_ideal
#print axioms run_close
#print axioms Tracks.run_close

end ADM.Quantum.Osgood.Pair.Sequence
