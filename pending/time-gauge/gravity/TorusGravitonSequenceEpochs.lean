import TorusGravitonSequenceVotes

/-! # Two interrogation epochs on the same system, at arbitrary signed times -/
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


def burst (M : End) (n : ℕ) (t : ℝ) : Instrument (Word n) :=
  script n (fun _ => probe M (signal t))

/-- Physical update for n repetitions. It receives no time or target. -/
def update (M : End) (b : Word n) := (burst M n 0).op b

theorem burst_apply (M : End) (t : ℝ) (b : Word n) (x : Hilbert) :
    (burst M n t).op b x = update M b x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨j,b⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective b
    change (burst M (n+1) t).op (Fin.cons j b) x =
      (burst M (n+1) 0).op (Fin.cons j b) x
    rw [burst,burst,script_op,script_op]
    exact ih b (arm M j x)

theorem update_first (M : End) (j : Bool) (b : Word n) (x : Hilbert) :
    update M (Fin.cons j b) x = update M b (arm M j x) :=
  script_op (fun _ : Fin (n+1) => probe M (signal 0)) j b x

theorem burst_ideal (M : End) (t : ℝ) (b : Word n) :
    (burst M n t).ideal b = draw t b :=
  script_ideal (fun _ : Fin n => probe M (signal t)) b

theorem burst_close (hm : IsSelfAdjoint M) (n : ℕ)
    (hr : ‖M x - (signal t:ℂ) • x‖ ≤ a) :
    (burst M n t).Close x (n*a) :=
  script_close _ ((norm_nonneg _).trans hr) fun _ => probe_close hm _ _ hr

def pair (M : End) (V : ℝ → Motion) (n : ℕ) (s t : ℝ) : Instrument (Word n × Word n) :=
  ((burst M n s).pull (V s)).after ((burst M n t).pull (V t))

def advance (V : ℝ → Motion) (s t : ℝ) := (V s).symm.trans (V t)

/-- The actual outgoing state in the final frame. There is exactly one input,
one unknown intervening advance and the same instrument at both ends. -/
def outgoing (M : End) (V : ℝ → Motion) (s t : ℝ) (x : Hilbert)
    (b : Word n × Word n) :=
  update M b.2 (advance V s t (update M b.1 (V s x)))

theorem pair_apply (M : End) (V : ℝ → Motion) (s t : ℝ) (x : Hilbert)
    (b : Word n × Word n) : V t ((pair M V n s t).op b x) = outgoing M V s t x b := by
  change V t ((V t).symm ((burst M n t).op b.2
    (V t ((V s).symm ((burst M n s).op b.1 (V s x)))))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,burst_apply,burst_apply]
  rfl

theorem pair_prob (M : End) (V : ℝ → Motion) (s t : ℝ) (x : Hilbert)
    (b : Word n × Word n) :
    (pair M V n s t).prob x b = ‖outgoing M V s t x b‖^2 := by
  rw [← pair_apply,LinearIsometryEquiv.norm_map]
  rfl

theorem pair_ideal (M : End) (V : ℝ → Motion) (s t : ℝ) (b : Word n × Word n) :
    (pair M V n s t).ideal b = draw s b.1 * draw t b.2 := by
  change ‖(burst M n s).amp b.1 * (burst M n t).amp b.2‖^2 = _
  rw [norm_mul,mul_pow,← burst_ideal M s,← burst_ideal M t]
  rfl

theorem pair_close (hm : IsSelfAdjoint M) (V : ℝ → Motion) (n : ℕ)
    (hs : ‖M (V s x) - (signal s:ℂ) • V s x‖ ≤ a)
    (ht : ‖M (V t x) - (signal t:ℂ) • V t x‖ ≤ a) :
    (pair M V n s t).Close x (2*n*a) := by
  have ha := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ((norm_nonneg _).trans hs)
  rw [show 2 * (n:ℝ) * a = n*a+n*a by ring]
  exact Instrument.after_close _ _ ha ha
    (Instrument.close_pull _ _ (burst_close hm n hs))
    (Instrument.close_pull _ _ (burst_close hm n ht))

theorem Tracks.pair_close (p : Tracks T K U) (hx : ‖x‖ = 1) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n : ℕ, ∀ s t : ℝ, |s| ≤ T → |t| ≤ T →
      (pair (K h) (U h) n s t).Close x (2*n*ε) := by
  filter_upwards [self_mem_nhdsWithin,p.accurate x hx ε he] with h hh hr n s t hs ht
  exact Sequence.pair_close (p.selfadjoint h hh) _ n (hr _ hs).le (hr _ ht).le

#print axioms update_first
#print axioms pair_prob
#print axioms pair_ideal
#print axioms Tracks.pair_close

end ADM.Quantum.Osgood.Pair.Sequence
