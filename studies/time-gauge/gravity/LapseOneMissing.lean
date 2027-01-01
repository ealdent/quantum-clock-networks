import LapseOneMetric

/-! # Failure of the actual ADM symbol on a countable family of local readings -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory Torus TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3600
open Cap (Density smear cap charge sample ν Cell)
open LocalHessian (Lattice)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {d : Density Ω} {l p e : R} {κ r : ℝ} {k : Lattice}
open Wheeler
variable {u : Cap.Ensemble Ω} {x : Point}
def evalCap (u : Cap.Ensemble Ω) (p : R) (z : Ω) :=
  region.calculus.value (u.metricAt z) (Cap.insertion p)

/-- The double commutator density computed from the quadratic ADM
symbol and the actual Euler covector of the bounded reading. -/
def symbol (u : Cap.Ensemble Ω) (l p : R) (z : Ω) :=
  -2 * avg (Symbol.contract (Cap.covector (u.metricAt z) p)
    (Symbol.A (g (u.metricAt z)) l (Cap.covector (u.metricAt z) p)))

def source (u : Cap.Ensemble Ω) (x : Torus.State μ F) (l p : R) (κ : ℝ) (z : Ω) :=
  κ * symbol u l p z * ρ x z

theorem evaluation (u : Cap.Ensemble Ω) (p : R) :
    evalCap u p = fun z => field u.volume z p :=
  funext fun z => (u.value z p).symm

omit [InnerProductSpace ℂ F] in
theorem trace_factor (u : Cap.Ensemble Ω) (x : Torus.State μ F) (l p : R) (κ : ℝ) :
    source u x l p κ = contact u.volume x l κ p := by
  funext z
  rw [source,symbol,u.contact,contact]
  ring

def Acts (s : Study R (Torus.State μ F)) (u : Cap.Ensemble Ω) :=
  ∀ p x, ∀ᵐ z ∂μ, (s.F p x) z = (evalCap u p z : ℂ) • x z

def Law (s : Study R (Torus.State μ F)) (u : Cap.Ensemble Ω) (l : R) (κ : ℝ) (p : R) :=
  Nonempty (Form s l p (evalCap u p) (source u s.ψ.val l p κ))

theorem represented (h : Acts s u) (hs : Sym s l) : Normal s u.volume l := by
  refine ⟨fun p x => ?_,hs⟩
  simpa only [evaluation] using h p x

theorem tested {P : ℕ → R} (h : ∀ n, Law s u l κ (P n)) : Tests s u.volume l κ P := by
  intro n
  simpa only [Law,evaluation,trace_factor] using h n

/-- For each nonzero lapse choose one active window. Either quadrature
may fail the single-normal form test. -/
theorem missing [CompleteSpace F] (h : Acts s u) (hs : Sym s l) (hx : s.ψ.val ≠ 0)
    (hl : eval x l ≠ 0) (hκ : κ ≠ 0) (hk : k ≠ 0) :
    ∃ e r, Window l e r ∧ eval x e = 1 ∧
      ∃ n, ¬ Law s u l κ (C e k n) ∨ ¬ Law s u l κ (S e k n) := by
  obtain ⟨e,r,he,hx'⟩ := locate hl
  refine ⟨e,r,he,hx',?_⟩
  by_contra! hbad
  exact hx (metric_zero (represented h hs) he (hx'.trans_ne one_ne_zero) hk hκ
    ⟨tested (fun n => (hbad n).1),tested (fun n => (hbad n).2)⟩)
#print axioms evaluation
#print axioms trace_factor
#print axioms represented
#print axioms tested
#print axioms missing

end ADM.LapseShell.One
