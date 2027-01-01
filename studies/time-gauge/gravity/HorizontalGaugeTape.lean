import MovingGaugeDecode
import HorizontalGaugeMaterial

/-! # A two-pass reading from normalized differences alone

The first pass gives log F plus a smooth unknown term. Its own
differences then measure exactly that smooth term. This is a formula
on all data, with correctness asserted separately at typical inputs. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular
namespace Tail

abbrev Tape := ℕ → V → V → ℝ

def degree (r : ℕ) : ℝ := 2 * (r:ℝ) + 1
theorem degree_pos (r : ℕ) : 0 < degree r := by unfold degree; positivity

/-- Forward difference of order r+1 at step 2^(-n), divided by
the step to the power r+1/2. -/
def tape (r : ℕ) (F : V → ℝ) : Tape :=
  fun n x u => Real.sqrt ((2:ℝ)^n)^(2*r+1) *
    ∑ i ∈ Finset.range (r+2), (-1:ℝ)^(r+1-i) * ((r+1).choose i : ℝ) *
      F (x + ((i:ℝ)/(2:ℝ)^n) • u)

theorem tape_add (r : ℕ) (F G : V → ℝ) (n : ℕ) (x u : V) :
    tape r (F+G) n x u = tape r F n x u + tape r G n x u := by
  simp only [tape,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem tape_sub (r : ℕ) (F G : V → ℝ) (n : ℕ) (x u : V) :
    tape r (F-G) n x u = tape r F n x u - tape r G n x u := by
  simp only [tape,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem tape_mul (r : ℕ) (F : V → ℝ) (a : ℝ) (n : ℕ) (x u : V) :
    tape r (a • F) n x u = a * tape r F n x u := by
  simp only [tape,Pi.smul_apply,smul_eq_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure V} {c : ℝ} {r : ℕ}

theorem tape_measurable {F : Ω → V → ℝ} (hm : Measurable (Function.uncurry F))
    (r n : ℕ) :
    Measurable (fun z : (Ω × V) × V => tape r (F z.1.1) n z.1.2 z.2) := by
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_)
  exact hm.comp (show Measurable (fun z : (Ω × V) × V =>
    (z.1.1,z.1.2 + ((i:ℝ)/(2:ℝ)^n) • z.2)) by fun_prop)

def score (ρ : Measure V) (c : ℝ) (r : ℕ) (A : Tape) (x : V) : ℝ :=
  let y := decode volume ρ c (fun n z v => A n (x+z) v)
  degree r / 6 * Real.log (y / (1-y))

def read (ρ : Measure V) (c : ℝ) (r : ℕ) (A : Tape) (x : V) : ℝ :=
  Real.exp (score ρ c r A x - score ρ c r (tape r (score ρ c r A)) x)

def Joint (A : Ω → Tape) : Prop :=
  ∀ n, Measurable (fun z : (Ω × V) × V => A z.1.1 n z.1.2 z.2)

theorem continuous_joint {F : V → ℝ} (hf : Continuous F) (r n : ℕ) :
    Measurable (Function.uncurry (tape r F n)) := by
  unfold Function.uncurry tape
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_)
  exact hf.measurable.comp (show Measurable (fun z : V × V =>
    z.1 + ((i:ℝ)/(2:ℝ)^n) • z.2) by fun_prop)

variable [IsProbabilityMeasure ρ] {A : Ω → Tape}

theorem score_measurable (ha : Joint A) :
    Measurable (fun z : Ω × V => score ρ c r (A z.1) z.2) := by
  let D (n : ℕ) (p : Ω × V) (y u : V) := A p.1 n (p.2+y) u
  have he (n : ℕ) : Measurable (fun p : ((Ω × V) × V) × V => D n p.1.1 p.1.2 p.2) :=
    (ha n).comp (show Measurable (fun p : ((Ω × V) × V) × V =>
      ((p.1.1.1,p.1.1.2+p.1.2),p.2)) by fun_prop)
  have hd := decode_measurable (ν:=volume) (ρ:=ρ) (c:=c) (Y:=D) he
  exact measurable_const.mul (Real.measurable_log.comp
    (hd.div (measurable_const.sub hd)))

theorem read_measurable (ha : Joint A) :
    Measurable (fun z : Ω × V => read ρ c r (A z.1) z.2) := by
  have h1 := score_measurable (ρ:=ρ) (c:=c) (r:=r) ha
  let F : Ω → V → ℝ := fun z => score ρ c r (A z)
  have hf : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F
    exact h1
  let Y : Ω → Tape := fun z => tape r (F z)
  have h2 : Joint Y := by
    intro n
    unfold Y
    exact tape_measurable (F:=F) hf r n
  have h3 := score_measurable (ρ:=ρ) (c:=c) (r:=r) (A:=Y) h2
  unfold read
  unfold Y F at h3
  simpa only [Function.comp_def] using Real.measurable_exp.comp (h1.sub h3)

#print axioms tape_measurable
#print axioms score_measurable
#print axioms read_measurable
end Tail
end ADM.MovingGauge.Horizontal
