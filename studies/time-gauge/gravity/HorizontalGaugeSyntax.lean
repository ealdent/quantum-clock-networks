import HorizontalGaugeCylinder

/-! # Polynomial tests in smeared scalar labels

The same expressions will be evaluated as endomorphisms of polynomial
waves and as real functions on a sample space. No regularity of that
sample space is used in the finite algebra. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic

abbrev Data := V → ℝ

inductive Formula where
  | number (c : ℝ)
  | delta (y : V)
  | base (y : V)
  | plus (p q : Formula)
  | times (p q : Formula)

namespace Formula

def eval (x : V) (U B : Data) : Formula → ℝ
 | number c => c
 | delta y => U y - U x
 | base y => B y
 | plus p q => eval x U B p + eval x U B q
 | times p q => eval x U B p * eval x U B q

def bound (K : ℝ) : Formula → ℝ
 | number c => |c|
 | delta _ => K + K
 | base _ => K
 | plus p q => bound K p + bound K q
 | times p q => bound K p * bound K q

theorem estimate (x : V) (p : Formula) {U B : Data} {K : ℝ}
    (hu : ∀ y, |U y| ≤ K) (hb : ∀ y, |B y| ≤ K) :
    |eval x U B p| ≤ bound K p := by
  induction p with
  | number _ => exact le_rfl
  | delta y => exact (abs_sub _ _).trans (add_le_add (hu y) (hu x))
  | base y => exact hb y
  | plus p q hp hq => exact (abs_add_le _ _).trans (add_le_add hp hq)
  | times p q hp hq =>
    rw [eval,bound,abs_mul]
    exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)

theorem limit (x : V) (p : Formula) {U B : Data} {A D : ℕ → Data}
    (hu : ∀ y, Tendsto (fun n => A n y) atTop (𝓝 (U y)))
    (hb : ∀ y, Tendsto (fun n => D n y) atTop (𝓝 (B y))) :
    Tendsto (fun n => eval x (A n) (D n) p) atTop (𝓝 (eval x U B p)) := by
  induction p with
  | number _ => exact tendsto_const_nhds
  | delta y => exact (hu y).sub (hu x)
  | base y => exact hb y
  | plus p q hp hq => exact hp.add hq
  | times p q hp hq => exact hp.mul hq

theorem measurable {Ω : Type} [MeasurableSpace Ω] (x : V) (p : Formula)
    {U B : Ω → Data} (hu : ∀ y, Measurable (fun z => U z y))
    (hb : ∀ y, Measurable (fun z => B z y)) :
    Measurable fun z => eval x (U z) (B z) p := by
  induction p with
  | number _ => exact measurable_const
  | delta y => exact (hu y).sub (hu x)
  | base y => exact hb y
  | plus p q hp hq => exact hp.add hq
  | times p q hp hq => exact hp.mul hq

end Formula

def Built (x : V) (f : Data → Data → ℝ) : Prop :=
  ∃ p : Formula, ∀ U B, p.eval x U B = f U B

namespace Built
variable {x : V} {f g : Data → Data → ℝ}

theorem number (c : ℝ) : Built x (fun _ _ => c) := ⟨.number c,fun _ _ => rfl⟩

theorem delta (y : V) : Built x (fun U _ => U y - U x) := ⟨.delta y,fun _ _ => rfl⟩

theorem base (y : V) : Built x (fun _ B => B y) := ⟨.base y,fun _ _ => rfl⟩

theorem add (hf : Built x f) (hg : Built x g) : Built x (fun U B => f U B + g U B) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨.plus p q,by intro U B; rw [Formula.eval,hp,hq]⟩

theorem mul (hf : Built x f) (hg : Built x g) : Built x (fun U B => f U B * g U B) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨.times p q,by intro U B; rw [Formula.eval,hp,hq]⟩

theorem sub (hf : Built x f) (hg : Built x g) : Built x (fun U B => f U B - g U B) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((number (-1)).mul hg)

theorem pow (hf : Built x f) (n : ℕ) : Built x (fun U B => f U B ^ n) := by
  induction n with
  | zero => simpa using number (x:=x) 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type} (s : Finset ι) (G : ι → Data → Data → ℝ)
    (hg : ∀ i, Built x (G i)) :
    Built x (fun U B => ∑ i ∈ s, G i U B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact number 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i).add ih

end Built
#print axioms Formula.estimate
#print axioms Formula.limit
#print axioms Formula.measurable
#print axioms Built.sum
end Kinetic
end ADM.MovingGauge.Horizontal
