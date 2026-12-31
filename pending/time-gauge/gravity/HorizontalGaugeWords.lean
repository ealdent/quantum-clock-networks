import HorizontalGaugeSingle

/-! # A countable choice of local scalar expressions and arbitrary centers

Only the centers actually appearing in the selected difference
sequences are needed. Each expression uses finitely many smears. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded


inductive Kind where
 | denom
 | numer
 | still
 | target (n : ℕ)

abbrev Slot := Kind × V
abbrev Values := Slot → ℝ

def input (U b Y : Data) : Values
 | (.denom,y) => clip (U y)
 | (.numer,y) => mark 1 (U y)
 | (.still,y) => b y
 | (.target n,y) => mark (decay n) (Y y)

def change (U Y a : Data) : Values
 | (.denom,y) => slope0 (U y) * clip (U y)
 | (.numer,y) => speed0 (U y)
 | (.still,_) => 0
 | (.target n,y) => speed (decay n) (Y y) (a y)

def cap : Kind → ℝ
 | .target n => 1+1/decay n
 | _ => 8

theorem caps {U b Y a : Data} (ha : ∀ y, 0 < a y ∧ a y ≤ 1)
    (hb : ∀ y, 0 < b y ∧ b y ≤ 1) (i : Slot) :
    |input U b Y i| ≤ cap i.1 ∧ |change U Y a i| ≤ cap i.1 := by
  rcases i with ⟨k,y⟩
  have h0 := clip_bound (U y)
  have h1 := mark_bound zero_lt_one (U y)
  have h2 := slope0_le (U y)
  norm_num at h1
  cases k with
  | denom =>
    simp only [input,change,cap,abs_mul,abs_of_pos h0.1]
    exact ⟨by linarith [h0.2],by nlinarith [h0.1,h0.2]⟩
  | numer =>
    simp only [input,change,cap,speed0]
    refine ⟨by linarith,(abs_add_le _ _).trans ?_⟩
    rw [abs_mul,abs_mul,abs_of_pos h0.1]
    norm_num
    linarith [h0.2,mul_le_mul h2 h1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)]
  | still =>
    simp only [input,change,cap,abs_zero,abs_of_pos (hb y).1]
    exact ⟨by linarith [(hb y).2],by norm_num⟩
  | target n =>
    exact ⟨mark_bound (decay_pos n) _,(speed_le (decay_pos n) (ha y)).trans
      (le_add_of_nonneg_right (by have := decay_pos n; positivity))⟩

inductive Expr where
 | number (c : ℝ)
 | slot (i : Slot)
 | plus (p q : Expr)
 | times (p q : Expr)

namespace Expr

def value (a : Values) : Expr → ℝ
 | .number c => c
 | .slot i => a i
 | .plus p q => value a p + value a q
 | .times p q => value a p * value a q

def rate (a b : Values) : Expr → ℝ
 | .number _ => 0
 | .slot i => b i
 | .plus p q => rate a b p + rate a b q
 | .times p q => rate a b p * value a q + value a p * rate a b q

def size : Expr → ℝ
 | .number c => |c|
 | .slot i => cap i.1
 | .plus p q => size p + size q
 | .times p q => size p*size q + size p*size q

theorem bound (P : Expr) {a b : Values}
    (hc : ∀ i, |a i| ≤ cap i.1 ∧ |b i| ≤ cap i.1) :
    |P.value a| ≤ P.size ∧ |P.rate a b| ≤ P.size := by
  induction P with
  | number c => exact ⟨le_rfl,by simp [rate,size]⟩
  | slot i => exact hc i
  | plus p q hp hq =>
    exact ⟨(abs_add_le _ _).trans (add_le_add hp.1 hq.1),
      (abs_add_le _ _).trans (add_le_add hp.2 hq.2)⟩
  | times p q hp hq =>
    have h1 := (abs_nonneg _).trans hp.1
    have h2 := (abs_nonneg _).trans hq.1
    have h3 := mul_nonneg h1 h2
    simp only [value,rate,size]
    constructor
    · rw [abs_mul]
      exact (mul_le_mul hp.1 hq.1 (abs_nonneg _) h1).trans (le_add_of_nonneg_right h3)
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hp.2 hq.1 (abs_nonneg _) h1)
        (mul_le_mul hp.1 hq.2 (abs_nonneg _) h1)

theorem limit (P : Expr) {a b : ℕ → Values} {f g : Values}
    (ha : ∀ i, Tendsto (fun k => a k i) atTop (𝓝 (f i)))
    (hb : ∀ i, Tendsto (fun k => b k i) atTop (𝓝 (g i))) :
    Tendsto (fun k => P.value (a k)) atTop (𝓝 (P.value f)) ∧
    Tendsto (fun k => P.rate (a k) (b k)) atTop (𝓝 (P.rate f g)) := by
  induction P with
  | number c => exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩
  | slot i => exact ⟨ha i,hb i⟩
  | plus p q hp hq => exact ⟨hp.1.add hq.1,hp.2.add hq.2⟩
  | times p q hp hq => exact ⟨hp.1.mul hq.1,(hp.2.mul hq.1).add (hp.1.mul hq.2)⟩

theorem meas {Ω : Type} [MeasurableSpace Ω] (P : Expr) {a b : Ω → Values}
    (ha : ∀ i, Measurable fun z => a z i) (hb : ∀ i, Measurable fun z => b z i) :
    Measurable (fun z => P.value (a z)) ∧ Measurable (fun z => P.rate (a z) (b z)) := by
  induction P with
  | number c => exact ⟨measurable_const,measurable_const⟩
  | slot i => exact ⟨ha i,hb i⟩
  | plus p q hp hq => exact ⟨hp.1.add hq.1,hp.2.add hq.2⟩
  | times p q hp hq => exact ⟨hp.1.mul hq.1,(hp.2.mul hq.1).add (hp.1.mul hq.2)⟩

end Expr
#print axioms caps
#print axioms Expr.bound
#print axioms Expr.limit
#print axioms Expr.meas
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
