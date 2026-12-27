import Formal.ClockBandMaximumSixteen

/-!
On the quadratic ladder, one common unknown time over a full period imposes the circle bound even with randomized waits, delays and unrestricted readouts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}
open QuadraticLadder (Freq)
variable {D : ℕ}


def guarantee (d r D : ℕ) (s : ℝ) :=
  (1+contrast (Freq d D) (band d r) s)/2

theorem comparison (p : 0 < r) (q : 0 < m) (h : d = r*m) (D : ℕ) (s : ℝ) :
    guarantee d r D s ≤ rate r m ∧
    (guarantee d r D s = rate r m ↔ Cross m (Freq d D) s) := by
  obtain ⟨a,b⟩ := optimum p q h (Freq d D) s
  unfold guarantee rate
  rw [← b]
  exact ⟨by linarith only [a],by constructor <;> intro w <;> linarith only [w]⟩

theorem period (p : 0 < r) (q : 0 < m) (h : d = r*m) (u : 2*QuadraticLadder.radius d < D)
    {w : I → ℝ} (e : ∀ i, 0 ≤ w i) (k : ∑ i, w i = 1) (v s : I → ℝ) (c : ℝ)
    {T : I → Operator (Site d × Site d)} (g : ∀ i, Effect (T i)) :
    let F := Freq d D
    ∃ t ∈ Set.Ico c (c+EpochPeriod.length D),
      EpochPeriod.both w T F (band d r) v s t ≤ rate r m ∧
      ∃ f, ExchangeRead.chance w T F (band d r) (fun j => t+v j) s f ≤ rate r m := by
  have a := (threshold p q h).1
  have y := BandClock.source p a
  obtain ⟨l,b,_⟩ := QuadraticLadder.package (p.trans_le a) u (lt_add_one _)
  have x : EpochPeriod.trade y (Freq d D) w s ≤ rate r m := by
    calc
      _ ≤ ∑ i, w i * rate r m := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (e i)
        rw [QuadraticLadder.value u p a]
        exact (comparison p q h D (s i)).1
      _ = _ := by rw [← sum_mul,k,one_mul]
  obtain ⟨t,z,r₀,f,r₁⟩ := EpochPeriod.lottery (EpochPeriod.menu l b)
    (by omega) (Nat.succ_pos _) y g e v s c
  exact ⟨t,z,r₀.trans x,f,r₁.trans x⟩

theorem example48 {w : I → ℝ} (e : ∀ i, 0 ≤ w i) (k : ∑ i, w i = 1) (v s : I → ℝ)
    (c : ℝ) {T : I → Operator (Site 48 × Site 48)} (g : ∀ i, Effect (T i)) :
    let F := Freq 48 552000
    let z := (605762191539/10^12:ℝ)
    ∃ t ∈ Set.Ico c (c+1104000*π),
      EpochPeriod.both w T F (band 48 3) v s t ≤ z ∧
      ∃ f, ExchangeRead.chance w T F (band 48 3) (fun j => t+v j) s f ≤ z := by
  have u : 2*QuadraticLadder.radius 48 < 552000 := by norm_num [QuadraticLadder.radius]
  obtain ⟨t,a,b,f,l⟩ := period (by decide : 0 < 3) (by decide : 0 < 16)
    (by decide) u e k v s c g
  rw [show EpochPeriod.length 552000 = 1104000*π by
    rw [EpochPeriod.length];push_cast;ring] at a
  exact ⟨t,a,b.trans interval.2,f,l.trans interval.2⟩

end ClockNetwork.BandMaximum
