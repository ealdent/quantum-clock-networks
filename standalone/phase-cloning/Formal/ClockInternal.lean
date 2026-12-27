import Formal.ClockChoices

/-!
At fixed nonzero weight of both input values, the conditional response
inside one stationary state agrees with both pinned experiments. For
the equal superposition the event 'sender chose one and receiver reads
one' alone has unconditional probability at least 1/28.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Program

def localRead (h : Program.Field (ZMod n)) (i j : ZMod n) (b : Bool) : ℝ :=
  Program.prob (Program.forward (graph n) i) h (fun p a => p i = b ∧ outputs j a)

def prior (h : Program.Field (ZMod n)) (i : ZMod n) (b : Bool) : ℝ :=
  Program.prob (Program.forward (graph n) i) h (fun p _ => p i = b)

theorem read_law (h : Program.Field (ZMod n)) (i j : ZMod n) (b : Bool) :
    localRead h i j b = prior h i b * signal i j b := by
  unfold localRead prior
  rw [record h (track n),marginal _ h (track n)]; rfl

theorem conditional (h : Program.Field (ZMod n)) {i j : ZMod n} (e : i ≠ j)
    (u : prior h i true ≠ 0) (v : prior h i false ≠ 0) :
    localRead h i j true / prior h i true - localRead h i j false / prior h i false =
      fraction n (pos i j) := by
  rw [read_law,read_law,mul_div_cancel_left₀ _ u,mul_div_cancel_left₀ _ v,
    signal_formula e,dark_signal e,sub_zero]

omit [NeZero n] [Fact (2 < n)] in
section
def fair (V : Type) : Program.Field V where
  amp _ _ := (Real.sqrt 2 : ℂ)⁻¹
  unit _ := by
    simp [Complex.normSq_ofReal,← sq,Real.sq_sqrt]

theorem fair_half {V : Type} (i : V) (b : Bool) : Complex.normSq ((fair V).amp i b) = 1/2 := by
  simp [fair,Complex.normSq_ofReal,← sq,Real.sq_sqrt,one_div]

end

theorem internal {i j : ZMod n} (e : i ≠ j) :
    prior (fair _) i true = 1/2 ∧ prior (fair _) i false = 1/2 ∧
    localRead (fair _) i j false = 0 ∧
    localRead (fair _) i j true = fraction n (pos i j) / 2 ∧
    1/28 ≤ localRead (fair _) i j true := by
  have half (b : Bool) : prior (fair _) i b = 1/2 := by
    rw [prior,marginal _ _ (track n),fair_half]
  rw [read_law,read_law,half,half,signal_formula e,dark_signal e]
  have z := fraction_ge n _ Fact.out (pos_positive e) (pos_lt i j)
  refine ⟨rfl,rfl,mul_zero _,by ring,by linarith⟩

end ClockNetwork.Circle
