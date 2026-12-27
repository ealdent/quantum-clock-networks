import Formal.ClockDateTripleTest

/-!
Equal priors on the two named inputs. An energy-conserving sharp effect realizes the unrestricted Helstrom success probability, evaluated explicitly on the clock.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateTriple
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader (base Flat Legal)
open DateRisk (best)
open BandClock (band Site localClock)
variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}
open DateEdges (basis level scale swing small special input dates)
variable {i j k : Fin d} {o : Fin d}
variable {q a : ℝ}
variable {l m r : Fin (n+1)}

def score (T : Operator Z) (A B : Mat Z) := (probability T A+1-probability T B)/2

def Binary (H A B : Mat Z) (x : ℝ) :=
  (∃ T : Operator Z, Storage.Sharp T ∧ Commute H (mat T) ∧ score T A B = x) ∧
    ∀ T : Operator Z, Effect T → score T A B ≤ x

theorem gain (T : Operator Z) (A B : Mat Z) :
    score T A B = (1+probability T (A-B))/2 := by
  simp only [score,probability,mul_sub,Matrix.trace_sub,Complex.sub_re]
  ring

theorem binary (h : State A) (g : State B) (u : A*A = A) (v : B*B = B)
    (p : A*B*A = q • A) (r : B*A*B = q • B)
    (z : (A*B).trace.re = q) (e : q < 1) (t : Commute H A) (w : Commute H B) :
    Binary H A B ((1+Real.sqrt (1-q))/2) := by
  have s := Real.sq_sqrt (sub_nonneg.mpr e.le)
  obtain ⟨c,d⟩ := traces h g u v z s
  obtain ⟨b,k,f,y⟩ := criterion (h.positive.isHermitian.sub g.positive.isHermitian)
    (Real.sqrt_pos.mpr (sub_pos.mpr e)) (cubic u v p r s) c d
  refine ⟨⟨_,b,f _ (t.sub_right w),?_⟩,fun T a => ?_⟩
  · rw [gain,k]
  rw [gain]
  exact div_le_div_of_nonneg_right (add_le_add_left (y T a) 1) (by norm_num)

def success (n : ℕ) (x : ℝ) := (1 + Real.sqrt (1-(factor n x)^2))/2

theorem clock (p : 0 < n) (a : -1 ≤ x) (b : x < n) (e : l ≠ m) :
    Binary (Epoch.law (DateEdges.energy n)) (dates n x l) (dates n x m) (success n x) := by
  obtain ⟨h,t⟩ := DateEdges.inside p a b
  have k : (1:ℝ) ≤ n := by exact_mod_cast p
  have r : factor n x < 1 := (div_lt_one (by positivity)).mpr t
  have z : -1 < factor n x := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have w := (DateEdges.physical p a b).2.2
  refine binary (w l).1 (w m).1 (sharp p a b l) (sharp p a b m)
    (back p a b e) (back p a b e.symm) ?_ (by nlinarith)
    (Epoch.diagonal_law (w l).2.2) (Epoch.diagonal_law (w m).2.2)
  rw [pair p a b e,Complex.ofReal_re]

end ClockNetwork.DateTriple
