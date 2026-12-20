import Formal.ClockAlternatingSumUnique

/-!
Back on the Fourier ladder, distinct r-element subsets with the same baseline sum need distinct offset totals. Any subfamily gives a certificate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.AlternatingSum
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open SumCapacity (Can Alphabet word)
open GridRadius (Hidden Feasible Best Fits)
attribute [-instance] Fintype.decidablePiFintype
variable {v : Fin d → ℤ} {R D : ℕ} {u : Fin d → Z}
variable {S : Finset (I → Z)} {X Y : I → Z}
variable {P Q : Finset (Fin d)} {U : Matrix Z I ℂ} {V : Matrix I Z ℂ}

variable {A₀ A₁ : I → Fin d}


def Unique (v : Fin d → ℤ) (r : ℕ) :=
  ∀ P Q : Finset (Fin d), P.card = r → Q.card = r →
    (∑ i ∈ P, i.val) = ∑ i ∈ Q, i.val →
      (∑ i ∈ P, v i) = ∑ i ∈ Q, v i → P = Q

theorem offset_unique (p : 0 < r) (h : r < d)
    (e : GridRadius.Ends v) (b : Fits v R) (u : Hidden v r) : Unique v r := by
  let D := 2*r*R+1
  have y : 0 < D := Nat.succ_pos _
  have m : 2*r*R < D := Nat.lt_succ_self _
  have k : 2*R < D := lt_of_le_of_lt (Nat.mul_le_mul_right R (by omega)) m
  have a := GridRadius.ladder (by omega : 0 < d) e b k
    (η:=(R:ℝ)+1) (by
      have s : (1:ℝ) ≤ D := by exact_mod_cast y
      nlinarith)
  have z := GridRadius.works p h a b m u
  have g := (GridRadius.threshold p h a).mp z
  intro P Q f t w j
  refine subsets (BandClock.source p h.le) (SumCapacity.band_letters p a.first.injective)
    (BandClock.rank p h) g f t ?_
  simp only [ExchangeRead.localFreq,GridRadius.code,sum_add_distrib,← sum_div,← Nat.cast_sum,
    ← Int.cast_sum,w,j]

theorem limit (b : Fits v R) (w : P.card = r) :
    ∑ i ∈ P, v i ∈ Icc (-(r:ℤ)*R) ((r:ℤ)*R) := by
  have m : |∑ i ∈ P, v i| ≤ (r:ℤ)*R := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa [w] using sum_le_sum (s:=P) (fun i _ => b i)
  rw [mem_Icc,neg_mul]
  exact abs_le.mp m

theorem count (p : 0 < r) (h : r < d) (g : Feasible d r R)
    (T : Finset (Finset (Fin d))) (c : ℕ)
    (f : ∀ P ∈ T, P.card = r ∧ (∑ i ∈ P, i.val) = c) :
    T.card ≤ 2*r*R+1 := by
  obtain ⟨v,e,b,u⟩ := g
  have a : T.card ≤ (Icc (-(r:ℤ)*R) ((r:ℤ)*R)).card :=
    card_le_card_of_injOn (fun P => ∑ i ∈ P, v i)
      (fun _ l => limit b (f _ l).1)
      (fun P j Q k => offset_unique p h e b u P Q (f _ j).1 (f _ k).1
        ((f _ j).2.trans (f _ k).2.symm))
  rw [Int.card_Icc,neg_mul] at a
  rw [mul_assoc]
  omega

end ClockNetwork.AlternatingSum
