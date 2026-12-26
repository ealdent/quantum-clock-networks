import Formal.ClockUnitary
import Formal.ClockEnergyCount
import Formal.ClockMultiplicities

/-!
The minimum number of identical two-level rings needed on
one bank to resolve d fair labels perfectly. The lower bound
allows every pure initial superposition, arbitrary times and
an arbitrary decoding POVM on the entire bank.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) {m : ℕ}

def Supported (u : (Fin m → X) → ℂ) :=
  ∃ c : Bits m → ℂ, u = expand (basisBits P m).vec c

def enough (P : Pair G δ) (d : ℕ) [NeZero d] : Set ℕ := {m |
  ∃ (u : ℝ → (Fin m → X) → ℂ) (Q : Meter d (Fin m → X)) (τ : ZMod d → ℝ),
    Supported P (u 0) ∧ weight (u 0) = 1 ∧ Schrodinger (copies G (Fin m)) u ∧
    correct Q (fun t => u (τ t)) = 1}

theorem ring_bound (s : SymmetricOp G) (u : ℝ → (Fin m → X) → ℂ)
    (Q : Meter d (Fin m → X)) (τ : ZMod d → ℝ)
    (p : Supported P (u 0)) (a : weight (u 0) = 1) (k : Schrodinger (copies G (Fin m)) u) :
    correct Q (fun t => u (τ t)) ≤ ((m:ℝ)+1)/d := by
  obtain ⟨c,h⟩ := p
  have z : u = run (levelWave P c) (frequency m δ) (fun _ => 1) := by
    apply unique_run (copies_sym G s) k (solves _ _ _ _ (eigen_block P c))
    rw [at_zero,combine_blocks,h]
  rw [h] at a
  rw [z]
  have b := resolution Q (levelWave P c) (frequency m δ) ((block_mass P c).trans a) τ
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using b

theorem supported_tick : Supported P (waveB P d 0) := by
  let c (a : Bits (d-1)) := ∑ k : ZMod d, if initial k = a then amp d else 0
  refine ⟨c,?_⟩
  rw [waveB,pathAt,at_zero]
  funext x
  rw [expand,expand]
  simp only [c,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (initial i) (mem_univ _)]
  · rw [if_pos rfl]; rfl
  intro a _ p
  rw [if_neg (Ne.symm p),zero_mul]

theorem exact_guess (h : 0 < δ) :
    correct (readB P d).detector (fun t => waveB P d (tick δ t)) = 1 := by
  have eq (t : ZMod d) :
      (readB P d).detector.effect t (waveB P d (tick δ t)) (waveB P d (tick δ t)) = 1 := by
    have p := (synchronized P (d:=d) h).2.2.2.2.2.2.2 t t
    rwa [densityB,Meter.pure,if_pos rfl] at p
  rw [correct]
  simp only [eq,Complex.one_re,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  exact div_self (by exact_mod_cast NeZero.ne d)

theorem minimum (s : SymmetricOp G) (h : 0 < δ) :
    IsLeast (enough P d) (d-1) := by
  constructor
  · exact ⟨waveB P d,(readB P d).detector,tick δ,supported_tick P,path_unit ..,
      second_runs P,exact_guess P h⟩
  rintro j ⟨u,Q,τ,p,a,k,g⟩
  have b := ring_bound P s u Q τ p a k
  rw [g,one_le_div (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))] at b
  have e : d ≤ j+1 := by exact_mod_cast b
  omega

end ClockNetwork.Register
