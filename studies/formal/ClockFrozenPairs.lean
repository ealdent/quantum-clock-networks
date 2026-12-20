import Formal.ClockFrozenPopulation

/-!
Flag any energy sums for which every occupied pair
has two equal energies. Inside those sums the two signs
give the same state. Their total probability yields a
quantitative obstruction to perfect direction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Frozen
open Readout Resonance Register Offset Apparatus Grouped

open Epoch BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}
open scoped ComplexOrder
variable {T : Operator Z} {D : Z → Prop} {v : Mat (Z × Z)}

def Blind (F : Z → ℝ) (ρ : Mat Z) (P : ℝ → Prop) :=
  ∀ i j, 0 < pop ρ i → 0 < pop ρ j → P (F i + F j) → F i = F j

def burden (F : Z → ℝ) (ρ : Mat Z) (P : ℝ → Prop) :=
  ∑ x : Z × Z, if P (gather F x) then pop ρ x.1 * pop ρ x.2 else 0

variable {P : ℝ → Prop}

theorem blind (h : State ρ) (b : Blind F ρ P) (s : ℝ) :
    Agree (gather F) P (twins F ρ 0 s true) (twins F ρ 0 s false) := by
  intro x y p e
  rw [twins,twins,Matrix.kroneckerMap_apply,Matrix.kroneckerMap_apply,entry,entry,entry]
  by_cases u : ρ x.1 y.1 = 0
  · rw [u,mul_zero,zero_mul,zero_mul]
  by_cases v : ρ x.2 y.2 = 0
  · simp only [v,mul_zero]
  have r := occupied h u
  have w := occupied h v
  have a := b x.1 x.2 r.1 w.1 p
  have k := b y.1 y.2 r.2 w.2 (by change P (gather F y); rwa [← e])
  unfold gather at e
  have m : F x.2 = F y.2 := by linarith
  simp only [angle,m,sub_self,zero_mul]

theorem count (h : State ρ) (F : Z → ℝ) (s : ℝ) (P : ℝ → Prop) :
    mass (region (gather F) P) (twins F ρ 0 s true) = burden F ρ P := by
  rw [entries,burden]
  refine sum_congr rfl fun x _ => ?_
  change (if P (gather F x) then pop (twins F ρ 0 s true) x else 0) = _
  rw [twins_pop h]

theorem ceiling (h : State ρ) (a : ExchangeRead.Stationary H ρ)
    (b : Blind F ρ P) (s : ℝ) : result F h s ≤ 1 - burden F ρ P / 2 := by
  obtain ⟨e,_,_,r⟩ := legal h a F s
  have w := budget (prepared h F 0 s true) (prepared h F 0 s false) e
    (Epoch.stationary r) (blind h b s)
  rw [count h] at w
  have k := wins h F s 0 true
  have l := wins h F s 0 false
  simp only [win,Bool.false_eq_true,if_true,if_false] at k l
  linarith

end ClockNetwork.Frozen
