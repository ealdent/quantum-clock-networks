import Formal.ClockAlternatingSumOffsets

/-!
A kernel-checkable count at length three. Take ordered triples i < j < k below 48 with i + j + k = 69. The possible second indices form an explicit interval for each first index.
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


abbrev Index := Σ _ : ℕ, ℕ

def choices : Finset Index :=
  (range 23).sigma fun i => Icc (max (i+1) (22-i)) ((68-i)/2)

theorem number : choices.card = 276 := by
  rw [choices,card_sigma]
  simp only [Nat.card_Icc]
  decide

def label (n : ℕ) : Fin 48 := ⟨min n 47,by omega⟩

def triple (a : Index) : Finset (Fin 48) :=
  {label a.1,label a.2,label (69-a.1-a.2)}

theorem sorted {a : Index} (b : a ∈ choices) :
    label a.1 < label a.2 ∧ label a.2 < label (69-a.1-a.2) ∧
    (label a.1).val = a.1 ∧ (label a.2).val = a.2 ∧ (label (69-a.1-a.2)).val = 69-a.1-a.2 ∧
    a.1+a.2 ≤ 69 := by
  obtain ⟨p,q⟩ := mem_sigma.mp b
  rw [mem_range] at p
  rw [mem_Icc] at q
  simp only [label,Fin.mk_lt_mk]
  omega

theorem size {a : Index} (b : a ∈ choices) :
    (triple a).card = 3 ∧ (∑ i ∈ triple a, i.val) = 69 := by
  obtain ⟨i,j,u,v,w,t⟩ := sorted b
  simp [triple,i.ne,(i.trans j).ne,j.ne,u,v,w]
  omega

theorem increasing {a b c x y z : Fin d} (i : a < b) (j : b < c) (p : x < y) (q : y < z)
    (e : ({a,b,c} : Finset (Fin d)) = {x,y,z}) : a = x ∧ b = y := by
  have g := congrArg (fun S : Finset (Fin d) => a ∈ S) e
  have h := congrArg (fun S : Finset (Fin d) => x ∈ S) e
  have s := congrArg (fun S : Finset (Fin d) => b ∈ S) e
  have t := congrArg (fun S : Finset (Fin d) => y ∈ S) e
  simp at g h s t
  omega

end ClockNetwork.AlternatingSum
