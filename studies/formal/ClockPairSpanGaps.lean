import Formal.ClockPairGridOptimal

/-!
A repeated positive gap in a weak Sidon set must be formed by two intervals sharing an endpoint. Record the second occurrence by its center.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PairSpan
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

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

variable {P Q : Fin d × Fin d} {x₀ x₁ x₂ x₃ : Fin d}


def pairs (d : ℕ) := univ.filter fun p : Fin d × Fin d => p.1 < p.2

def Marked (A : Fin d → ℝ) (P : Fin d × Fin d) :=
  ∃ i < P.1, A i + A P.2 = A P.1 + A P.1

def gap (A : Fin d → ℝ) (P : Fin d × Fin d) := A P.2 - A P.1

theorem earlier (a : Weak A) (b : P ∈ pairs d) (c : Q ∈ pairs d)
    (l : P.1 < Q.1) (g : gap A P = gap A Q) : Marked A Q := by
  have e := (mem_filter.mp b).2
  have m := (mem_filter.mp c).2
  unfold gap at g
  have t : A P.1 + A Q.2 = A Q.1 + A P.2 := by linarith
  by_cases u : P.2 = Q.1
  · rw [u] at t
    exact ⟨P.1,l,t⟩
  have k := a _ _ _ _ (l.trans m).ne (Ne.symm u) t
  have r : P.1 ∈ ({Q.1,P.2} : Finset (Fin d)) := k ▸ mem_insert_self _ _
  simp [l.ne,e.ne] at r

theorem gaps (a : Weak A) (h : Function.Injective A) (b : P ∈ pairs d) (c : Q ∈ pairs d)
    (p : ¬Marked A P) (q : ¬Marked A Q) (g : gap A P = gap A Q) : P = Q := by
  rcases lt_trichotomy P.1 Q.1 with e|e|e
  · exact (q (earlier a b c e g)).elim
  · rw [gap,gap,e] at g
    exact Prod.ext e (h (sub_left_inj.mp g))
  exact (p (earlier a c b e g.symm)).elim

theorem centers (a : Weak A) (b : P ∈ pairs d) (c : Q ∈ pairs d)
    (p : Marked A P) (q : Marked A Q) (g : P.1 = Q.1) : P = Q := by
  obtain ⟨i,u,y⟩ := p
  obtain ⟨j,t,z⟩ := q
  rw [g] at y
  have l := u.trans (mem_filter.mp b).2
  have w := t.trans (mem_filter.mp c).2
  have e := PairGrid.first l w (a _ _ _ _ l.ne w.ne (y.trans z.symm))
  subst j
  have s := a _ _ _ _ l.ne w.ne (y.trans z.symm)
  have x : P.2 ∈ ({i,Q.2} : Finset (Fin d)) := s ▸ (by simp : P.2 ∈ ({i,P.2} : Finset _))
  exact Prod.ext g ((mem_insert.mp x).resolve_left l.ne' |> mem_singleton.mp)

end ClockNetwork.PairSpan
