import Formal.ClockGridRadiusPattern

/-!
Every feasible mesh supplies an integer displacement pattern. Its radius is strictly less than the tolerance measured in grid steps, even when larger shifts could merge neighboring sums.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridRadius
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

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}

variable {X Y : I → Fin d}

open CompactGrid (Supports Least)
open FiniteLadder (OnGrid)
open SumCapacity (Can)
variable {v : Fin d → ℤ} {R : ℕ}

variable {S : Finset (Fin r → Site d)}


def Feasible (d r R : ℕ) := ∃ v : Fin d → ℤ, Ends v ∧ Fits v R ∧ Hidden v r

theorem represent (p : 0 < D) (g : OnGrid A D) :
    ∃ v, A = code D v := by
  choose w h using g
  refine ⟨fun i => (w i:ℤ)-D*i.val,?_⟩
  funext i
  have u : (D:ℝ) ≠ 0 := by positivity
  rw [code]
  push_cast
  rw [← h]
  field_simp
  ring

theorem fixed (p : 0 < D) (a : Ladder (code D v) B η) : Ends v := by
  intro i b
  have e : code D v i = i.val := by
    rcases b with t|t
    · rw [a.bottom i t,t,Nat.cast_zero]
    have u : (i.val:ℝ)+1 = d := by exact_mod_cast t
    linarith only [a.top i t,a.paired i,u]
  rw [code,add_eq_left,div_eq_zero_iff] at e
  exact_mod_cast e.resolve_right (by positivity)

theorem size (p : 0 < D) (a : Ladder (code D v) B η) (i : Fin d) :
    |(v i:ℝ)| < (D:ℝ)*η := by
  have e := (a.near i).1
  rw [code,FlatClock.first,add_sub_cancel_left,abs_div,abs_of_pos (by positivity : (0:ℝ) < D),
    div_lt_iff₀ (by positivity),mul_comm η] at e
  exact e

theorem extract (p : 0 < r) (h : r < d) (g : Supports d r η D) :
    ∃ R, Feasible d r R ∧ (R:ℝ) < D*η := by
  obtain ⟨b,A,B,a,u,_,z⟩ := g
  obtain ⟨v,rfl⟩ := represent b u
  obtain ⟨i,_,m⟩ := exists_max_image univ (fun j => |v j|)
    ⟨⟨r,h⟩,mem_univ _⟩
  refine ⟨(v i).natAbs,⟨v,fixed b a,fun j => ?_,hide p h a z⟩,?_⟩
  · rw [Int.natCast_natAbs]
    exact m j (mem_univ _)
  rw [Int.cast_natAbs]
  exact_mod_cast size b a i

end ClockNetwork.GridRadius
