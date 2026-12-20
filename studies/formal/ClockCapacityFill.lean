import Formal.ClockCapacityAmount

/-!
Every integer in the conditional interval occurs. Before the only
step of size two, the integer levels already cover at least two values
unless the quartic has no freedom at all.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Capacity
open Readout Resonance Register Offset Apparatus

open Compressed Grouped
theorem peel {c m t : ℕ} (e : m ≤ c+t) :
    ∃ u : Fin (t+1), ∃ v : ℕ, v ≤ c ∧ m = v+u.val := by
  simpa only [one_mul] using spend (show m ≤ c+1*t by omega) (by decide) (by omega)

theorem reverse {t : ℕ} (q : Fin (t+1)) : t-q.rev.val = q.val := by
  rw [Fin.val_rev]
  omega

theorem all_labels (n : ℕ) : Function.Surjective (record (n:=n)) := by
  rintro ⟨⟨g0,g1,g2,g3,g4,g5⟩,m⟩
  have p := slack g4 0
  have h := Nat.le_of_lt_succ m.isLt
  dsimp only [space] at h
  obtain ⟨j5,m5,h5,e5⟩ := peel h
  obtain ⟨j4,m4,h4,e4⟩ := spend h5 (by decide) (by omega)
  obtain ⟨j3,m3,h3,e3⟩ := peel h4
  obtain ⟨j2,m2,h2,e2⟩ := peel h3
  obtain ⟨j1,m1,h1,e1⟩ := peel h2
  obtain ⟨j0,m0,h0,e0⟩ := peel h1
  obtain ⟨a,b,c,d,e,q⟩ := base h0 (by omega)
  let x : Choice n := ⟨a,b,c,d,e,⟨g0,j0⟩,⟨g1,j1⟩,⟨g2,j2.rev⟩,⟨g3,j3⟩,⟨g4,j4⟩,⟨g5,j5⟩⟩
  refine ⟨x.array,x.recorded m rfl ?_⟩
  dsimp only [x,Choice.amount]
  rw [reverse,e5,e4,e3,e2,e1,e0,q]

end ClockNetwork.Capacity
