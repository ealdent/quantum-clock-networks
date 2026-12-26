import Formal.ClockProjected

/-!
The two branches of a local write. The occupied row fixes its own
choice and every spectator contributes the same amplitude before and
after the change. These identities hold for arbitrary surrounding rows.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {V : Type} {G : SimpleGraph V}

variable {x y : Word G Bool} {p r : V → Bool} {i j : V}

theorem local_coin (a : x i = y i) : coin x i = coin y i := by
  simp only [coin,bit,sent,heard,slot,a]

section
variable [DecidableEq V]

def table (p : V → Bool) := run (parity G) p

theorem recovered (m : Move (table (G:=G) p) i x y) : p i = coin y i := by
  rw [← m.2]
  simp only [coin,bit,heard,sent,slot,write_self]
  change _ = xor (xor (p i) (decide (∃ j, (listen x i).val j = some true)))
    (decide (∃ j, (listen x i).val j = some true))
  cases p i <;> cases decide (∃ j, (listen x i).val j = some true) <;> rfl

theorem move_iff (m : Move (table p) i x y) :
    Move (table r) i x y ↔ r i = coin y i := by
  refine ⟨recovered,fun a => ⟨m.1,?_⟩⟩
  have h : r i = p i := a.trans (recovered m).symm
  rw [← m.2,write,write,table,table,run,run,h]

theorem one_change (m : Move (table p) i x y) (k : Move (table r) j x y) :
    i = j := by
  by_contra n
  exact m.on ((k.elsewhere n).trans m.1.1)

theorem not_back (m : Move (table p) i x y) (k : Move (table r) j y x) :
    False := by
  by_cases a : i = j
  · subst j; exact k.on m.1.1
  exact m.on ((k.elsewhere a).symm.trans m.1.1)

variable [Fintype V] (h : Program.Field V)

theorem local_amp (m : Move (table p) i x y) :
    init (aux h x) p = init (aux h y) p * h.amp i (coin y i) := by
  have r (j) (a : j ≠ i) : (aux h x).amp j (p j) = (aux h y).amp j (p j) := by
    by_cases u : x j = none
    · simp [aux,m.elsewhere a,u]
    simp [aux,m.elsewhere a,local_coin (m.elsewhere a),u]
  have e : (∏ j ∈ univ.erase i, (aux h x).amp j (p j)) =
      ∏ j ∈ univ.erase i, (aux h y).amp j (p j) :=
    prod_congr rfl fun j b => r j (mem_erase.mp b).1
  rw [init,init,← prod_erase_mul univ _ (mem_univ i),e,
    ← prod_erase_mul univ (fun j => (aux h y).amp j (p j)) (mem_univ i)]
  have a : (aux h x).amp i (p i) = h.amp i (coin y i) := by
    simp only [aux,if_pos m.1.1,recovered m]
  have b : (aux h y).amp i (p i) = 1 := by
    simp only [aux,if_neg m.on,if_pos (recovered m)]
  rw [a,b,mul_one]

end

end ClockNetwork.Fresh
