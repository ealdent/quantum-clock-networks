import ClockFlow.PairControl

/-! Add a positive control without an unconditional operation. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Finset Cells Rungs
variable {n : ℕ}

def toggle : Qubit := Matrix.of fun a b => if (!a)=b then 1 else 0

theorem toggle_rev : Reversible toggle := by
  constructor <;> apply Matrix.ext <;> intro i j <;> cases i <;> cases j <;>
    simp [toggle,Matrix.mul_apply]

def change (i : Fin n) (f : Word n → Bool) (s : Word n) := set s i (s i ^^ f s)

theorem toggle_pull (i : Fin n) (f : Word n → Bool) : gate i f toggle = pull (change i f) := by
  apply operator_ext
  intro v s
  rw [gate_row,pull_row,change]
  cases f s <;> simp [toggle,ite_mul]
  cases s i <;> simp

theorem change_inv {i : Fin n} {f : Word n → Bool} (o : Omits i f) :
    Function.Involutive (change i f) := by
  intro s
  simp [change,o _ _]

theorem change_commute {i k : Fin n} {f : Word n → Bool} (d : i≠k) (o : Omits k f)
    (s : Word n) (b : Bool) : change i f (set s k b) = set (change i f s) k b := by
  unfold change
  rw [away s b d,o s b]
  funext j
  by_cases a : j=i
  · subst j; rw [see,away _ _ d,see]
  by_cases c : j=k
  · subst j; rw [away _ _ (Ne.symm d),see,see]
  rw [away _ _ a,away _ _ c,away _ _ c,away _ _ a]

theorem control_xor {i k : Fin n} {f : Word n → Bool} (d : i≠k)
    (oi : Omits i f) (ok : Omits k f) (U : Qubit) :
    gate i f toggle * gate k (readAt i) U * gate i f toggle =
    gate k (fun s => s i ^^ f s) U := by
  rw [toggle_pull,carry k _ U _ (change_inv oi) (fun s => away s _ (Ne.symm d))
    (change_commute d ok)]
  simp only [readAt,change,see]

theorem conjunction {i k : Fin n} {f : Word n → Bool} {U : Qubit} (r : Reversible U)
    (d : i≠k) (ok : Omits k f) :
    gate k f U * gate k (readAt i) U * gate k (fun s => s i ^^ f s) Uᴴ =
      gate k (fun s => s i && f s) (U*U) := by
  have h : Omits k (fun s => s i ^^ f s) := by
    intro s b; simp only [away s b d,ok s b]
  unfold gate
  rw [block_mul _ _ (qualified (read_away d) _),block_mul _ _ (qualified h _)]
  congr 1
  funext s
  unfold readAt
  dsimp only
  cases s i <;> cases f s <;> simp [r.2]

def AnyGate (E : Links n) (k : Fin n) (f : Word n → Bool) :=
  ∀ U, Reversible U → Joint E (gate k f U)

variable {E : Links n}

theorem add_control {i k : Fin n} {f : Word n → Bool} (c : Connected E) (d : i≠k)
    (oi : Omits i f) (ok : Omits k f)
    (a : AnyGate E i f) (b : AnyGate E k f) :
    AnyGate E k (fun s => s i && f s) := by
  intro V v
  obtain ⟨U,r,rfl⟩ := square_root v
  have m := a toggle toggle_rev
  have g := (m.mul (route_control d (c _ _) Uᴴ (rev_adjoint r))).mul m
  rw [control_xor d oi ok] at g
  rw [← conjunction r d ok]
  exact ((b _ r).mul (route_control d (c _ _) U r)).mul g

end ClockFlow.TwoSite
