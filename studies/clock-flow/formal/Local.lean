import ClockFlow.Circle

/-! Introduce just one additional complex amplitude per gap of a path.
Only adjacent sites are coupled through these auxiliary amplitudes. -/
noncomputable section
namespace ClockFlow
variable {P E : Type*} [AddCommGroup E] [Module ℂ E]
  {c : ℂ} {d : P → ℂ} {X w : P → E} {i j : P} {l : List P} {s : E} {q : List E}

/-- The first hidden amplitude is q₁. s is the previous one (zero at the
end of the path). Each w is a prescribed on-site load. The second equation
is a hidden row. The last row sets the outside amplitude to zero. -/
def Bridge (c : ℂ) (d : P → ℂ) (X w : P → E) (i : P) :
    List P → E → List E → Prop
  | [], s, q => q = [] ∧ s + w i = 0
  | j :: t, s, q => ∃ a rest, q = a :: rest ∧ a = s + w i ∧
      X j - X i = (d i + c) • w i - (d j - c) • w j ∧
      Bridge c d X w j t a rest

theorem Bridge.length (e : Bridge c d X w i l s q) : q.length = l.length := by
  induction l generalizing i s q with
  | nil => rw [e.1]; rfl
  | cons j t ih =>
    obtain ⟨a,r,rfl,_,_,b⟩ := e
    exact congrArg Nat.succ (ih b)

theorem Bridge.unique (e : Bridge c d X w i l s q) {r : List E}
    (f : Bridge c d X w i l s r) : q = r := by
  induction l generalizing i s q r with
  | nil => exact e.1.trans f.1.symm
  | cons j t ih =>
    obtain ⟨a,u,rfl,rfl,_,b⟩ := e
    obtain ⟨a',v,rfl,rfl,_,b'⟩ := f
    rw [ih b b']

/-- The hidden row is tridiagonal in the hidden amplitudes.
The visible loads are their successive differences. -/
theorem hidden_row (a b s : E) :
    (d i+c) • (a-s) - (d j-c) • (b-a) =
    (d i+d j) • a - (d i+c) • s + (c-d j) • b := by module

theorem adjacent :
    X j - X i = (d i+c) • w i - (d j-c) • w j ↔
      X j + d j • w j - c • w j = X i + d i • w i + c • w i := by
  constructor
  · intro e
    rw [sub_eq_iff_eq_add.mp e]
    module
  · intro e
    calc
      X j - X i = (X j + d j • w j - c • w j) -
        (d j • w j - c • w j) - X i := by abel
      _ = _ := by rw [e]; module

theorem bridge_iff (hn : c ≠ 0) :
    (∃ q, Bridge c d X w i l s q) ↔
    Links c (fun k => X k + d k • w k) w (i :: l)
      (X i + d i • w i - c • w i) (X i + d i • w i - c • w i - (2*c) • s) := by
  induction l generalizing i s with
  | nil =>
    simp only [Bridge, exists_eq_left, Links, true_and]
    constructor
    · intro e
      rw [add_eq_zero_iff_eq_neg.mp e]
      module
    · intro e
      have f : (2*c) • (s + w i) = 0 := by
        calc
          _ = (X i + d i • w i + c • w i) -
            (X i + d i • w i - c • w i - (2*c) • s) := by module
          _ = 0 := by rw [e, sub_self]
      exact (smul_eq_zero.mp f).resolve_left (mul_ne_zero two_ne_zero hn)
  | cons j t ih =>
    have shift (h : X j + d j • w j - c • w j = X i + d i • w i + c • w i) :
        X j + d j • w j - c • w j - (2*c) • (s + w i) =
        X i + d i • w i - c • w i - (2*c) • s := by rw [h]; module
    constructor
    · rintro ⟨q,a,r,rfl,rfl,adj,b⟩
      have h := adjacent.mp adj
      have tail := (ih (i := j) (s := s + w i)).mp ⟨r,b⟩
      rw [shift h, h] at tail
      exact ⟨rfl,tail⟩
    · rintro ⟨_,h,b⟩
      have adj := adjacent.mpr h
      have tail : Links c (fun k => X k + d k • w k) w (j :: t)
          (X j + d j • w j - c • w j)
          (X j + d j • w j - c • w j - (2*c) • (s + w i)) := by
        rw [shift h]
        exact ⟨rfl,b⟩
      obtain ⟨r,k⟩ := ih.mpr tail
      exact ⟨_,_,r,rfl,rfl,adj,k⟩

/-- Exact attainment of the N-1 count for every vector payload. -/
theorem local_iff (hn : c ≠ 0) :
    Around c d X w (i :: l) ↔ ∃ q, Bridge c d X w i l 0 q := by
  rw [bridge_iff hn, smul_zero, sub_zero]
  constructor
  · rintro ⟨u,h⟩
    rw [h.1]
    exact h
  · exact fun h => ⟨_,h⟩

end ClockFlow
