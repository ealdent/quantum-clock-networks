import ClockFlow.Edit

/-! Consequence for an orthogonal program register, with the rest of
the history unmodified. Minimize over all solutions of the new law. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset Edit
variable {P V G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {U W : P → G ≃ₗᵢ[ℂ] G} {i : P} [DecidableEq V] [Fintype P] [Fintype V]
    {L : Law V} {E : P → Bond V} {o : V} {D : P → Finset V} {p : V → ℝ}
    {l : V → List P} {X Y : V → G}

local instance : InnerProductSpace ℝ G := InnerProductSpace.rclikeToReal ℂ G

def pull (U : P → G ≃ₗᵢ[ℂ] G) (l : V → List P) (X : V → G) (v : V) : G :=
  (frame U (l v)).symm (X v)

theorem sector_error (h : Simple L) (c : Family L E o D) (words : ∀ v, Word D v (l v))
    (p : V → ℝ) (X : V → G) (t : Program L E U Y) :
    (∑ v, p v * ‖X v - Y v‖^2) = cost p univ (pull U l X) (Y o) := by
  apply sum_congr rfl
  intro v _
  have e : Y v = frame U (l v) (Y o) := by rw [frame_eq,t.propagate h c (words v)]
  have a := (frame U (l v)).norm_map (pull U l X v - Y o)
  rw [map_sub,pull,LinearIsometryEquiv.apply_symm_apply,← e] at a
  rw [a]
  rfl

theorem program_flip (h : Simple L) (c : Family L E o D)
    (words : ∀ v, Word D v (l v)) (old : Program L E W X)
    (agree : ∀ j, j ≠ i → W j = U j) (norm : mass p univ = 1) :
    let a := X o
    let b := relative U W (l (E i).a) i a
    let q := mass p (D i)
    let m := a + q • (b-a)
    (∃ Y, Y o = m ∧ Program L E U Y) ∧
    ∀ Y, Program L E U Y →
      (∑ v, p v * ‖X v - Y v‖^2) = (1-q)*q*‖b-a‖^2 + ‖m-Y o‖^2 := by
  intro a b q m
  let x := pull U l X
  have e (v : V) : x v = if v ∈ D i then b else a := by
    unfold x pull
    rw [old.propagate h c (words v)]
    exact Word.replacement c (words (E i).a) agree (words v) (X o)
  have avg : weighted p (D i) x = mass p (D i) • b := by
    unfold weighted mass
    rw [sum_smul]
    exact sum_congr rfl fun v hv => by rw [e,if_pos hv]
  have off : ∀ v ∉ D i, x v = a := fun v ne => by rw [e,if_neg ne]
  have inside : cost p (D i) x b = 0 := by
    apply sum_eq_zero
    intro v hv
    simp [e v,hv]
  obtain ⟨r,t⟩ := price norm off avg
  rw [inside,zero_add] at t
  refine ⟨(arbitrary_input h c U m).exists,?_⟩
  intro Y hy
  rw [sector_error h c words p X hy]
  change cost p univ x (Y o) = _
  rw [projection norm x,t,r]

theorem no_program_only (h : Simple L) (c : Family L E o D)
    (old : Program L E W X) (new : Program L E U X) (i : P) :
    W i (X (E i).a) = U i (X (E i).a) :=
  (old.edge h c i).symm.trans (new.edge h c i)

end ClockFlow.Bonds
