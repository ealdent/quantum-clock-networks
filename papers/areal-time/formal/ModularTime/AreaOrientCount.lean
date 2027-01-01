import ModularTime.AreaOrientOrder

/-! Each covered angle consumes a fixed part of one full period. The
closed chain gives a sharp geometric bound on the number of angles. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Orientation
open Real Set MeasureTheory Filter Topology Level
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {P : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]
    {u z : P → ℝ → ℝ} {C : ℝ} {n : ℕ} {s : ℕ → ℝ}

theorem count (h : Profiles u z C) (hn : 0 < n) (hp : s n=s 0+π)
    (ho : ∀ i < n, s i < s (i+1))
    (hg : ∀ i < n, Covers (fun p => u p (s i)) (fun p => z p (s i))) :
    4*π ≤ C ∧ n*arcsin (4*π/C) ≤ π := by
  have he (i : ℕ) : ∃ a b, i < n →
      Peak u a (s i) ∧ Peak u b (s i) ∧ 8*π ≤ z b (s i)-z a (s i) := by
    by_cases hi : i < n
    · obtain ⟨a,b,ha,hb,hw⟩ := width (hg i hi) (h.eval _) (h.vel _)
      exact ⟨a,b,fun _ => ⟨ha,hb,hw⟩⟩
    obtain ⟨p⟩ := ‹Nonempty P›
    exact ⟨p,p,fun hn' => (hi hn').elim⟩
  choose a b hab using he
  refine ⟨cap (h.size (a 0) _) (h.size (b 0) _) (hab 0 hn).2.2,?_⟩
  have hh (i : ℕ) (hi : i ≤ n) (p : P) (ht : Peak u p (s i)) :
      2*i*arcsin (4*π/C)+arcsin (z (a 0) (s 0)/C) ≤
          2*(s i-s 0)+arcsin (z p (s i)/C) ∨ i=0 := by
    induction i generalizing p with
    | zero => exact Or.inr rfl
    | succ i ih =>
      left
      have hlo : i < n := hi
      obtain ⟨ha,hb,hw⟩ := hab i hlo
      have hl := h.link hb ht (ho i hlo)
      have hd := spread (h.size _ _) (h.size _ _) hw
      push_cast
      rcases ih hlo.le (a i) ha with h₀|h₀
      · linarith only [h₀,hl,hd]
      subst i
      linarith only [hl,hd]
  have hr : Peak u (a 0) (s n) := by
    intro q
    rw [hp,h.repeat_value,h.repeat_value]
    exact (hab 0 hn).1 q
  have hf := (hh n le_rfl _ hr).resolve_right hn.ne'
  rw [hp,h.repeat_speed] at hf
  linarith only [hf]

end ModularTime.Gowdy.HistoryReader.Orientation
