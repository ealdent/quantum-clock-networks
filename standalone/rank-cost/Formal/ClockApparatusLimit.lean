import Formal.ClockApparatusSix

/-!
The dimension, law and state of the reference can all
vary along the sequence. Convergence to either ideal score
still forces the variance to tend to infinity.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

open Flag Offset Filter Topology
variable {Y : ℕ → Type} [∀ i, Fintype (Y i)] (r : ∀ i, Reference (Y i))

theorem diverges {a c : ℝ} (p : Offset.Top) (g : a ≠ 0) (u : 0 < c)
    {ε : ℕ → ℝ} (z : Tendsto ε atTop (𝓝 0))
    (h : ∀ i, c ≤ ε i * width (r i) p a) :
    Tendsto (fun i => (r i).variance) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have w := z.mul_const ((a*p.level/2)^2+b)
  rw [zero_mul] at w
  filter_upwards [w.eventually (gt_mem_nhds u)] with i e
  by_contra! f
  have l := (lt_of_lt_of_le u (h i))
  have t : 0 < ε i := pos_of_mul_pos_left l (width_pos (r i) p a g).le
  exact (not_le.mpr e) ((h i).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl f.le) t.le))

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (a : ℝ) (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)
variable (g : a ≠ 0) {η b : ℝ} (z : η ≠ 0) (j : 0 < b) (l : b ≤ 1)
include s h k g z j l

theorem near_event {m : ℕ} [NeZero m] (M : ℕ → Meter m (Window d))
    (f : ∀ i, permitted (r i) a φ ψ P (M i)) (v : ZMod m) (x w y : ZMod d) (n : x ≠ w)
    (t : Tendsto (fun i => |impact (left P d) (right P d) η x w y b (M i) v|)
      atTop (𝓝 (b*factor η/5))) :
    Tendsto (fun i => (r i).variance) atTop atTop := by
  obtain ⟨p⟩ := top_exists
  have e := (tendsto_const_nhds (x:=b*factor η/5)).sub t
  rw [sub_self] at e
  refine diverges r p g (eventCharge_pos a η z j g) e fun i =>
    event_cost (r i) p a φ ψ P s h k η g j.le l (M i) (f i) v x w y n ?_
  simp

theorem near_guess (Q : ℕ → Meter d (Window d)) (f : ∀ i, permitted (r i) a φ ψ P (Q i))
    (y : ZMod d) (n : 2 ≤ d)
    (t : Tendsto (fun i => Flag.guess (Q i) η (left P d) (right P d) y b)
      atTop (𝓝 (Flag.optimum d η b))) :
    Tendsto (fun i => (r i).variance) atTop atTop := by
  obtain ⟨p⟩ := top_exists
  have c := loss_pos (r 0) p a η n g z j
  rw [loss,lt_div_iff₀ (width_pos (r 0) p a g),zero_mul] at c
  have e := (tendsto_const_nhds (x:=Flag.optimum d η b)).sub t
  rw [sub_self] at e
  refine diverges r p g c e fun i =>
    guess_cost (r i) p a φ ψ P s h k (Q i) (f i) η g j.le l y ?_
  simp

end ClockNetwork.Apparatus
