import OscillatorProfile

/-! # Uniform estimates for variable smooth labels -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- Uniform approximation on an arbitrary set of parameters, with the
limit bounded. This form of the estimate also handles noncompact sets. -/
structure Uniform {X E : Type} [NormedAddCommGroup E] (F : ℕ → X → E) (f : X → E) : Prop where
  bound : ∃ B : ℝ, 0 < B ∧ ∀ x, ‖f x‖ ≤ B
  close : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, ‖F n x - f x‖ < ε

namespace Uniform
variable {X E : Type} [NormedAddCommGroup E] {F G : ℕ → X → E} {f g : X → E}

theorem same (f : X → E) {b : ℝ} (h : ∀ x, ‖f x‖ ≤ b) :
    Uniform (fun _ => f) f := by
  refine ⟨⟨max b 1,lt_of_lt_of_le one_pos (le_max_right _ _),
    fun x => (h x).trans (le_max_left _ _)⟩,?_⟩
  exact fun _ he => Eventually.of_forall fun _ _ => by simpa using he

theorem constant (z : E) : Uniform (X := X) (fun _ _ => z) (fun _ => z) :=
  same _ (fun _ => le_refl ‖z‖)

theorem add (a : Uniform F f) (b : Uniform G g) :
    Uniform (fun n x => F n x + G n x) (fun x => f x + g x) := by
  obtain ⟨A,hA,r⟩ := a.bound
  obtain ⟨B,hB,s⟩ := b.bound
  refine ⟨⟨A+B,add_pos hA hB,fun x => (norm_add_le _ _).trans (add_le_add (r x) (s x))⟩,?_⟩
  intro ε hε
  filter_upwards [a.close (ε/2) (by positivity),b.close (ε/2) (by positivity)] with n h k x
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt ((add_lt_add (h x) (k x)).trans_eq (add_halves ε))

theorem neg (a : Uniform F f) :
    Uniform (fun n x => -F n x) (fun x => -f x) := by
  refine ⟨?_,?_⟩
  · simpa only [norm_neg] using a.bound
  · simpa only [←neg_sub',norm_neg] using a.close

theorem sub (a : Uniform F f) (b : Uniform G g) :
    Uniform (fun n x => F n x - G n x) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem mul {K : Type} [NormedRing K] {A B : ℕ → X → K} {u v : X → K}
    (a : Uniform A u) (b : Uniform B v) :
    Uniform (fun n x => A n x * B n x) (fun x => u x * v x) := by
  obtain ⟨U,hU,r⟩ := a.bound
  obtain ⟨V,hV,s⟩ := b.bound
  refine ⟨⟨U*V,mul_pos hU hV,fun x =>
    (norm_mul_le _ _).trans (mul_le_mul (r x) (s x) (norm_nonneg _) hU.le)⟩,?_⟩
  intro ε hε
  let δ := ε/(V+1+U)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [a.close δ hd,b.close δ hd,b.close 1 one_pos] with n h k l x
  have m : ‖B n x‖ ≤ V + 1 := by
    have t := norm_sub_norm_le (B n x) (v x)
    linarith [s x,l x]
  rw [show A n x * B n x - u x * v x =
    (A n x - u x) * B n x + u x * (B n x - v x) by noncomm_ring]
  apply (norm_add_le _ _).trans_lt
  apply lt_of_le_of_lt (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  calc
    _ ≤ ‖A n x - u x‖ * (V+1) + U * ‖B n x - v x‖ :=
      add_le_add (mul_le_mul_of_nonneg_left m (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (r x) (norm_nonneg _))
    _ < δ * (V+1) + U * δ := add_lt_add
      (mul_lt_mul_of_pos_right (h x) (by positivity)) (mul_lt_mul_of_pos_left (k x) hU)
    _ = ε := by rw [mul_comm U,←mul_add,div_mul_cancel₀ _ (by positivity)]

theorem star {A : ℕ → X → ℂ} {u : X → ℂ} (a : Uniform A u) :
    Uniform (fun n x => conj (A n x)) (fun x => conj (u x)) := by
  refine ⟨?_,?_⟩
  · simpa only [Complex.norm_conj] using a.bound
  · simpa only [←map_sub,Complex.norm_conj] using a.close

end Uniform

theorem torus_bound (f : R) : ∃ b : ℝ, ∀ x, |eval x f| ≤ b := by
  have e := uniform_cell (fun t : ℝ => t • f) (fun z => |z| < 1) (by
    intro x
    have h : ContinuousAt (fun y : ℝ × Point => |eval y.2 (y.1 • f)|) (0,x) := by
      simpa only [map_smul,smul_eq_mul] using (continuousAt_fst.mul (Variation.fixed f x)).abs
    exact h.tendsto.eventually (gt_mem_nhds (by simp)))
  have u : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,h⟩ := (u.and (e.filter_mono nhdsWithin_le_nhds)).exists
  have p : 0 < t := ht
  refine ⟨1/t,fun x => ?_⟩
  have m := h x
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos p] at m
  exact (le_div_iff₀ p).mpr ((mul_comm _ _).trans_le m.le)

#print axioms Uniform.mul
#print axioms torus_bound
end ADM.Quantum.HalfFock.Oscillator.Approx
