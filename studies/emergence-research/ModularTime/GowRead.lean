import ModularTime.GowQuantum

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem ModeState.response_bound (m : ModeState E h) (p : 0 < t) :
    ((m.state t p).response-fringe (reference h t))^2 ≤ m.mode.excess t/8 := by
  have e := (m.state t p).probability_bound (rate_pos h t) 0
  have g : (m.state t p).noise (rate h t) 0=m.mode.excess t := by
    simp only [Input.noise,m.power_eq p,m.kinetic_eq p,zero_mul,mul_zero,
      zero_pow (by decide : 2≠0),sub_zero,add_zero]
    rfl
  rw [g] at e
  exact e.trans (div_le_div_of_nonneg_left (m.mode.nonnegative p) (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (rate_one _ _)))

abbrev Field (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  ∀ n, ModeState E (tick n)

namespace Field

def modes (x : Field E) : Waves := fun n => (x n).mode
def read (x : Field E) (p : 0 < t) (n : ℕ) := ((x n).state t p).response

theorem near {x : Field E} (i : 0 < s) (p : 0 < t) (v : x.modes.regular s) :
    close (x.read p) (fringe ∘ base t) := by
  have a := Waves.move i p v
  unfold Waves.regular at a
  unfold close
  apply a.dominate (1/8)
  refine Eventually.of_forall (fun n => ?_)
  rw [abs_of_nonneg (sq_nonneg _),one_div,inv_mul_eq_div]
  exact (x n).response_bound p

theorem reading_iff {x : Field E} {u : ℝ}
    (i : 0 < s) (p : 0 < t) (r : 0 < u) (v : x.modes.regular s) :
    close (x.read p) (fringe ∘ base u) ↔ t=u := by
  have g := near i p v
  exact ⟨fringe_unique p r g,fun h => by rw [← h]; exact g⟩

/-- The measured probabilities may come from unrelated states, with
arbitrary correlations among modes. Their excitation budgets can be
certified at different, unknown areas. -/
theorem read_unique {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {x : Field E} {y : Field F} {a b : ℝ}
    (i : 0 < a) (j : 0 < b) (p : 0 < s) (r : 0 < t)
    (v : x.modes.regular a) (w : y.modes.regular b)
    (e : close (x.read p) (y.read r)) : s=t :=
  fringe_unique p r (near i p v) (e.trans (near j r w))

end Field
end ModularTime.Gowdy

