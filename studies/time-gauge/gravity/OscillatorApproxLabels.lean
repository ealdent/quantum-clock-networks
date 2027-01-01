import OscillatorApproxUniform

/-! # Uniform estimates pass through the periodic mean -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


private theorem avg_bound (a : R) {ε : ℝ} (h : ∀ x, |eval x a| < ε) : |avg a| < ε := by
  have l := avg_pos (ε • (1:R) + a) (fun x => by
    rw [map_add, map_smul, map_one, smul_eq_mul, mul_one]
    linarith [(abs_lt.mp (h x)).1])
  have u := avg_pos (ε • (1:R) - a) (fun x => by
    rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one]
    exact sub_pos.mpr (abs_lt.mp (h x)).2)
  rw [map_add, map_smul, avg_one, smul_eq_mul, mul_one] at l
  rw [map_sub, map_smul, avg_one, smul_eq_mul, mul_one] at u
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

def Labels {X : Type} (F : ℕ → X → R) (f : X → R) : Prop :=
  Uniform (fun n (y : X × Point) => eval y.2 (F n y.1))
          (fun y : X × Point => eval y.2 (f y.1))

namespace Labels
variable {X : Type} {F G : ℕ → X → R} {f g : X → R}

theorem same (f : X → R) {b : ℝ} (h : ∀ x y, |eval y (f x)| ≤ b) :
    Labels (fun _ => f) f :=
  Uniform.same _ (fun y => h y.1 y.2)

theorem constant (f : R) : Labels (X := X) (fun _ _ => f) (fun _ => f) := by
  obtain ⟨b,h⟩ := torus_bound f
  exact same _ (fun _ => h)

theorem mul (a : Labels F f) (b : Labels G g) :
    Labels (fun n x => F n x * G n x) (fun x => f x * g x) := by
  unfold Labels at *
  simpa only [map_mul] using a.mul b

theorem avg_complex (a : Labels F f) :
    Uniform (fun n x => (avg (F n x):ℂ)) (fun x => (avg (f x):ℂ)) := by
  unfold Labels at a
  obtain ⟨B,hB,r⟩ := a.bound
  refine ⟨⟨B+1,by positivity,fun x => ?_⟩,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact (avg_bound _ (fun y => (r (x,y)).trans_lt (lt_add_one B))).le
  intro ε hε
  filter_upwards [a.close ε hε] with n hn x
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←map_sub]
  apply avg_bound
  intro y
  rw [map_sub]
  exact hn (x,y)

theorem pair (a : Labels F f) (b : Labels G g) :
    Uniform (fun n x => B (F n x) (G n x)) (fun x => B (f x) (g x)) :=
  (a.mul b).avg_complex
end Labels

#print axioms Labels.avg_complex
#print axioms Labels.pair
end ADM.Quantum.HalfFock.Oscillator.Approx
