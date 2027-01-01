import OscillatorApproxLabels

/-! # Uniform Gaussian-norm approximation of finite creation words -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- A finite creation expression with uniformly approximated coefficients
and labels. It retains enough structure to apply the local generator. -/
inductive Tracks {X : Type} : (ℕ → X → P) → (X → P) → Prop
  | const (z : ℂ) : Tracks (fun _ _ => lit z) (fun _ => lit z)
  | add {F G f g} : Tracks F f → Tracks G g →
      Tracks (fun n x => F n x + G n x) (fun x => f x + g x)
  | scale {A a F f} : Uniform (E := ℂ) A a → Tracks F f →
      Tracks (fun n x => A n x • F n x) (fun x => a x • f x)
  | up {L l F f} : Labels L l → Tracks F f →
      Tracks (fun n x => rise (L n x) (F n x)) (fun x => rise (l x) (f x))

namespace Tracks
variable {X : Type} {F G : ℕ → X → P} {f g : X → P}

theorem smul (a : ℂ) (h : Tracks F f) :
    Tracks (fun n x => a • F n x) (fun x => a • f x) := .scale (.constant _) h

theorem constant (p : P) : Tracks (X := X) (fun _ _ => p) (fun _ => p) := by
  induction p using creation_induction with
  | const z => exact .const z
  | add _ _ ih ik => exact .add ih ik
  | scale a _ ih => exact .smul a ih
  | step s _ ih => exact .up (.constant s) ih

theorem sub (h : Tracks F f) (k : Tracks G g) :
    Tracks (fun n x => F n x - G n x) (fun x => f x - g x) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

theorem limit (h : Tracks F f) : Tracks (fun _ => f) f := by
  induction h with
  | const z => exact .const z
  | add _ _ ih ik => exact .add ih ik
  | scale a _ ih =>
    obtain ⟨B,_,hb⟩ := a.bound
    exact .scale (Uniform.same _ hb) ih
  | up a _ ih =>
    unfold Labels at a
    obtain ⟨B,_,hb⟩ := a.bound
    exact .up (Uniform.same _ hb) ih

theorem down {L l} (h : Tracks F f) (a : Labels L l) :
    Tracks (fun n x => d (L n x) (F n x)) (fun x => d (l x) (f x)) := by
  induction h with
  | const z => simp only [d_lit]; exact constant _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | scale hb _ ih => simp only [map_smul]; exact .scale hb ih
  | up hg hp ih =>
    simp only [cross]
    exact .add (.scale (hg.pair a) hp) (.up hg ih)

theorem empty (z : ℂ) (h : Tracks F f) :
    Uniform (fun n x => form (lit z) (F n x)) (fun x => form (lit z) (f x)) := by
  induction h with
  | const w => exact .constant _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | scale a _ ih => simp only [map_smul,smul_eq_mul]; exact a.mul ih
  | up _ _ _ =>
    simp only [rise_swap,d_lit,map_zero,LinearMap.zero_apply]
    exact .constant _

theorem pairing (h : Tracks F f) (k : Tracks G g) :
    Uniform (fun n x => form (F n x) (G n x)) (fun x => form (f x) (g x)) := by
  induction h generalizing G g with
  | const z => exact k.empty z
  | add _ _ ih ik => simp only [map_add,LinearMap.add_apply]; exact (ih k).add (ik k)
  | scale a _ ih =>
    simp only [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
    exact a.star.mul (ih k)
  | up hf _ ih =>
    simp only [rise_form]
    exact ih (k.down hf)

theorem strong (h : Tracks F f) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, ‖embed (F n x) - embed (f x)‖ < ε := by
  have a := h.sub h.limit
  filter_upwards [(a.pairing a).close (ε^2) (by positivity)] with n hn x
  have e := hn x
  simp only [sub_self,map_zero,sub_zero] at e
  rw [←map_sub,←sq_lt_sq₀ (norm_nonneg _) he.le,
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),embed_inner]
  exact (Complex.re_le_norm _).trans_lt e

theorem apply_number {L l} (h : Tracks F f) (a : Labels L l) :
    Tracks (fun n x => number (L n x) (F n x)) (fun x => number (l x) (f x)) := by
  induction h with
  | const z => simp only [number_lit]; exact constant _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik
  | scale hb _ ih => simp only [map_smul]; exact .scale hb ih
  | up hg hp ih =>
    simp only [number_rise]
    exact .add (.up (a.mul hg) hp) (.up hg ih)

theorem apply_generator (m : ℝ) {L l} (h : Tracks F f) (a : Labels L l) :
    Tracks (fun n x => generator m (L n x) (F n x)) (fun x => generator m (l x) (f x)) :=
  (h.apply_number a).smul (m:ℂ)

end Tracks

#print axioms Tracks.pairing
#print axioms Tracks.strong
#print axioms Tracks.apply_generator
end ADM.Quantum.HalfFock.Oscillator.Approx
