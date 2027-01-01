import DustWeight
import ADMLocalTransport

/-!
# Algebraic curves with finite-dimensional image

A curve is a finite sum of differentiable scalar coefficients times
fixed vectors. There is no topology on the vector space. In particular
every real-linear test with values in ℂ differentiates this curve.
-/
noncomputable section
namespace ADM.DustSeries

inductive Curve {V : Type} [AddCommGroup V] [Module ℝ V] : (ℝ → V) → V → Prop
  | term {a : ℝ → ℝ} {c : ℝ} (ha : HasDerivAt a c 0) (u : V) :
      Curve (fun r => a r • u) (c • u)
  | add {F G : ℝ → V} {v w : V} (h : Curve F v) (k : Curve G w) :
      Curve (fun r => F r + G r) (v + w)

namespace Curve
variable {V W Z : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
  {F : ℝ → V} {v : V} {G : ℝ → W} {w : W}

theorem congr {H : ℝ → V} {u : V} (h : Curve F v) (he : ∀ r, F r = H r) (hu : v = u) :
    Curve H u := (funext he) ▸ hu ▸ h

theorem const (v : V) : Curve (fun _ => v) 0 := by
  simpa only [one_smul, zero_smul] using Curve.term (hasDerivAt_const (0:ℝ) (1:ℝ)) v

theorem line (v w : V) : Curve (fun r : ℝ => v + r • w) w := by
  simpa only [one_smul, zero_add] using (const v).add (.term (hasDerivAt_id' (0:ℝ)) w)

theorem sum {ι : Type} (s : Finset ι) {F : ι → ℝ → V} {v : ι → V}
    (h : ∀ i ∈ s, Curve (F i) (v i)) :
    Curve (fun r => ∑ i ∈ s, F i r) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem map (h : Curve F v) (A : V →ₗ[ℝ] W) : Curve (fun r => A (F r)) (A v) := by
  induction h with
  | term hc u => simp only [map_smul]; exact .term hc _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik

theorem smul (h : Curve F v) (c : ℝ) : Curve (fun r => c • F r) (c • v) :=
  h.map (c • LinearMap.id)

theorem bilin (h : Curve F v) (k : Curve G w) (B : V →ₗ[ℝ] W →ₗ[ℝ] Z) :
    Curve (fun r => B (F r) (G r)) (B v (G 0) + B (F 0) w) := by
  induction h with
  | term ha u =>
    induction k with
    | term hb y =>
      simpa only [map_smul, LinearMap.smul_apply, smul_smul, Pi.mul_apply, add_smul, mul_comm] using
        Curve.term (ha.mul hb) (B u y)
    | add _ _ ih ik =>
      simp only [map_add]
      exact (ih.add ik).congr (fun _ => rfl) (by abel)
  | add _ _ ih ik =>
    simp only [map_add, LinearMap.add_apply]
    exact (ih.add ik).congr (fun _ => rfl) (by abel)

theorem mul {A : Type} [CommRing A] [Algebra ℝ A] {F G : ℝ → A} {a b : A}
    (h : Curve F a) (k : Curve G b) :
    Curve (fun r => F r * G r) (a * G 0 + F 0 * b) :=
  h.bilin k (LinearMap.mul ℝ A)

theorem complex (h : Curve F v) (A : V →ₗ[ℝ] ℂ) :
    HasDerivAt (fun r => A (F r)) (A v) 0 := by
  induction h with
  | term ha u => simp only [map_smul]; exact ha.smul_const _
  | add _ _ ih ik => simp only [map_add]; exact ih.add ik

#print axioms const
#print axioms line
#print axioms sum
#print axioms map
#print axioms bilin
#print axioms mul
#print axioms complex
end Curve
end ADM.DustSeries
