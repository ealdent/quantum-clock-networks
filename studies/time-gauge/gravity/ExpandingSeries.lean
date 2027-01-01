import ResponseLaw
import Mathlib.Tactic.Module

/-! # Stability of the finite-power remainder under products -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

variable {δ d : ℝ} {f g : ℝ → Op} {A B : Op}

theorem Series.scale (h : Series δ f) (z : ℂ) :
    Series δ (fun t => z • f t) := by
  induction h with
  | term A d hd =>
    simp only [smul_comm z (ex _)]
    exact term (z • A) d hd
  | zero => simp only [smul_zero]; exact zero
  | add _ _ h k =>
    simp only [smul_add]
    exact h.add k

theorem Series.left (h : Series δ f) (A : Op) :
    Series δ (fun t => A * f t) := by
  induction h with
  | term B d hd =>
    simp only [mul_smul_comm]
    exact term _ d hd
  | zero => simp only [mul_zero]; exact zero
  | add _ _ h k =>
    simp only [mul_add]
    exact h.add k

theorem Series.right (h : Series δ f) (A : Op) :
    Series δ (fun t => f t * A) := by
  induction h with
  | term B d hd =>
    simp only [smul_mul_assoc]
    exact term _ d hd
  | zero => simp only [zero_mul]; exact zero
  | add _ _ h k =>
    simp only [add_mul]
    exact h.add k

theorem Series.sub (h : Series δ f) (k : Series δ g) :
    Series δ (fun t => f t - g t) := by
  have h₀ (P Q : Op) : P - Q = P + (-1:ℂ) • Q := by module
  simp only [h₀]
  exact h.add (k.scale _)

theorem Series.cost (h : Series δ f) (hd : 0 ≤ d) :
    Series δ (fun t => ex (-d*t) • f t) := by
  induction h with
  | term B e he =>
    simp only [smul_smul,product_ex,show -d + -e = -(d+e) by ring]
    exact term B (d+e) (by linarith)
  | zero => simp only [smul_zero]; exact zero
  | add _ _ h k =>
    simp only [smul_add]
    exact h.add k

theorem Series.product (h : Series δ f) (k : Series δ g) (hδ : 0 ≤ δ) :
    Series δ (fun t => f t * g t) := by
  induction h with
  | term A d hd =>
    simp only [smul_mul_assoc]
    exact (k.left A).cost (hδ.trans hd)
  | zero => simp only [zero_mul]; exact zero
  | add _ _ h k =>
    simp only [add_mul]
    exact h.add k

def Tracks (δ : ℝ) (f : ℝ → Op) (A : Op) := Series δ (fun t => f t - A)

theorem Tracks.const (δ : ℝ) (A : Op) : Tracks δ (fun _ => A) A := by
  unfold Tracks
  simp only [show A - A = 0 by abel]
  exact .zero

theorem Tracks.mul (h : Tracks δ f A) (k : Tracks δ g B) (hδ : 0 ≤ δ) :
    Tracks δ (fun t => f t * g t) (A * B) := by
  have e (P Q : Op) : P * Q - A * B = (P-A)*(Q-B) + (P-A)*B + A*(Q-B) := by
    apply LinearMap.ext
    intro p
    simp only [LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,map_sub]
    abel
  unfold Tracks at *
  simp only [e]
  exact ((h.product k hδ).add (h.right B)).add (k.left A)

theorem Tracks.limit (h : Tracks δ f A) (p : 0 < δ) : Reaches f A :=
  Reaches.of_sub ((show Series δ _ from h).limit p)

#print axioms Series.product
#print axioms Tracks.mul
#print axioms Tracks.limit

end ADM.Quantum.Response
