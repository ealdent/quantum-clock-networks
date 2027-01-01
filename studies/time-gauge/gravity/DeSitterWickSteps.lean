import DeSitterWickBase

/-! # The occupation changes attached to one oriented monomial -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

abbrev Level := ℕ × ℕ

/-- q is the net circular charge added. A downward step therefore acts
on the oscillator of the opposite charge. -/
def gain (q up : Bool) (n : Level) : Level :=
  if up then
    if q then (n.1+1,n.2) else (n.1,n.2+1)
  else
    if q then (n.1,n.2-1) else (n.1-1,n.2)

def count (q up : Bool) (n : Level) : ℕ :=
  if up then
    if q then n.1+1 else n.2+1
  else
    if q then n.2 else n.1

def root (q up : Bool) (n : Level) : ℝ := √(count q up n : ℝ)

theorem root_ne {q up : Bool} {n : Level} :
    root q up n ≠ 0 ↔ count q up n ≠ 0 := by simp [root]

theorem root_positive {q up : Bool} {n : Level} (h : root q up n ≠ 0) :
    0 < count q up n := Nat.pos_of_ne_zero (root_ne.mp h)

theorem back {q up : Bool} {n : Level} (h : root q up n ≠ 0) :
    gain (!q) (!up) (gain q up n) = n ∧ root (!q) (!up) (gain q up n) = root q up n := by
  have hh := root_positive h
  have he : gain (!q) (!up) (gain q up n) = n ∧ count (!q) (!up) (gain q up n) = count q up n := by
    cases q <;> cases up <;> simp [gain,count,Prod.ext_iff] at hh ⊢ <;> omega
  exact ⟨he.1,by rw [root,root,he.2]⟩

def charge (n : Level) : ℤ := (n.1:ℤ) - n.2

def sign (q : Bool) : ℤ := if q then 1 else -1

@[simp] theorem sign_flip (q : Bool) : sign (!q) = -sign q := by cases q <;> norm_num [sign]

theorem gain_charge {q up : Bool} {n : Level} (h : root q up n ≠ 0) :
    charge (gain q up n) = charge n + sign q := by
  have hh := root_positive h
  cases q <;> cases up <;> simp [charge,gain,count,sign] at hh ⊢ <;> omega

theorem gain_ne {q up : Bool} {n : Level} (h : root q up n ≠ 0) : gain q up n ≠ n := by
  intro he
  have hh := gain_charge h
  rw [he] at hh
  cases q <;> simp [sign] at hh

def jump (i : ℕ) (q up : Bool) (w : Pattern) : Pattern := w.update i (gain q up (w i))

@[simp] theorem jump_here (i : ℕ) (q up : Bool) (w : Pattern) :
    jump i q up w i = gain q up (w i) := by simp [jump]

theorem jump_away {i k : ℕ} (h : k ≠ i) (q up : Bool) (w : Pattern) :
    jump i q up w k = w k := by simp [jump,h]

variable (e : Catalog) (g : Triad) (q : Bool) (j : Signs) (w : Pattern)

def target : Pattern :=
  jump (g.l e) (!q) j.2.2 (jump (g.j e) q j.2.1 (jump (g.i e) q j.1 w))

def ladder : ℝ :=
  root q j.1 (w (g.i e)) * root q j.2.1 (w (g.j e)) * root (!q) j.2.2 (w (g.l e))

theorem target_i : target e g q j w (g.i e) = gain q j.1 (w (g.i e)) := by
  rw [target,jump_away (g.il e),jump_away (g.ij e),jump_here]

theorem target_j : target e g q j w (g.j e) = gain q j.2.1 (w (g.j e)) := by
  rw [target,jump_away (g.jl e),jump_here,jump_away (g.ij e).symm]

theorem target_l : target e g q j w (g.l e) = gain (!q) j.2.2 (w (g.l e)) := by
  rw [target,jump_here,jump_away (g.jl e).symm,jump_away (g.il e).symm]

theorem target_away {k : ℕ} (h : k ∉ g.active e) : target e g q j w k = w k := by
  simp only [Triad.active,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  rw [target,jump_away h.2.2,jump_away h.2.1,jump_away h.1]

theorem live : ladder e g q j w ≠ 0 ↔
    root q j.1 (w (g.i e)) ≠ 0 ∧ root q j.2.1 (w (g.j e)) ≠ 0 ∧
    root (!q) j.2.2 (w (g.l e)) ≠ 0 := by
  simp only [ladder,mul_ne_zero_iff,and_assoc]

theorem target_back (h : ladder e g q j w ≠ 0) :
    target e g (!q) (flip j) (target e g q j w) = w ∧
    ladder e g (!q) (flip j) (target e g q j w) = ladder e g q j w := by
  obtain ⟨hi,hj,hl⟩ := (live e g q j w).mp h
  constructor
  · ext k : 1
    by_cases hk : k ∈ g.active e
    · simp only [Triad.active,Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl
      · rw [target_i,target_i]; exact (back hi).1
      · rw [target_j,target_j]; exact (back hj).1
      · rw [target_l,target_l]; exact (back hl).1
    · rw [target_away _ _ _ _ _ hk,target_away _ _ _ _ _ hk]
  · rw [ladder,ladder,target_i,target_j,target_l]
    simp only [flip,(back hi).2,(back hj).2,(back hl).2]

theorem active_iff (h : ladder e g q j w ≠ 0) (k : ℕ) :
    k ∈ g.active e ↔ target e g q j w k ≠ w k := by
  obtain ⟨hi,hj,hl⟩ := (live e g q j w).mp h
  refine ⟨fun hk => ?_,fun ne => by_contra (fun hn => ne (target_away e g q j w hn))⟩
  simp only [Triad.active,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl
  · rw [target_i]; exact gain_ne hi
  · rw [target_j]; exact gain_ne hj
  · rw [target_l]; exact gain_ne hl

#print axioms target_back
#print axioms active_iff
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
