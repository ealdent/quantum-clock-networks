import SliceWeylModeEvolution

/-! # Ordinary spatial partials and the conformal-time partial

Space derivatives use exactly the axis lines of the torus calculus.
The time partial uses d/dη = a d/dt with prime_eta = 1. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open TorusSpace HJ.Flow

abbrev Scalar := ℝ → Point → ℝ

def diff (c : ℝ) (a : Axis) (f : Scalar) : Scalar := fun t y =>
  match a with
  | none => prime c (fun u => f u y) t
  | some i => deriv (fun z : ℝ => f t (y + z • axis i)) 0

def HasPartial (c : ℝ) (a : Axis) (f v : Scalar) : Prop :=
  ∀ t y, match a with
  | none => HasDerivAt (fun u => f u y) (v t y / size c t) t
  | some i => HasDerivAt (fun z : ℝ => f t (y + z • axis i)) (v t y) 0

variable {c : ℝ} {a : Axis} {f g u v : Scalar}

theorem HasPartial.eq (hf : HasPartial c a f u) : diff c a f = u := by
  funext t y
  cases a with
  | none =>
    have ha := size_pos c t
    have hd : HasDerivAt (fun w => f w y) (u t y / size c t) t := hf t y
    simp only [diff,prime,hd.deriv]
    field_simp
  | some i =>
    have hd : HasDerivAt (fun z : ℝ => f t (y + z • axis i)) (u t y) 0 := hf t y
    exact hd.deriv

theorem HasPartial.const (c : ℝ) (a : Axis) (k : ℝ) :
    HasPartial c a (fun _ _ => k) (fun _ _ => 0) := by
  intro t y
  cases a with
  | none => simpa only [zero_div] using hasDerivAt_const t k
  | some i => exact hasDerivAt_const (0:ℝ) k

theorem HasPartial.add (hf : HasPartial c a f u) (hg : HasPartial c a g v) :
    HasPartial c a (fun t y => f t y + g t y) (fun t y => u t y + v t y) := by
  intro t y
  have hx := hf t y
  have hy := hg t y
  cases a <;> dsimp only at hx hy ⊢
  · rw [add_div]; exact hx.add hy
  · exact hx.add hy

theorem HasPartial.mul (hf : HasPartial c a f u) (hg : HasPartial c a g v) :
    HasPartial c a (fun t y => f t y * g t y) (fun t y => u t y * g t y + f t y * v t y) := by
  intro t y
  have hx := hf t y
  have hy := hg t y
  cases a <;> dsimp only at hx hy ⊢
  · convert hx.mul hy using 1
    ring
  · simpa only [zero_smul,add_zero] using hx.mul hy

theorem HasPartial.mul_const (hf : HasPartial c a f u) (k : ℝ) :
    HasPartial c a (fun t y => f t y * k) (fun t y => u t y * k) := by
  simpa only [mul_zero,add_zero] using hf.mul (HasPartial.const c a k)

theorem HasPartial.const_mul (hf : HasPartial c a f u) (k : ℝ) :
    HasPartial c a (fun t y => k * f t y) (fun t y => k * u t y) := by
  simpa only [zero_mul,zero_add] using (HasPartial.const c a k).mul hf

/-- First and second partials are witnessed by derivatives, so a default
value of deriv at a singular point cannot fake a valid jet. -/
structure IsJet (c : ℝ) (f : Scalar) (d : ℝ → Point → One) (D : ℝ → Point → Two) : Prop where
  first : ∀ i, HasPartial c i f (fun t y => d t y i)
  second : ∀ i j, HasPartial c i (fun t y => d t y j) (fun t y => D t y i j)

variable {d b : ℝ → Point → One} {D B : ℝ → Point → Two}

theorem IsJet.dd (h : IsJet c f d D) (i j : Axis) :
    diff c i (diff c j f) = fun t y => D t y i j := by
  rw [(h.first j).eq,(h.second i j).eq]

theorem IsJet.const_add (hf : IsJet c f d D) (k : ℝ) :
    IsJet c (fun t y => k + f t y) d D := by
  refine ⟨fun i => ?_,hf.second⟩
  simpa only [zero_add] using (HasPartial.const c i k).add (hf.first i)

theorem IsJet.const_mul (hf : IsJet c f d D) (k : ℝ) :
    IsJet c (fun t y => k * f t y) (fun t y i => k * d t y i)
      (fun t y i j => k * D t y i j) :=
  ⟨fun i => (hf.first i).const_mul k,fun i j => (hf.second i j).const_mul k⟩

theorem IsJet.mul_const (hf : IsJet c f d D) (k : ℝ) :
    IsJet c (fun t y => f t y * k) (fun t y i => d t y i * k)
      (fun t y i j => D t y i j * k) :=
  ⟨fun i => (hf.first i).mul_const k,fun i j => (hf.second i j).mul_const k⟩

theorem IsJet.mul (hf : IsJet c f d D) (hg : IsJet c g b B) :
    IsJet c (fun t y => f t y * g t y)
      (fun t y i => d t y i * g t y + f t y * b t y i)
      (fun t y i j => D t y i j * g t y + d t y j * b t y i +
        (d t y i * b t y j + f t y * B t y i j)) :=
  ⟨fun i => (hf.first i).mul (hg.first i),fun i j =>
    ((hf.second i j).mul (hg.first i)).add ((hf.first i).mul (hg.second i j))⟩

#print axioms HasPartial.eq
#print axioms IsJet.dd
#print axioms IsJet.mul
end ADM.Slice.Tidal.Mode
