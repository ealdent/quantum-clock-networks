import SliceTileCombine

/-! # One continuous component for each ordered pair of cells -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
open scoped InnerProduct Real
open Pair LocalAction.Torus
variable {E H K : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {G : ℝ → Op E} {δ r t a R : ℝ} {n : ℕ} {p : ℤ × ℤ} {x y : X}
variable (f : Factors G H) (P : Packets H K)

def clip (a R t : ℝ) := max a (min (a+4*R) t)

theorem clip_eq (ht : t ∈ Icc a (a+4*R)) : clip a R t = t := by
  rw [clip,min_eq_right ht.2,max_eq_right ht.1]

theorem clip_mem (a t : ℝ) (hR : 0 < R) : clip a R t ∈ Icc a (a+4*R) :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_cont (a R : ℝ) : Continuous (clip a R) := by unfold clip; fun_prop

def origin (n : ℕ) (p : ℤ × ℤ) := anchor (n+1) p.1 p.2

def first (n : ℕ) (p : ℤ × ℤ) (t : ℝ) := weight (n+1) p.1 t

def second (n : ℕ) (p : ℤ × ℤ) (t : ℝ) := weight (n+1) p.2 t * (detail p.1 p.2 / 2)

/-- Clipping extends the factors continuously beyond their interval.
At every contributing time the clipping map is the identity. -/
def part (n : ℕ) (p : ℤ × ℤ) (t : ℝ) : E →L[ℂ] H :=
  if detail p.1 p.2 = 0 then 0 else
    combine f (origin n p) (size n) (clip (origin n p) (size n) t)
      (first n p t) (second n p t)

theorem part_eq (ht : live n p t) : part f n p t =
    combine f (origin n p) (size n) t (first n p t) (second n p t) := by
  rw [part,if_neg ht.1,clip_eq (a:=origin n p) ht.time]

theorem part_zero (ht : ¬live n p t) : part f n p t = 0 := by
  by_cases hd : detail p.1 p.2 = 0
  · simp [part,hd]
  have he : weight (n+1) p.1 t = 0 := by
    by_contra hf
    exact ht ⟨hd,Or.inl hf⟩
  have hh : weight (n+1) p.2 t = 0 := by
    by_contra hf
    exact ht ⟨hd,Or.inr hf⟩
  simp [part,hd,first,second,combine,he,hh]

theorem part_norm (n : ℕ) (p : ℤ × ℤ) (ht : |t| ≤ 1) :
    ‖part f n p t‖^2 ≤ 4*f.D*size n := by
  by_cases h : live n p t
  · rw [part_eq f h]
    apply combine_norm f (size_pos _) (size_le _) (h.base ht) h.time
    · exact ⟨hat_nonneg _ _,hat_le _ _⟩
    obtain ⟨ha,hb⟩ := detail_bounds p.1 p.2
    exact ⟨mul_nonneg (hat_nonneg _ _) (by positivity),
      mul_le_one₀ (hat_le _ _) (by positivity) (by linarith)⟩
  rw [part_zero f h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have := f.price
  have := size_pos n
  positivity
theorem part_cont (n : ℕ) (p : ℤ × ℤ) : Continuous (part f n p) := by
  let a := origin n p
  let R := size n
  have hc : ∀ t, clip a R t ∈ Icc a (a+4*R) := fun t => clip_mem a t (size_pos _)
  have ha := (f.first a R (size_pos _)).comp_continuous (clip_cont a R) hc
  have hb := (f.second a R (size_pos _)).comp_continuous (clip_cont a R) hc
  have hl : Continuous (first n p) := weight_cont _ _
  have hr : Continuous (second n p) := (weight_cont _ _).mul continuous_const
  by_cases hd : detail p.1 p.2 = 0
  · simp only [show part f n p = (fun _ => 0) by funext t; simp [part,hd]]
    exact continuous_const
  have he : part f n p = (fun t =>
      (first n p t : ℂ) • f.left a R (clip a R t) +
      (second n p t : ℂ) • f.right a R (clip a R t)) := by
    funext t
    rw [part,if_neg hd]
    rfl
  rw [he]
  exact ((Complex.continuous_ofReal.comp hl).smul ha).add
    ((Complex.continuous_ofReal.comp hr).smul hb)

#print axioms clip_eq
#print axioms clip_mem
#print axioms clip_cont
#print axioms part_eq
#print axioms part_zero
#print axioms part_norm
#print axioms part_cont

end Mesh

end ADM.Slice
