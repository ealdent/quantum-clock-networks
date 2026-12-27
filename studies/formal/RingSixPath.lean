import Formal.RingSixSlice
import Formal.RingSixFork

/-!
On 03,02,24 choose two independent columns of the map through station 2.
The determinant is allowed to shrink. Dividing it by the determinant of
the last station gives the size of the unobserved input direction.
-/
noncomputable section
namespace RingSix

abbrev Bend (k : Type*) := D → D → M k

def path {k : Type*} [Field k] (U : H → M k) (W : D → D → V k)
    (N : Bend k) (R : D → M k) : Table k :=
  fun t s h a b => dot (pencil U (W t s) h) (act (N t a) (R s b))

structure Corridor (e : K) (U : H → M K) (W : D → D → V K)
    (N : Bend K) (R : D → M K) : Prop where
  top : ∀ h, MB (U h)
  middle : BoundedTwo W
  turn : ∀ t a, MB (N t a)
  leaf : ∀ t, MB (R t)
  peak : Peaks e (path U W N R)

namespace Corridor
variable {e : K} {U : H → M K} {W : D → D → V K} {N : Bend K} {R : D → M K}

def u (N : Bend K) (R : D → M K) (i : D) := act (N i i) (R i i)
def v (N : Bend K) (R : D → M K) (i : D) := act (N i (flip i)) (R i (flip i))
def d (N : Bend K) (R : D → M K) (i : D) := wedge (u N R i) (v N R i)
def ell (N : Bend K) (R : D → M K) (i : D) := d N R i / width R i
def Z (U : H → M K) (W : D → D → V K) (i : D) := pencil U (W i i)
def pairDet (U : H → M K) (W : D → D → V K) (i : D) :=
  wedge (Z U W i (hh i)) (Z U W i mid)

variable (p : Corridor e U W N R)
include p

theorem bound (i h) : VB (Z U W i h) := (p.top h).act (p.middle i i)
theorem rim : Ends e R := by
  intro i
  apply (p.peak.on i).right _ (p.leaf i)
    (fun h a => act (trn (N i a)) (Z U W i h))
  · exact fun h a => (p.turn i a).trn.act (p.bound i h)
  · intro h a b
    rw [path,transpose,dot_comm]; rfl

theorem width_bdd (i) : Bdd (width R i) := (p.leaf _ _).wedge (p.leaf _ _)
theorem width_low (i) : e ≼ₛ width R i := (p.rim i).lower p.peak.small p.peak.nz
theorem width_ne (i) : width R i ≠ 0 := (p.width_low i).nz p.peak.nz

theorem spot (i) : Strong (dot (Z U W i (hh i)) (u N R i)) := (p.peak.on i).top
theorem ordinary (i h) : dot (Z U W i h) (v N R i) ≍ₛ e := (p.peak.on i).row _ _
theorem other (i h) (b : h ≠ hh i) : dot (Z U W i h) (u N R i) ≍ₛ e :=
  (p.peak.on i).rest _ _ _ (fun z => b z.1)
theorem columns (i) : Rim e (u N R i) (v N R i) :=
  ⟨(p.turn _ _).act (p.leaf _ _),(p.turn _ _).act (p.leaf _ _),
    ⟨_,p.bound _ _,p.spot i,(p.ordinary _ _).low⟩,
    ⟨_,p.bound _ _,(p.other i mid (mid_ne i)).low,p.ordinary _ _⟩⟩
theorem d_low (i) : e ≼ₛ d N R i := (p.columns i).lower p.peak.small p.peak.nz
theorem d_ne (i) : d N R i ≠ 0 := (p.d_low i).nz p.peak.nz
theorem d_high (i) : d N R i ≼ₛ width R i := by
  have f : VS (v N R i) (width R i) :=
    (p.rim.entries p.peak.small p.peak.nz i).act (p.turn _ _)
  have g := (p.columns i).main
  exact ((f 1).left (g 0)).sub ((f 0).left (g 1))
theorem ell_bdd (i) : Bdd (ell N R i) := (p.d_high i).div
theorem ell_ne (i) : ell N R i ≠ 0 := div_ne_zero (p.d_ne i) (p.width_ne i)
theorem ell_id (i) : ell N R i*width R i = d N R i := div_mul_cancel₀ _ (p.width_ne i)

theorem det_scale (i) : pairDet U W i * d N R i ≍ₛ e :=
  Same.det_of_tests p.peak.small p.peak.nz (p.spot i)
    (p.ordinary _ _).low (p.other i mid (mid_ne i)).low (p.ordinary _ _)

/-- Every off-input column is small in the basis of the two selected columns. -/
theorem off_both (i j) : VS (act (N i (flip i)) (R i j)) (d N R i) := by
  apply solve_transfer (p.bound i (hh i)) (p.bound i mid) _ _ p.peak.nz (p.det_scale i)
  · rw [dot_comm]; exact ((p.peak.on i).row (hh i) j).low
  · rw [dot_comm]; exact ((p.peak.on i).row mid j).low

theorem off_n (i j) : VS (N i (flip i) j) (ell N R i) :=
  solve_small (p.leaf _ _) (p.leaf _ _) (p.off_both i i j)
    (p.off_both i (flip i) j) (p.width_ne i)

theorem off_det (i) : det (N i i) ≍ₛ ell N R i := by
  have q := ((p.peak.on i).col mid i).left (p.peak.on i).top
  have m := q.det_sub (((p.peak.on i).col (hh i) i).low.mul ((p.peak.on i).mixed i i).low)
    p.peak.small p.peak.nz
  simp only [path,apply_det] at m
  change pairDet U W i * (det (N i i)*width R i) ≍ₛ e at m
  have n := (scaled_ne (p.det_scale i) p.peak.nz).1
  have k := (m.trans (p.det_scale i).symm).left_cancel n
  rw [← p.ell_id i] at k
  exact k.cancel (p.width_ne i)

/-- Vanishing at the mixed row implies vanishing at every noncorner row.
    The implication is preserved in the limit, even for a shrinking basis. -/
theorem mark (i) : Mark i (near (Z U W i)) (sv (u N R i)) := by
  let w := stretch (d N R i)⁻¹ (v N R i)
  have wq : VB w := by
    intro j
    change Bdd ((d N R i)⁻¹ * v N R i j)
    rw [← div_eq_inv_mul]
    exact ((p.columns i).entries p.peak.small p.peak.nz j).div
  have un := (p.columns i).main
  have ind : wedge (sv (u N R i)) (sv w) ≠ 0 := by
    rw [← sh_wedge un wq,show wedge (u N R i) w = 1 by
      rw [show w = stretch (d N R i)⁻¹ (v N R i) from rfl,wedge_scaled]
      exact inv_mul_cancel₀ (p.d_ne i),sh_one]
    exact one_ne_zero
  have o (h) (n : h ≠ hh i) : dot (near (Z U W i) h) (sv (u N R i)) = 0 := by
    rw [near,← sh_dot (p.bound _ _) un]
    exact ((p.other _ _ n).tiny p.peak.small).sh
  refine ⟨?_,o,?_⟩
  · rw [near,← sh_dot (p.bound _ _) un]
    exact (p.spot i).sh
  intro x z h n
  obtain ⟨a,b,rfl⟩ := decomposition ind x
  rw [dot_comb,o mid (mid_ne _),mul_zero,zero_add,mul_eq_zero] at z
  rw [dot_comb,o h n,mul_zero,zero_add,mul_eq_zero]
  apply z.imp_right
  intro m
  rw [near,← sh_dot (p.bound _ _) wq, (p.bound i mid |>.dot wq).sh_zero] at m
  rw [near,← sh_dot (p.bound _ _) wq]
  apply Tiny.sh
  unfold w at m ⊢
  rw [dot_stretch'] at m ⊢
  exact ((below_refl _).mul ((p.ordinary i h).trans (p.ordinary i mid).symm).low).tiny m

theorem silent (i) (s : Strong (d N R i)) (h) (n : h ≠ hh i) :
    near (Z U W i) h = 0 := by
  funext j
  have q := solve_scaled (p.columns i).main (p.columns i).off
    (p.other _ _ n).low (p.ordinary _ _).low j
  exact ((q.of_mul s).tiny p.peak.small).sh

end Corridor
end RingSix
