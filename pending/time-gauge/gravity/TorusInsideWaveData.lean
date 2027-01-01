import TorusBoundarySign

/-! # Three interior cosine slots in the full atlas -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.InsideWave
open Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (band)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a d x y z : ℝ} {u : Atlas s c} {i j k : Site}

open Boundary (at_delta axis pm qm affine)

def sites (i j k : Site) : Finset Site := {i,j,k}

/-- The third sign varies position. The first two vary momentum. -/
def point (i j k : Site) (d x y z : ℝ) : Coord × Coord :=
  ((z*d) • Boundary.delta k, (y*d) • Boundary.delta j + (x*d) • Boundary.delta i)

def datum (s : ℝ) (i j k : Site) (d x y z : ℝ) : State := (s,point i j k d x y z)

def energy (u : Atlas s c) (i j k : Site) (d x y z : ℝ) : ℝ :=
  u.H (datum s i j k d x y z)

theorem shear_zero (i j k : Site) (d x y z : ℝ) :
    (point i j k d x y z).1.1 = 0 ∧ (point i j k d x y z).2.1 = 0 := by
  simp only [point,Boundary.delta,wave,Prod.fst_add,Prod.smul_fst,smul_zero,add_zero,and_self]

theorem position (i j k : Site) (d x y z : ℝ) (l : Site) (r : Fin 2) :
    (point i j k d x y z).1.2 (idx l r) =
      if r = 1 then (if l = k then z*d else 0) else 0 := by
  simp only [point,Prod.smul_snd,BoundedContinuousFunction.smul_apply,smul_eq_mul,at_delta,axis]
  split_ifs <;> simp

theorem momentum (hij : i ≠ j) (k : Site) (d x y z : ℝ) (l : Site) (r : Fin 2) :
    (point i j k d x y z).2.2 (idx l r) =
      if r = 1 then (if l = i then x*d else if l = j then y*d else 0) else 0 := by
  simp only [point,Prod.snd_add,Prod.smul_snd,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply,smul_eq_mul,at_delta,axis]
  by_cases hi : l = i
  · subst l; simp [hij,mul_ite]
  · rw [if_neg hi,if_neg hi]; split_ifs <;> simp

private theorem norm_slots {v : Coord} (h : v.1 = 0)
    (hb : ∀ l r, |v.2 (idx l r)| ≤ |d|) : ‖v‖ ≤ |d| := by
  rw [Prod.norm_def,h,norm_zero,max_le_iff]
  refine ⟨abs_nonneg _,(BoundedContinuousFunction.norm_le (abs_nonneg _)).mpr ?_⟩
  intro m
  rw [Real.norm_eq_abs]
  exact hb (LatticeAtlas.site m) m.2.2

private theorem band_mul {t : ℝ} (ht : band t) (d : ℝ) : |t*d| ≤ |d| := by
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ht

theorem point_norm (hij : i ≠ j) (k : Site) (d : ℝ) (hx : band x) (hy : band y) (hz : band z) :
    ‖(point i j k d x y z).1‖ ≤ |d| ∧ ‖(point i j k d x y z).2‖ ≤ |d| := by
  obtain ⟨hq,hp⟩ := shear_zero i j k d x y z
  constructor
  · apply norm_slots hq
    intro l r
    rw [position]
    split_ifs <;> first | exact band_mul hz _ | simp
  · apply norm_slots hp
    intro l r
    rw [momentum hij]
    split_ifs <;> first | exact band_mul hx _ | exact band_mul hy _ | simp

theorem datum_mem (s : ℝ) (hij : i ≠ j) (k : Site) (hd : |d| ≤ a)
    (hx : band x) (hy : band y) (hz : band z) : datum s i j k d x y z ∈ domain s a := by
  obtain ⟨hq,hp⟩ := point_norm hij k d hx hy hz
  rw [domain,Metric.mem_closedBall,dist_eq_norm,datum,Prod.norm_def,Prod.fst_sub,
    Prod.snd_sub,sub_self,norm_zero,max_le_iff]
  refine ⟨(abs_nonneg _).trans hd,?_⟩
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_zero]
  exact max_le (hq.trans hd) (hp.trans hd)

theorem weak_eq (s : ℝ) (i j k : Site) (d x y z : ℝ) :
    weaken (datum s i j k d x y z) =
      affine (s,0,0) (d • weaken (pm i)) (d • weaken (pm j)) (d • weaken (qm k)) x y z := by
  have he : datum s i j k d x y z = affine (s,0,0) (d • pm i) (d • pm j) (d • qm k) x y z := by
    simp only [datum,point,affine,pm,qm,Prod.smul_mk,Prod.mk_add_mk,smul_zero,
      zero_add,add_zero,smul_smul]
  rw [he]
  have h0 : weaken (s,0,0) = (s,0,0) := by simp [weaken,both_apply]
  simp only [affine,map_add,map_smul,h0]

private theorem keep_delta {S : Finset Site} (hi : i ∈ S) :
    keep S (Boundary.delta i).2 = (Boundary.delta i).2 := by
  ext m
  rw [keep_apply]
  by_cases hm : LatticeAtlas.site m ∈ S
  · exact if_pos hm
  · have hn : m ≠ idx i 1 := by rintro rfl; exact hm hi
    simp [hm,Boundary.delta,wave,tone_apply,hn]

theorem datum_cutoff (s : ℝ) (d x y z : ℝ) {S : Finset Site} (hS : sites i j k ⊆ S) :
    cutoff S (datum s i j k d x y z) = datum s i j k d x y z := by
  have hi : i ∈ S := hS (by simp [sites])
  have hj : j ∈ S := hS (by simp [sites])
  have hk : k ∈ S := hS (by simp [sites])
  simp only [cutoff_apply,datum,point,Prod.snd_add,Prod.smul_snd,map_add,map_smul,
    keep_delta hi,keep_delta hj,keep_delta hk]
  rfl

#print axioms position
#print axioms momentum
#print axioms point_norm
#print axioms datum_mem
#print axioms weak_eq
#print axioms datum_cutoff
end ADM.Quantum.TorusAtlas.Clip.InsideWave
