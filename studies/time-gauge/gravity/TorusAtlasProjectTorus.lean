import TorusAtlas
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # A compact concrete torus that remembers all trigonometric evaluations -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Project
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Set Topology

abbrev Trigonometric := {a : R // Trig a}

def row (x : Point) (a : Trigonometric) := eval x a.val
abbrev CircleCube := ↥(Set.range row)
def point (x : Point) : CircleCube := ⟨row x,Set.mem_range_self _⟩

theorem point_continuous : Continuous point :=
  (continuous_pi fun a : Trigonometric => (smooth a.val).continuous).subtype_mk _

theorem point_periodic {x y : Point} (h : point x = point y) (i : I) :
    ∃ n : ℤ, (n:ℝ) * (2*Real.pi) = x i - y i := by
  let p : Lattice := Pi.single i 1
  have ph (u : Point) : phase p u = u i := by
    simp [p,phase,Pi.single_apply,ite_mul]
  have c : eval x (cosine p 0) = eval y (cosine p 0) :=
    congrArg (fun z : CircleCube => z.val ⟨_,Trig.cosine p 0⟩) h
  have s : eval x (sine p 0) = eval y (sine p 0) :=
    congrArg (fun z : CircleCube => z.val ⟨_,Trig.sine p 0⟩) h
  simp only [sine_eval,cosine_eval,ph,add_zero] at c s
  rw [← Real.cos_eq_one_iff,Real.cos_sub,c,s,← sq,← sq,add_comm,Real.sin_sq_add_cos_sq]

theorem point_eval {x y : Point} (h : point x = point y) (a : R) : eval x a = eval y a := by
  obtain ⟨n,hn⟩ := point_periodic h 0
  obtain ⟨m,hm⟩ := point_periodic h 1
  obtain ⟨k,hk⟩ := point_periodic h 2
  let T := 2 * Real.pi
  have e : x - n • (T • axis 0) - m • (T • axis 1) - k • (T • axis 2) = y := by
    funext j
    fin_cases j <;> simp [T,axis] <;> linarith
  exact (((periodic a 2).sub_zsmul_eq k).trans
    (((periodic a 1).sub_zsmul_eq m).trans ((periodic a 0).sub_zsmul_eq n))).symm.trans
      (congrArg (fun z => eval z a) e)

private abbrev period := 2 * Real.pi
private def cellBox : Set Point := Icc 0 (fun _ => period)

/-- Every point has a single representative valid for all periodic fields. -/
private theorem representative (x : Point) : ∃ y ∈ cellBox, ∀ f : R, eval y f = eval x f := by
  obtain ⟨a, ha⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 0) 0).exists
  obtain ⟨b, hb⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 1) 0).exists
  obtain ⟨c, hc⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 2) 0).exists
  rw [zero_add] at ha hb hc
  let y := x - a • (period • axis 0) - b • (period • axis 1) - c • (period • axis 2)
  refine ⟨y, ?_, fun f => ?_⟩
  · have bounds (i : Fin 3) : y i ∈ Icc (0 : ℝ) period := by
      fin_cases i
      · simpa [y, axis, period, mul_comm] using Ico_subset_Icc_self ha
      · simpa [y, axis, period, mul_comm] using Ico_subset_Icc_self hb
      · simpa [y, axis, period, mul_comm] using Ico_subset_Icc_self hc
    exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩
  · unfold y period
    exact ((periodic f 2).sub_zsmul_eq c).trans
      (((periodic f 1).sub_zsmul_eq b).trans ((periodic f 0).sub_zsmul_eq a))



private def cover (x : ↥cellBox) := point x.val

private instance cell_compact : CompactSpace ↥cellBox :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private theorem cover_onto : Function.Surjective cover := by
  rintro ⟨_,x,rfl⟩
  obtain ⟨y,hy,e⟩ := representative x
  exact ⟨⟨y,hy⟩,Subtype.ext (funext fun i => e i.val)⟩

instance cube_compact : CompactSpace CircleCube :=
  ⟨by rw [← cover_onto.range_eq]
      exact isCompact_range (show Continuous cover from point_continuous.comp continuous_subtype_val)⟩

def downstairs (a : R) (z : CircleCube) := eval z.property.choose a

theorem downstairs_point (a : R) (x : Point) : downstairs a (point x) = eval x a :=
  point_eval (Subtype.ext (point x).property.choose_spec) a

theorem downstairs_continuous (a : R) : Continuous (downstairs a) := by
  have h : IsQuotientMap cover := IsQuotientMap.of_surjective_continuous cover_onto
    (point_continuous.comp continuous_subtype_val)
  rw [h.continuous_iff]
  simp only [Function.comp_def,cover,downstairs_point]
  exact (smooth a).continuous.comp continuous_subtype_val

#print axioms point_eval
#print axioms downstairs_continuous
end ADM.Quantum.TorusAtlas.Project
