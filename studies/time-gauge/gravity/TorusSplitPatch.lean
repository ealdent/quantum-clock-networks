import TorusMetricField
import TorusLapseBounds

/-! # Uniformly controlled TT splitting of arbitrary test families on an ADM atlas -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Filter
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded)
open TorusMetric
open TorusModuli.Hamilton (motion)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1050000
variable {s c : ℝ} {d : State} (u : Atlas s c)

def Atlas.splitZ : Mat State := u.t • u.h + (-2/c:ℝ) • u.bending

theorem Atlas.split_sym (y : State) : Sym (u.splitZ y) := by
  have h₁ : Sym ((u.t • u.h) y) := sym_scale (u.hsum.free xIn_le y).sym _
  refine sym_plus h₁ (sym_scale ?_ _)
  have hp : Sym ((rawP u.k s u.t + u.Y) y) :=
    sym_plus (u.bounds.mom y).sym (u.regular.aligned.comp y).sym
  intro i j
  simp only [Atlas.bending,rate,block,bend,TorusMetric.normal,Pi.smul_apply,Pi.sub_apply,
    both_sym _ hp i j,(g _).sq i j]

theorem Atlas.splitZ_at (hd : Ball s u.t d) :
    u.splitZ (param s u.t (weaken d)) =
      u.X d + (-2/c:ℝ) • drift d.1 (u.core d) (u.P d) := by
  rw [Atlas.splitZ,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,u.bending_eq hd]
  rfl

theorem Atlas.split_patch {Y : Mat State} {b : ℝ} (hb : 0 < b)
    (hy : Mcost Y b) (sy : ∀ y, Sym (Y y)) :
    ∃ (f : Family State) (X : State → Vec R) (T : Mat State),
      Bounded f X (96*b) ∧ Mcost T (290*b) ∧ (∀ y, Free (T y)) ∧
      ∀ y, T y = TorusLapse.output ((u.t • u.h) y) (Y y) (u.splitZ y) (f y) (X y) := by
  have hh := u.bounds.control.cost.mono u.coefficients.1
  have hd (l i j : I) := (u.bounds.control.gradient l i j).mono u.coefficients.1
  have hz : Mcost u.splitZ (1/1000) := u.coefficients.2.2
  have sh (y : State) : Sym ((u.t • u.h) y) := sym_scale (u.hsum.free xIn_le y).sym _
  obtain ⟨f,X,hf,ht⟩ := TorusLapse.solve_bound hb le_rfl hh hd hy hz sh sy u.split_sym
  refine ⟨f,X,_,hf,TorusLapse.output_bound le_rfl hh hd hy hz hf,fun y => ?_,fun _ => rfl⟩
  rw [TorusLapse.output_eq]
  exact ht y

#print axioms Atlas.split_sym
#print axioms Atlas.splitZ_at
#print axioms Atlas.split_patch
end ADM.Quantum.TorusAtlas
