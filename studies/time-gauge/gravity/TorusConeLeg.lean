import TorusConeAngular
import TorusConeMatrix

/-! # Projected single-ray displacements with uniform norm control -/
noncomputable section
namespace ADM.Quantum.TorusCone
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open LatticeChart (Coord unitCoord)
open LatticeTT (pol_parseval test_project projected)
variable {S : Finset Site} {s c r : ℝ} {p q k : LatticeTT.Lattice}

theorem proj_bound {A : Tensor ℝ} (hp : p ≠ 0) (hs : Sym A) (hu : pair A A = 2) :
    pair (projectTT p A) (projectTT p A) ≤ 2 := by
  have pos (B : Tensor ℝ) : 0 ≤ pair B B :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have he := test_project (projected hp hs) A
  have hx := pos (A - projectTT p A)
  rw [pair_sub,pair_comm _ A,pair_sub,pair_comm (A - _) (projectTT p A),pair_sub,
    pair_comm A (projectTT p A)] at hx
  linarith

theorem coeff_le {A : Tensor ℝ} (hp : p ≠ 0) (ha : TT p A) (hn : pair A A ≤ 2) :
    |pair (pol p 0) A / 2| + |pair (pol p 1) A / 2| ≤ Real.sqrt 2 := by
  have h := pol_parseval hp ha A
  rw [Fin.sum_univ_two] at h
  apply (Real.le_sqrt (by positivity) (by norm_num)).mpr
  have hv : |pair (pol p 0) A / 2|^2 + |pair (pol p 1) A / 2|^2 ≤ 1 := by
    rw [sq_abs,sq_abs]
    linarith
  nlinarith only [hv,sq_nonneg (|pair (pol p 0) A / 2| - |pair (pol p 1) A / 2|)]

variable (b : ScaleTT.Frame) (a : Ray) (h : ∀ i : Fin 2, (a,i) ∈ S)

theorem ray_support (A : Tensor ℝ) (i : ScaleTT.Mode S)
    (hi : b.metricDirection (ScaleTT.rayCosine a h A) i ≠ 0) :
    i.1.val.1.val = a.val := by
  by_contra hn
  have hu (j : Fin 2) (d : Fin 2) : unitCoord ⟨(a,j),h j⟩ 1 i.1 d = 0 := by
    have ne : i.1 ≠ (⟨(a,j),h j⟩ : ↥S) :=
      fun he => hn (congrArg (fun k : ↥S => k.val.1.val) he)
    simp [unitCoord,ne]
  have hx (d : Fin 2) : ScaleTT.rayCosine a h A i.1 d = 0 := by
    simp only [ScaleTT.rayCosine,Pi.add_apply,Pi.smul_apply,hu,smul_zero,add_zero]
  exact hi (by apply Complex.ext <;> simp [ScaleTT.Frame.metricDirection,hx])

def Matched (b : ScaleTT.Frame) (r : ℝ) (S : Finset Site) : Prop :=
  ∀ i ∈ S, b.width i^2 = Real.exp (2*r) * freq i.1.val / 2

theorem matched_instant (r unit : ℝ) (hu : 0 < unit) :
    Matched (ScaleTT.Frame.instant r unit hu) r S := by
  intro i _
  rw [ScaleTT.Frame.instant_width,two_mul r,Real.exp_add,sq]

def slope (b : ScaleTT.Frame) (r : ℝ) := 6 * Real.exp r ^ 2 / b.unit^2

theorem ray_norm {A : Tensor ℝ} (ht : TT a.val A) (hA : pair A A ≤ 2)
    (hw : Matched b r S) {L : ℝ} (hb : freq a.val ≤ 6 * L) :
    (∑ i, ‖b.metricDirection (ScaleTT.rayCosine a h A) i‖)^2 ≤ slope b r * L := by
  let W := b.width (a,0)
  have hu := b.positive
  have hW : 0 < W := b.pos _
  have h₁ (i : Fin 2) : b.width (a,i) = W := by
    apply (sq_eq_sq₀ (b.pos _).le hW.le).mp
    change b.width (a,i)^2 = b.width (a,0)^2
    rw [hw _ (h i),hw _ (h 0)]
  have he : ∑ i, ‖b.metricDirection (ScaleTT.rayCosine a h A) i‖ ≤ Real.sqrt 2 * W / b.unit := by
    rw [ScaleTT.rayCosine]
    apply (b.metric_norm_add _ _).trans
    rw [b.metric_norm_unit,b.metric_norm_unit,← add_div,h₁ 0,h₁ 1,← add_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coeff_le (forward_ne a.property) ht hA) hW.le) hu.le
  apply (pow_le_pow_left₀ (by positivity) he 2).trans
  have hw' : W^2 = Real.exp (2*r) * freq a.val / 2 := hw _ (h 0)
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num),hw',two_mul r,Real.exp_add,slope]
  calc
    _ = Real.exp r ^ 2 / b.unit^2 * freq a.val := by ring
    _ ≤ Real.exp r ^ 2 / b.unit^2 * (6*L) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

#print axioms proj_bound
#print axioms ray_support
#print axioms ray_norm

end ADM.Quantum.TorusCone
