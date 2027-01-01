import ShapeGerm

/-! Every point of data conformal to a constant metric (with constant
scalar) admits a spatial infinitesimal deformation whose germ is a
conformal change with nonzero value there. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


def HomogeneousShape (z : Q) : Prop :=
  (∀ i, chart.d i (phi z) = 0) ∧
    ∃ (f : R) (A : Tensor R), Positive f ∧ (g z).q = f • A ∧
      ∀ i j k, chart.d k (A i j) = 0

theorem flat_shape {z : Q} {f : R} (hf : Positive f) (h : (g z).q = f • delta)
    (hs : phi z = 0) : HomogeneousShape z := by
  refine ⟨fun i => by rw [hs,map_zero],f,delta,hf,h,?_⟩
  intro i j k
  unfold delta
  split <;> simp

theorem flat_homogeneous : HomogeneousShape (flat 0) :=
  flat_shape (f:=1) (fun x => by rw [map_one]; norm_num)
    (by rw [one_smul,flat_q]) (flat_phi _)

private theorem dilation_tensor (x : Point) (q : Tensor R) (i j : I) :
    ∀ᶠ y in 𝓝 x, eval y (lie chart (dilation x) q i j) =
      eval y (chart.dir (dilation x) (q i j)) + 2 * eval y (q i j) := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ a b, eval y (chart.d a (dilation x b)) =
      if a = b then 1 else 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => dilation_deriv x a b
  filter_upwards [hall] with y hy
  simp only [lie,Electric.Chart.dir,Finset.sum_add_distrib,map_add,map_sum,map_mul,hy,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

private theorem dir_zero {f : R} (h : ∀ i, chart.d i f = 0) (X : Vec R) :
    chart.dir X f = 0 := by simp only [Electric.Chart.dir,h,mul_zero,Finset.sum_const_zero]

theorem scale_as_shift {z : Q} (hz : HomogeneousShape z) (x : Point) :
    ∃ a : R, eval x a = 2 ∧
      SameNear x ((tangent (dilation x)).X z) (scale z a) := by
  obtain ⟨hs,f,A,hf,hq,hA⟩ := hz
  let X := dilation x
  let b := Two.ratio (chart.dir X f) f
  have he : b * f = chart.dir X f := by
    apply eval_ext
    intro y
    rw [map_mul,Two.ratio_at _ hf,div_mul_cancel₀ _ (hf y).ne']
  have hdir (i j : I) : chart.dir X ((g z).q i j) = b * (g z).q i j := by
    rw [hq]
    change chart.dir X (f * A i j) = b * (f * A i j)
    rw [Electric.Chart.dir_mul,dir_zero (hA i j),mul_zero,zero_add,← mul_assoc,he,mul_comm]
  refine ⟨b + 2,?_,?_⟩
  · rw [map_add,map_ofNat,Two.ratio_at _ hf,dilation_dir,zero_div,zero_add]
  rw [tangent_X,Symbol.v,dir_zero hs]
  intro j
  rcases j with _ | ⟨i,j⟩
  · exact Eventually.of_forall fun _ => rfl
  change ∀ᶠ y in 𝓝 x, eval y (lie chart X (g z).q i j) = eval y ((b+2) * (g z).q i j)
  filter_upwards [dilation_tensor x (g z).q i j] with y hy
  rw [hy,hdir,map_mul,map_mul,map_add,map_ofNat]
  ring

#print axioms flat_homogeneous
#print axioms scale_as_shift
end ADM.Quantum.ShapeTime
