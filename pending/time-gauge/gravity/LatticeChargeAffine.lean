import LatticeChargeLinear

/-! # Sharpness for the three constant shifts

The initial TT data have smooth symmetric affine representatives. This
gives a converse for the three translations alone, with no assertion
about any other constraint. -/
noncomputable section
namespace ADM.Quantum.LatticeCharge
open TorusSpace Wheeler Filter
open TensorForm (Index Ray vector)
open LatticeTT (mode pol)
open HJ (rescale background movedMomentum movedTangent)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000
open scoped ContDiff

theorem smooth_affine {F : ℝ → R} (f g : R)
    (h : ∀ᶠ t : ℝ in 𝓝 0, F t = f + t • g) : SmoothSlice F g := by
  obtain ⟨δ,hd,he⟩ := Metric.eventually_nhds_iff.mp h
  have d : ContDiff ℝ ∞ (fun y : ℝ × Point => eval y.2 f + y.1 * eval y.2 g) :=
    ((smooth f).comp contDiff_snd).add (contDiff_fst.mul ((smooth g).comp contDiff_snd))
  refine ⟨⟨δ,hd,d.contDiffOn.congr ?_⟩,?_⟩
  · intro y hy
    have a : dist y.1 0 < δ := by rwa [Real.dist_eq,sub_zero]
    rw [ShapeTime.joint,he a,map_add,map_smul,smul_eq_mul]
  · intro x
    have e : HasDerivAt (fun t : ℝ => eval x f + t * eval x g) (eval x g) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (eval x g)).const_add (eval x f)
    apply e.congr_of_eventuallyEq
    filter_upwards [h] with t ht
    rw [ht,map_add,map_smul,smul_eq_mul]

def affineConfig (s : ℝ) (S : Finset Site) (x : Data) (t : ℝ) : Q :=
  region.move (rescale s background) (Real.exp s • synth S x) t

def affineMomentum (s c : ℝ) (S : Finset Site) (x p : Data) (t : ℝ) : Fields J :=
  movedMomentum c (rescale s background) 0 +
    t • movedTangent c (rescale s background) (Real.exp s • synth S x) (Real.exp (-s) • synth S p)

theorem affine_start (s : ℝ) (S : Finset Site) (x : Data) :
    affineConfig s S x 0 = rescale s background := region.start _ _

theorem affine_line (s : ℝ) (S : Finset Site) (x : Data) :
    ∀ᶠ t : ℝ in 𝓝 0, (affineConfig s S x t).val =
      (rescale s background).val + t • Real.exp s • synth S x := by
  filter_upwards [region.near _ (rescale s background).property (Real.exp s • synth S x)] with t ht
  simp only [affineConfig,Region.move,dif_pos ht,map_smul,projected_synth]

theorem affine_extension (s c : ℝ) (S : Finset Site) (x p : Data) :
    Extension s c S x p (affineConfig s S x) (affineMomentum s c S x p) where
  start := affine_start _ _ _
  initial := by rw [affine_start,affineMomentum,zero_smul,add_zero]
  config i := smooth_affine ((rescale s background).val i) _
    ((affine_line s S x).mono (fun _ h => congrFun h i))
  momentum i := by
    rw [affine_start]
    exact smooth_affine (movedMomentum c (rescale s background) 0 i) _
      (Eventually.of_forall fun _ => rfl)

private theorem project_vol (z : Q) :
    project region.flip (HJ.momentumAt z HJ.volume) = HJ.momentumAt z HJ.volume := by
  rw [HJ.volume,HJ.momentumAt_label]
  exact region.projected (region.mom_symm z metric.v)

private theorem project_vol_hessian (z : Q) (v : Fields J) :
    project region.flip (HJ.hessianAt z HJ.volume v) = HJ.hessianAt z HJ.volume v := by
  rw [HJ.volume,HJ.hessianAt_label]
  apply region.projected
  intro j
  have e : region.momenta metric.v (region.flip j) = region.momenta metric.v j :=
    region.extForm fun y => region.mom_symm y metric.v j
  change region.velocity z (region.momenta metric.v (region.flip j)) v =
    region.velocity z (region.momenta metric.v j) v
  rw [e]

theorem affine_symmetric (s c : ℝ) (S : Finset Site) (x p : Data) (t : ℝ) :
    Sym (unpack (affineMomentum s c S x p t)).1 := by
  apply (project_iff _).mp
  simp only [affineMomentum,movedMomentum,movedTangent,map_add,map_smul,map_zero,
    project_vol,project_vol_hessian,projected_synth]

private theorem match_quad {f : ℝ → ℝ} {a b c : ℝ}
    (e : ∀ᶠ t : ℝ in 𝓝 0, f t = t*a + t^2*b) (h : HasDerivAt f 0 0)
    (k : Tendsto (fun t => f t / t^2) (𝓝[≠] 0) (𝓝 c)) :
    ∀ᶠ t : ℝ in 𝓝 0, f t = t^2*c := by
  have d : HasDerivAt (fun t : ℝ => t*a+t^2*b) a 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const a).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const b)
  have ha := (d.congr_of_eventuallyEq e).unique h
  have hb : b = c := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) k
    filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    rw [ht,ha,mul_zero,zero_add,mul_div_cancel_left₀ _ (pow_ne_zero 2 (show t ≠ 0 from hn))]
  filter_upwards [e] with t ht
  rw [ht,ha,hb,mul_zero,zero_add]

theorem affine_exact (s c : ℝ) (S : Finset Site) (x p : Data) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ j : I,
      spatial (affineConfig s S x t) (affineMomentum s c S x p t) (axisShift j) =
        t^2 * charge S x p j := by
  let q := rescale s background
  let v := Real.exp s • synth S x
  let P := movedMomentum c q 0
  let w := movedTangent c q v (Real.exp (-s) • synth S p)
  have H := affine_extension s c S x p
  apply eventually_all.mpr
  intro j
  refine match_quad (a := pairing P (partialField j v)) (b := pairing w (partialField j v))
    ?_ (H.linear (axisShift j)) (H.quadratic j)
  filter_upwards [affine_line s S x] with t ht
  rw [spatial_axis,ht,map_add,background_fixed,zero_add,map_smul]
  change pairing (P + t • w) (t • partialField j v) = _
  rw [map_add,LinearMap.add_apply,map_smul pairing,LinearMap.smul_apply,
    map_smul (pairing P) t,map_smul (pairing w) t]
  simp only [smul_eq_mul]
  ring

/-- No inference of solvability for spatially varying shifts or lapses. -/
theorem sharp (s c : ℝ) (S : Finset Site) (x p : Data) :
    charge S x p = 0 ↔
      ∃ (z : ℝ → Q) (P : ℝ → Fields J), Extension s c S x p z P ∧
        (∀ t, Sym (unpack (P t)).1) ∧
        ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ j, spatial (z t) (P t) (axisShift j) = 0 := by
  constructor
  · intro h
    refine ⟨_,_,affine_extension s c S x p,affine_symmetric s c S x p,?_⟩
    filter_upwards [(affine_exact s c S x p).filter_mono nhdsWithin_le_nhds] with t ht j
    rw [ht,h,Pi.zero_apply,mul_zero]
  · rintro ⟨z,P,h,_,e⟩
    exact h.necessary e

#print axioms affine_extension
#print axioms affine_symmetric
#print axioms affine_exact
#print axioms sharp
end ADM.Quantum.LatticeCharge
