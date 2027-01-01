import TorusSpacetime

/-! # Joint smoothness of the moving frame and its directional derivatives -/
noncomputable section
namespace ADM.Quantum.Motion.Moving.Weyl
open TorusSpace TorusAtlas
open TorusAtlas.Homogeneous (Tangent RegularAt)
open TorusAtlas.Spacetime (Axis along entry coframe)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c τ : ℝ} {u : Atlas s c} {b : Gauge u} {γ : ℝ → TorusAtlas.State}

/-- The vector is frozen during each directional derivative but varies smoothly
with the base event. Differentiate in the extra real parameter only. -/
theorem along_smooth {V : Tangent → Tangent} {z : Tangent} (F : ℝ → Point → ℝ)
    (hv : ContDiffAt ℝ ∞ V z)
    (hf : ContDiffAt ℝ ∞ (fun y : Tangent => F y.1 y.2) z) :
    ContDiffAt ℝ ∞ (fun y : Tangent => along (V y) y.2 (fun t x => F (y.1+t) x)) z := by
  let L := fun w : Tangent × ℝ => w.1 + w.2 • V w.1
  have hl : ContDiffAt ℝ ∞ L (z,0) :=
    contDiffAt_fst.add (contDiffAt_snd.smul (hv.comp (z,0) contDiffAt_fst))
  have he : ContDiffAt ℝ ∞ (fun y : Tangent => F y.1 y.2) (L (z,0)) := by
    simpa only [L,zero_smul,add_zero] using hf
  let G := fun (y : Tangent) (t : ℝ) => F (y.1+t*(V y).1) (y.2+t • (V y).2)
  have hG : ContDiffAt ℝ ∞ (Function.uncurry G) (z,0) := he.comp (z,0) hl
  have hd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (G y) 0) z :=
    hG.fderiv (g := fun _ => (0:ℝ)) contDiffAt_const (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1:ℝ)))

theorem frame_smooth (h : RegularAt b γ τ) (x : Point) (i : Axis) :
    ContDiffAt ℝ ∞ (fun y : Tangent => Spacetime.frame b (γ y.1) y.2 i) (τ,x) := by
  cases i with
  | some i => exact contDiffAt_const
  | none =>
    have hu : ContDiffAt ℝ ∞ (fun y : Tangent => eval y.2 (Spacetime.leaf b (γ y.1)).U)
        (τ,x) := (h.lapse x).inv (right_ne_zero_of_mul (b.oriented (γ τ) x).ne)
    have hX : ContDiffAt ℝ ∞ (fun y : Tangent => fun j => eval y.2 (b.shift (γ y.1) j))
        (τ,x) := contDiffAt_pi.mpr fun j => h.shift j x
    exact hu.smul (contDiffAt_const.prodMk hX.neg)

theorem entry_smooth {V : Tangent → Tangent} {z : Tangent} (hv : ContDiffAt ℝ ∞ V z)
    (i : Axis) : ContDiffAt ℝ ∞ (fun y => entry (V y) i) z := by
  cases i with
  | none => exact contDiffAt_fst.comp z hv
  | some i => exact contDiffAt_pi.mp (contDiffAt_snd.comp z hv) i

theorem commutator_smooth (h : RegularAt b γ τ) (x : Point) (i j : Axis) :
    ContDiffAt ℝ ∞ (fun y : Tangent => Spacetime.Geometry.commutator b γ y.1 y.2 i j)
      (τ,x) := by
  have hc (i j k : Axis) : ContDiffAt ℝ ∞
      (fun y : Tangent => Spacetime.Geometry.change b γ y.1 y.2 i j k) (τ,x) :=
    along_smooth (fun t p => entry (Spacetime.frame b (γ t) p j) k)
      (frame_smooth h x i) (entry_smooth (frame_smooth h x j) k)
  exact ((hc i j none).sub (hc j i none)).prodMk
    (contDiffAt_pi.mpr fun k => (hc i j (some k)).sub (hc j i (some k)))

theorem spatial_smooth (h : RegularAt b γ τ) (x : Point) {V : Tangent → Tangent}
    (hv : ContDiffAt ℝ ∞ V (τ,x)) (i : I) :
    ContDiffAt ℝ ∞ (fun y : Tangent => Homogeneous.spatial b (γ y.1) y.2 (V y) i) (τ,x) :=
  (entry_smooth hv (some i)).add ((entry_smooth hv none).mul (h.shift i x))

theorem coframe_smooth (h : RegularAt b γ τ) (x : Point) {V : Tangent → Tangent}
    (hv : ContDiffAt ℝ ∞ V (τ,x)) (i : Axis) :
    ContDiffAt ℝ ∞ (fun y : Tangent => coframe b (γ y.1) y.2 (V y) i) (τ,x) := by
  cases i with
  | none => exact (h.lapse x).mul (entry_smooth hv none)
  | some i => exact spatial_smooth h x hv i

theorem line_smooth (h : RegularAt b γ τ) (x : Point) {V W : Tangent → Tangent}
    (hv : ContDiffAt ℝ ∞ V (τ,x)) (hw : ContDiffAt ℝ ∞ W (τ,x)) :
    ContDiffAt ℝ ∞ (fun y : Tangent => Homogeneous.line b (γ y.1) y.2 (V y) (W y)) (τ,x) := by
  simp only [Homogeneous.line_eq,Matrix.mulVec,dotProduct,atPoint,Matrix.of_apply]
  refine ContDiffAt.add ?_ (ContDiffAt.sum fun i _ => (spatial_smooth h x hv i).mul ?_)
  · exact (((h.lapse x).pow 2).neg.mul (entry_smooth hv none)).mul (entry_smooth hw none)
  · exact ContDiffAt.sum fun j _ => (h.metric i j x).mul (spatial_smooth h x hw j)

#print axioms along_smooth
#print axioms frame_smooth
#print axioms commutator_smooth
#print axioms coframe_smooth
#print axioms line_smooth

end ADM.Quantum.Motion.Moving.Weyl
