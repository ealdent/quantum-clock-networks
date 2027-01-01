import GowdyVolumeUVRelay

/-! # Constructing the momentum shear from positions at two different slices -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


variable {h : ℝ}

def gain (w a b h g : ℝ) := g * Complex.normSq (relay w a b h (1,1)).1

theorem aligned_kick (hr : (relay w a b h (1,1)).2 = -(relay w a b h (1,1)).1)
    (g : ℝ) (z : ℂ × ℂ) :
    relay w a b h (oppKick g z) = kick (gain w a b h g) (relay w a b h z) := by
  have hs : z.1 - z.2 =
      conj (relay w a b h (1,1)).1 * ((relay w a b h z).1 + (relay w a b h z).2) := by
    have hp := relay_pairing w a b h (1,1) z
    rw [hr,map_neg] at hp
    simp only [map_one,one_mul] at hp
    rw [← hp]
    ring
  unfold oppKick
  rw [relay_sub w a b h z,hr,hs]
  apply Prod.ext <;> simp only [kick,gain,Complex.ofReal_mul,← Complex.mul_conj] <;> ring

theorem aligned_ray (hr : (relay w a b h (1,1)).2 = -(relay w a b h (1,1)).1)
    (g : ℝ) (z : Labels) :
    localOp w a b (push h (opp g (ray z))) =
      push (gain w a b h g) (localOp w a b (push h (ray z))) := by
  rw [opp_ray,push_ray,localOp_ray,push_ray,localOp_ray,push_ray]
  apply congrArg ray
  apply Subtype.ext
  simp only [labelStep_val,kickLabel_val,oppLabel_val]
  exact aligned_kick hr g z.val

theorem aligned_operator (hr : (relay w a b h (1,1)).2 = -(relay w a b h (1,1)).1)
    (g : ℝ) (x : Oscillator) :
    localOp w a b (push h (opp g x)) = push (gain w a b h g) (localOp w a b (push h x)) := by
  have he := ray_ext (A := ((opp g).trans (push h)).trans (localOp w a b))
    (B := ((push h).trans (localOp w a b)).trans (push (gain w a b h g)))
    (aligned_ray hr g)
  exact DFunLike.congr_fun he x

/-- Synthesis uses the position test at two slices and the known evolution
between them, in the Heisenberg picture at a. -/
def twoStep (w a b h r : ℝ) : Op Oscillator :=
  ((((push h).trans (localOp w a b)).trans (push r)).trans
    (localOp w b a)).trans (push (-h))

theorem synthesize (hd : front w a b ≠ back w a b) (g : ℝ) :
    ∃ h r : ℝ, twoStep w a b h r = opp g := by
  obtain ⟨h,hr⟩ := align_step hd
  refine ⟨h,gain w a b h g,?_⟩
  ext1 x
  simp only [twoStep,LinearIsometryEquiv.trans_apply,← aligned_operator hr,
    localOp_comp,localOp_self,push_add,neg_add_cancel,push_zero]

theorem twoStep_joint (w a b : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × Oscillator => twoStep w a b p.1.1 p.1.2 p.2) := by
  simp only [twoStep,LinearIsometryEquiv.trans_apply]
  have he {α : Type} [TopologicalSpace α] {f : α → ℝ} {v : α → Oscillator}
      (hf : Continuous f) (hv : Continuous v) :
      Continuous (fun i => push (f i) (v i)) :=
    by simpa only [Function.comp_def] using push_joint.comp (hf.prodMk hv)
  refine he ?_ ?_
  · fun_prop
  refine Continuous.comp' (localOp w b a).continuous ?_
  refine he ?_ ?_
  · fun_prop
  refine Continuous.comp' (localOp w a b).continuous ?_
  refine he ?_ ?_ <;> fun_prop

#print axioms aligned_kick
#print axioms aligned_operator
#print axioms synthesize
#print axioms twoStep_joint

end ADM.Gowdy.VolumeUV.Rigidity
