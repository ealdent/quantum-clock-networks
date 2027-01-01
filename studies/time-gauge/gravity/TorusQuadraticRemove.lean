import TorusQuadraticPropagate
import TorusQuadraticCore
import TorusQuadraticSupport
import TorusGravitonVacuum

/-! # Removing the active clips by agreement on bounded occupation sectors. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

variable (ρ : TorusQuantum.Width) (w : Window u a) (A : Finset Site)

/-- The requested Planck scale and the input frame are independent parameters.
Every matched frame is allowed at every positive scale. -/
def clippedPath (p : ℝ × ScaleTT.Frame) : Path Space :=
  ambient (active_regular (atPlanck p.2 p.1) ρ w A 0)

def inverseUnit (p : ℝ × ScaleTT.Frame) : ℝ := (atPlanck p.2 p.1).hbar⁻¹

def matchedLimit (s : ℝ) : Filter (ℝ × ScaleTT.Frame) :=
  (𝓝[>] 0) ×ˢ Filter.principal {b | Pair.Matched s b}

theorem clip_agrees :
    TorusUnitary.Core.Agrees (levels s c A a) (clippedPath ρ w A) inverseUnit (matchedLimit s) := by
  obtain ⟨C,_,hc⟩ := core_error w ρ A
  intro n ε he
  have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun h : ℝ => C * h * ((n:ℝ)+4)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((hi.const_mul C).mul_const (((n:ℝ)+4)^2))
  apply eventually_prod_principal_iff.mpr
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds he)] with h hh hs β hm t ht x hx
  let b := atPlanck β h
  have hb : b.hbar = h := by
    unfold b
    rw [atPlanck_pos β (show 0 < h from hh),AntiWick.Infinite.Packet.Chart.quantum_hbar]
  have her := hc b (Pair.at_matched hm h) t ht n (n+2) le_rfl x hx
  change ‖(-Complex.I * (↑(b.hbar⁻¹):ℂ)) • (active b ρ w A 0 t).op x -
    (corePath s c A (n+2)).generator 1 t x‖ ≤ ε * ‖x‖
  rw [core_gen,Complex.ofReal_inv,mul_smul,←smul_sub,norm_smul,norm_neg,Complex.norm_I,one_mul]
  refine her.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  rw [hb]
  exact le_of_lt hs

theorem clip_uniform (x : Space) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ r t, |r| ≤ a → |t| ≤ a →
      let b := atPlanck β h
      ‖(ambient (active_regular b ρ w A 0)).evolve b.hbar⁻¹ r t x - propagate s c A r t x‖ < ε := by
  have hc := TorusUnitary.Core.compare (cutoff_agrees s c A a) (cutoffLimit s c A a)
    (clip_agrees ρ w A) x he
  filter_upwards [eventually_prod_principal_iff.mp hc] with h hh β hm r t hr ht b
  rw [propagate_eq s c A hr ht]
  exact hh β hm r t hr ht
#print axioms clip_agrees
#print axioms clip_uniform

end ADM.Quantum.Osgood.Quadratic
