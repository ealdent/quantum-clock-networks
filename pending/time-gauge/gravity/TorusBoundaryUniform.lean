import TorusBoundarySites
import TorusUniversalWindow
import TorusBoundaryCube

/-! # One triangle has a fixed strict sign on a common neighborhood -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open LatticeAtlas (envelope_pos)
open Universal (Curved positive)

def delta (i : Site) : Coord := envelope (idx i 1) • wave i 1

def pm (i : Site) : State := (0,0,delta i)
def qm (i : Site) : State := (0,delta i,0)

theorem pm_eq (i : Site) : weaken (pm i) = envelope (idx i 1) • P i := by
  simp only [pm,delta,P,AntiWick.Infinite.Signal.momentumDir,← map_smul,Prod.smul_mk,smul_zero]

theorem qm_eq (i : Site) : weaken (qm i) = envelope (idx i 1) • Q i := by
  simp only [qm,delta,Q,← map_smul,Prod.smul_mk,smul_zero]

def response (u : Atlas s c) (i j k : Site) (d : State) :=
  third u.hw d (weaken (pm i)) (weaken (pm j)) (weaken (qm k))

structure Signed (u : Atlas s c) (a : ℝ) (i j k : Site) (σ : ℝ) : Prop where
  window : Window u a
  curved : Curved u a
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  sign : ∀ d ∈ domain s a, 0 < σ * response u i j k d

theorem signed_exists (u : Atlas s c) :
    ∃ a i j k σ, Signed u a i j k σ := by
  obtain ⟨i,j,k,hij,hik,hjk,h⟩ := triangle u
  let σ := response u i j k (s,0,0)
  have hn : σ ≠ 0 := by
    simp only [σ,response,pm_eq,qm_eq,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    exact mul_ne_zero (envelope_pos _).ne' (mul_ne_zero (envelope_pos _).ne'
      (mul_ne_zero (envelope_pos _).ne' h))
  have hx : ContDiffAt ℝ 3 u.hw (s,0,0) := (u.analytic_hw u.near.self_of_nhds).contDiffAt
  have hc : ContinuousAt (response u i j k) (s,0,0) :=
    (((third_cont hx).clm_apply continuousAt_const).clm_apply continuousAt_const).clm_apply
      continuousAt_const
  have hh : ∀ᶠ d in 𝓝 ((s,0,0) : State), 0 < σ * response u i j k d :=
    (continuousAt_const.mul hc).eventually (lt_mem_nhds (mul_self_pos.mpr hn))
  obtain ⟨a,ha,hw⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (u.near.and ((positive u).and hh))
  exact ⟨a,i,j,k,σ,⟨ha,fun _ hd => (hw hd).1⟩,fun _ hd => (hw hd).2.1,
    hij,hik,hjk,fun _ hd => (hw hd).2.2⟩

#print axioms pm_eq
#print axioms qm_eq
#print axioms signed_exists

end ADM.Quantum.TorusAtlas.Clip.Boundary
