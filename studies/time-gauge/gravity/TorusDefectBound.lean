import TorusDefectSpeed

/-! # A common angular modulus for the full Hamiltonian and all spatial cutoffs -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open Short (Section retain retain_mem retain_weak retain_norm)
open AntiWick.Infinite.Packet.Charge (ball)

def WeakBound (u : Atlas s c) (a L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x ∈ domain s a, ∀ y ∈ domain s a, ∀ J : Section,
    |u.H (retain J y) - u.H (retain J x)| ≤ L * ‖weaken y - weaken x‖

theorem weak_bound (ha : Window u a) : ∃ L, WeakBound u a L := by
  have hc : Convex ℝ (compactSet s a) :=
    ((convex_closedBall ((s,0,0):TorusAtlas.State) a).linear_image
      weaken.toLinearMap).closure
  have hf : ContinuousOn (fderiv ℝ u.hw) (compactSet s a) :=
    fun _ hx => (ha.analytic _ hx).fderiv.continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := (compact s a).exists_bound_of_continuousOn (f:=fderiv ℝ u.hw) hf
  refine ⟨|L|,abs_nonneg _,?_⟩
  intro x hx y hy J
  have h := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (ha.analytic z hz).differentiableAt) hL
    (mem_compactSet (retain_mem hx J)) (mem_compactSet (retain_mem hy J))
  have he : weaken (retain J y) - weaken (retain J x) = retain J (weaken y - weaken x) := by
    rw [retain_weak,retain_weak,map_sub]
  rw [Real.norm_eq_abs,he] at h
  exact h.trans (mul_le_mul (le_abs_self L) (retain_norm J _) (norm_nonneg _) (abs_nonneg _))

variable {R L : ℝ} {S : Finset Site}

theorem displacement (hR : 0 < R) (hS : ball R ⊆ S)
    (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : 0 < a)
    (r : ℝ) (j : I) (θ : ℝ) (z : Labels) :
    ‖weaken (data b ρ ha b.unit r (turn (omitted S j) θ z)) -
      weaken (data b ρ ha b.unit r z)‖ ≤ 2*a*(|θ|/R^3) := by
  obtain ⟨hq,hp⟩ := spins S j θ b ρ ha r z
  obtain ⟨eq,ep⟩ := shear_fixed S j θ b ρ ha r z
  have h1 := weak_motion hR hS (bounds ha (rawQ b ρ b.unit z)).2 hq
  have h2 := weak_motion hR hS (bounds ha (rawP b ρ b.unit z)).2 hp
  have h0 : 0 ≤ 2*a*(|θ|/R^3) := by positivity
  simp only [weaken_apply,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff,eq,ep,sub_self,norm_zero]
  exact ⟨by simpa only [data,sub_self,norm_zero] using h0,⟨h0,h1⟩,h0,h2⟩

#print axioms weak_bound
#print axioms displacement

end ADM.Quantum.TorusAtlas.Clip.Defect
