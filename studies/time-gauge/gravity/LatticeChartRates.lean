import LatticeChartSystem

/-! # Uniform bounds for one common contraction ball -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeCharge (Site Data charge synth idx)

/-- Norm estimates after removing one factor of the ball radius M. -/
def originRate (D M : ℝ) :=
  9*2*M + D*(2*(122*2*2*M^3) + M)

def variationRate (D M : ℝ) :=
  9*M + D*(2*(122*2*2*((M^2+2*M)*2 + 2*M)))

def momentumRate (M : ℝ) := |(-(1/2):ℝ)| * (27*M)

structure Radius (D M : ℝ) : Prop where
  pos : 0 < M
  le : M ≤ 1
  initial : originRate D M ≤ 1/400
  step : variationRate D M ≤ 1/800
  spatial : momentumRate M ≤ 1/800

theorem radius_exists (D : ℝ) : ∃ M, Radius D M := by
  have hs : ContinuousAt (originRate D) 0 := by unfold originRate; fun_prop
  have hd : ContinuousAt (variationRate D) 0 := by unfold variationRate; fun_prop
  have hp : ContinuousAt momentumRate 0 := by unfold momentumRate; fun_prop
  have e : ∀ᶠ M in 𝓝[>] (0:ℝ), Radius D M := by
    have ht : (𝓝[>] (0:ℝ)) ≤ 𝓝 0 := nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,ht (gt_mem_nhds zero_lt_one),
      ht (hs.eventually (gt_mem_nhds (show originRate D 0 < 1/400 by norm_num [originRate]))),
      ht (hd.eventually (gt_mem_nhds (show variationRate D 0 < 1/800 by norm_num [variationRate]))),
      ht (hp.eventually (gt_mem_nhds (show momentumRate 0 < 1/800 by norm_num [momentumRate])))]
      with M hm hl hs hd hp
    exact ⟨hm,hl.le,hs.le,hd.le,hp.le⟩
  exact e.exists

structure Control (A : Mat E) (M : ℝ) : Prop where
  cost : Mcost A M
  gradient : ∀ k, Mcost (fun s => dT chart k (A s)) M

variable {A X : Mat E} {M a : ℝ}

theorem Control.flux (hh : Control A M) (hx : Mcost X a) (j : I) :
    Weak (fun s => LatticeLift.flux (A s) (X s) j) (27*M*a) := by
  rw [show 27*M*a = 3*(3*(a*M+(a*M+a*M))) by ring]
  unfold LatticeLift.flux
  exact Fits.entries fun i => Fits.entries fun l =>
    ((hx i l).mul (hh.gradient j i l)).weak.sub
      ((((hx i l).mul (hh.cost j l)).d i).add (((hx i l).mul (hh.cost i j)).d l))

theorem Control.project (hh : Control A M) (hx : Mcost X a) (j : I) :
    Weak (fun s => (-(1/2):ℝ) • center (LatticeLift.flux (A s) (X s) j))
      (momentumRate M * a) := by
  exact (((hh.flux hx j).project).scale (-(1/2))).mono (le_of_eq (by unfold momentumRate; ring))

theorem cost_delta : Mcost (fun _ : E => delta) 1 := by
  intro i j
  by_cases hj : i=j
  · subst j
    simp only [delta,if_true]
    exact Cost.one
  · simp only [delta,if_neg hj]
    exact Fits.zero.mono zero_le_one

structure Window (z : E → Q) (d : E → ℝ) (B A : Mat E) (M D : ℝ) : Prop where
  rad : Radius D M
  metric : ∀ s, (g (z s)).q = delta + A s
  control : Control A M
  mom : ∀ s, Transverse (B s)
  data : Mcost B (M^2)
  factor : Cost (fun s => d s • (1:R)) D
  inv : Cost (fun s => (g (z s)).w) 2
  cov : Cost (fun s => (g (z s)).v * (g (z s)).ric) (M^2)

variable {z : E → Q} {d : E → ℝ} {B Y : Mat E} {D : ℝ}

theorem Window.q (w : Window z d B A M D) : Mcost (fun s => (g (z s)).q) 2 := by
  simp only [w.metric]
  exact (cost_delta.add w.control.cost).mono (by linarith [w.rad.le])

#print axioms radius_exists
#print axioms Control.project
end ADM.Quantum.LatticeChart
