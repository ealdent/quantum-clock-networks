import LatticeExactConverged

/-! # Exact vacuum data with prescribed smooth linearized TT modes -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 500000
open LatticeLift
open LatticeCharge (Site Data charge)

theorem strong_momentum (z : Q) (w : State R) (hρ : w.ρ = 0)
    (hd : ∀ X, (g z).D w integral X = 0) : (g z).divP w.P = 0 := by
  funext j
  let Y := (g z).divP w.P
  let X := spike j (Y j)
  have he := hd (applyVec (g z).b X)
  have hx : dot X Y = Y j * Y j := by simp [X,dot,spike,ite_mul]
  rw [Metric.shift,hρ,zero_mul,add_zero,hx] at he
  change avg (-2 * (Y j * Y j)) = 0 at he
  have eq (a : R) : -2 * a = -(a+a) := by ring
  rw [eq,map_neg,map_add] at he
  exact avg_square (Y j) (by linarith)

/-- The vacuum member of the Einstein-scalar theory, with the scalar
and its momentum identically zero and scalar potential zero. -/
structure Vacuum (c : ℝ) (z : Q) (w : State R) : Prop where
  field : w.φ = phi z
  vanish : w.φ = 0
  rho : w.ρ = 0
  potential : w.V = 0
  potential_deriv : w.Vφ = 0
  energy : (g z).energy w (minimal (3*c^2/16)) = 0
  divergence : (g z).divP w.P = 0
  normal : ∀ N, (g z).H w (minimal (3*c^2/16)) integral N = 0
  shift : ∀ X, (g z).D w integral X = 0

theorem vacuum_of_shifted {h P : Tensor R} (hh : Sym h) {c t : ℝ} (hs : Sym P)
    (he : residual h c t P = 0) (hd : flux (g (path h t)).q P = 0) :
    Vacuum c (path h t) (initial (path h t) c P hs) := by
  have hE := (energy_eq h c t P hs).trans he
  have hD (X : Vec R) : (g (path h t)).D (initial (path h t) c P hs) integral X = 0 := by
    rw [initial_shift,hd]
    simp [dot]
  refine ⟨(path_scalar_zero hh t).symm,rfl,rfl,rfl,rfl,hE,strong_momentum _ _ rfl hD,?_,hD⟩
  intro N
  rw [Metric.H,hE,mul_zero,map_zero]

variable {S : Finset Site} {x p : Data} {c : ℝ}

/-- The nonlinear converse with the metric fixed to its affine pencil.
Z has a joint, absolutely exponentially weighted Fourier expansion in
the spatial variables and the auxiliary amplitude angle. -/
theorem exact_pencil (hc : c ≠ 0) (hz : charge S x p = 0) :
    ∃ (δ r : ℝ) (Z : Mat) (W : ℝ → State R), 0 < δ ∧ Safe (metricField S x) Z r ∧
      (∀ t, (W t).P = c • (volumeCovector (path (metricField S x) t) 1).1 +
        lifted δ (metricField S p) Z t) ∧
      LatticeCharge.Extension 0 c S x p (path (metricField S x))
        (fun t => pack ((W t).P,(W t).ρ)) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (g (path (metricField S x) t)).q = delta + t • metricField S x ∧
        Vacuum c (path (metricField S x) t) (W t) := by
  obtain ⟨δ,r,Z,hd,hz,he⟩ := converged hc hz
  have hs := lifted_symm (δ := δ) (metric_tt S p).sym (fun s => (hz.gauge s).1)
  let W := fun t => initial (path (metricField S x) t) c (lifted δ (metricField S p) Z t) (hs t)
  refine ⟨δ,r,Z,W,hd,hz,fun _ => rfl,?_,?_⟩
  · simp only [W,fixture]
    exact lift_smooth S x p c hd hz.cost
  · filter_upwards [he,path_q (metric_tt S x).sym] with t ht hq
    exact ⟨hq,vacuum_of_shifted (metric_tt S x).sym (hs t) ht.1 ht.2⟩

/-- The charge criterion for true local vacuum initial data. Necessity
allows any smooth metric history with the specified tangent. -/
theorem exact_iff (S : Finset Site) (x p : Data) (hc : c ≠ 0) :
    (∃ (z : ℝ → Q) (W : ℝ → State R),
      LatticeCharge.Extension 0 c S x p z (fun t => pack ((W t).P,(W t).ρ)) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Vacuum c (z t) (W t)) ↔ charge S x p = 0 := by
  constructor
  · rintro ⟨z,W,hv,he⟩
    have e := he.filter_mono (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    exact hv.metric_necessary (W := W) (e.mono fun _ ht => ht.field) (e.mono fun _ ht => ht.shift)
  · intro hz
    obtain ⟨_,_,_,W,_,_,_,hv,he⟩ := exact_pencil hc hz
    exact ⟨_,W,hv,he.mono fun _ ht => ht.2⟩

#print axioms strong_momentum
#print axioms exact_pencil
#print axioms exact_iff
end ADM.Quantum.LatticeExact
