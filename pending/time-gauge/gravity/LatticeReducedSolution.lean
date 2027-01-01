import LatticeReducedExtension

/-! # The scaled family of exact vacuum data -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)

structure Solution (s c : ℝ) (S : Finset Site) (x p : Data) where
  δ : ℝ
  cost : ℝ
  Z : Mat
  W : ℝ → State R
  radius : 0 < δ
  regular : Regular Z cost
  momentum : ∀ t, (W t).P = c • (volumeCovector (pencil s (metricField S x) t) 1).1 +
    lifted δ (dual s (metricField S p)) Z t
  extension : LatticeCharge.Extension (2*s) c S x p (pencil s (metricField S x))
    (fun t => pack ((W t).P,(W t).ρ))
  vacuum : ∀ᶠ t in 𝓝 (0:ℝ), Vacuum c (pencil s (metricField S x) t) (W t)

variable {S : Finset Site} {x p : Data} {c s : ℝ}

/-- The logarithmic length s is arbitrary. No continuity with respect to s
or to the choices of the finite TT input is assumed. -/
theorem scaled_pencil (s : ℝ) (hc : c ≠ 0) (hz : charge S x p = 0) :
    Nonempty (Solution s c S x p) := by
  obtain ⟨δ,r,Z,hd,hr,he⟩ := converged (mul_ne_zero (Real.exp_pos s).ne' hc)
    (show charge S x (Real.exp (-(2*s)) • p) = 0 by rw [charge_scale,hz,smul_zero])
  rw [metric_scale] at he
  have hs := lifted_symm (δ := δ) (sym_scale (metric_tt S p).sym (Real.exp (-(2*s))))
    (fun u => (hr.normal u).sym)
  let W := fun t => initial (pencil s (metricField S x) t) c
    (lifted δ (dual s (metricField S p)) Z t) (hs t)
  refine ⟨⟨δ,r,Z,W,hd,hr,fun _ => rfl,?_,?_⟩⟩
  · simp only [W,fixture]
    exact pencil_extension s c S x p hd hr
  · filter_upwards [he] with t ht
    exact scaled_vacuum (hs t) (path_scalar_zero (metric_tt S x).sym t)
      ((energy_eq _ _ _ _ _).trans ht.1) ht.2

theorem scaled_iff (s : ℝ) (hc : c ≠ 0) :
    (∃ (z : ℝ → Q) (W : ℝ → State R),
      LatticeCharge.Extension (2*s) c S x p z (fun t => pack ((W t).P,(W t).ρ)) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Vacuum c (z t) (W t)) ↔ charge S x p = 0 := by
  constructor
  · rintro ⟨z,W,hv,he⟩
    have e := he.filter_mono (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    exact hv.metric_necessary (W := W) (e.mono fun _ ht => ht.field) (e.mono fun _ ht => ht.shift)
  · intro hz
    obtain ⟨u⟩ := scaled_pencil s hc hz
    exact ⟨_,_,u.extension,u.vacuum⟩

variable (u : Solution s c S x p)

def Solution.q (_u : Solution s c S x p) (t : ℝ) := (g (pencil s (metricField S x) t)).q

def Solution.P (t : ℝ) := lifted u.δ (dual s (metricField S p)) u.Z t

theorem Solution.metric :
    ∀ᶠ t in 𝓝 (0:ℝ), u.q t = Real.exp (2*s) • (delta + t • metricField S x) := by
  filter_upwards [path_q (metric_tt S x).sym] with t ht
  exact congrArg (Real.exp (2*s) • ·) ht

theorem Solution.shifted (t : ℝ) :
    u.P t = (u.W t).P - c • (volumeCovector (pencil s (metricField S x) t) 1).1 := by
  rw [u.momentum,add_sub_cancel_left]
  rfl

theorem Solution.orthogonal (t : ℝ) {k : Lattice} {A : Tensor ℝ} (hk : k ≠ 0)
    (ha : TT k A) (f : ℝ) :
    avg (pair (tensor k A f) (u.P t)) =
      t * Real.exp (-(2*s)) * avg (pair (tensor k A f) (metricField S p)) := by
  simp only [Solution.P,lifted,dual,pair_add,pair_rate,map_add,map_smul,
    (u.regular.normal _).orth hk ha,smul_eq_mul,mul_zero,add_zero,mul_assoc]

#print axioms scaled_pencil
#print axioms scaled_iff
#print axioms Solution.orthogonal
end ADM.Quantum.LatticeReduced
