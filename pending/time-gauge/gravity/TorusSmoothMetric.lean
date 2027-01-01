import TorusSmoothRaw

/-! # The full finite chart metric derivative, including the physical scale factor -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Smooth
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout projection sectionTT piece)
open TensorForm (K K_ge_one K_pos)
open LatticeAtlas (site)
open TorusMetric
variable {s c t : ℝ} {d : State} {u : Atlas s c} {S : Finset Site}

variable {C : Set State} {F A : Mat State} {G B : Finset Site → Mat State}

theorem SpatialLimit.add (h : SpatialLimit C G F) (k : SpatialLimit C B A) :
    SpatialLimit C (fun S d => G S d + B S d) (fun d => F d + A d) := by
  intro i j js ε he
  filter_upwards [h i j js (ε/2) (half_pos he),k i j js (ε/2) (half_pos he)] with S hs ks d hd x
  simp only [Pi.add_apply,map_add]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt
    ((add_lt_add (hs d hd x) (ks d hd x)).trans_eq (add_halves _))

theorem SpatialLimit.scale (h : SpatialLimit C G F) (hk : IsCompact C)
    {w : State → ℝ} (hw : Continuous w) :
    SpatialLimit C (fun S d => w d • G S d) (fun d => w d • F d) := by
  intro i j js ε he
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn hw.continuousOn
  have hp : 0 < |r|+1 := by positivity
  filter_upwards [h i j js _ (div_pos he hp)] with S hs d hd x
  simp only [Pi.smul_apply,map_smul,smul_eq_mul,← mul_sub,abs_mul]
  have hh : |w d| ≤ |r|+1 :=
    (hr d hd).trans ((le_abs_self r).trans (le_add_of_nonneg_right zero_le_one))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_lt ((lt_div_iff₀ hp).mp (hs d hd x))

def metricTangent (u : Atlas s c) (S : Finset Site) (d : State) :=
  u.tangent (cutoff S d) (includeFinite S (u.flow S (project S d)))

theorem metricTangent_eq (u : Atlas s c) (S : Finset Site) (d : State) :
    metricTangent u S d = (2:ℝ) • u.q (cutoff S d) +
      Real.exp (2*d.1) • TorusModuli.field (u.flow S (project S d)).2.1 := by
  rw [metricTangent,Atlas.tangent,add_comm,← lift_field]
  change (2*(1:ℝ)) • u.q (cutoff S d) + _ = _
  rw [mul_one]
  rfl

theorem metricTangent_derivative (h : Ball s u.t d) (S : Finset Site) (i j : I) (x : Point) :
    HasDerivAt (fun r : ℝ => eval x (u.q (includeFinite S
      (project S d + r • u.flow S (project S d))) i j)) (eval x (metricTangent u S d i j)) 0 := by
  simp only [map_add,map_smul]
  exact u.has_tangent (h.truncate S) _ _ _ _

theorem metric_limit (b : Gauge u) (hk : IsCompact C) (hd : ∀ y ∈ C, Ball s u.t y) :
    SpatialLimit C (metricTangent u) b.metric := by
  have h : HasJets s u.t u.q := fun hk hd => u.q_jets hk hd
  have q := (h.raw_limit hk hd).scale hk (continuous_const (y:=(2:ℝ)))
  have v := (speed_limit b hk hd).scale hk
    (w:=fun d => Real.exp (2*d.1)) (by fun_prop)
  exact (q.add v).congr (fun S d _ => (metricTangent_eq u S d).symm)
    (fun d _ => (b.advance d).symm)

#print axioms metricTangent_derivative
#print axioms metric_limit
end ADM.Quantum.TorusAtlas.Smooth
