import TorusForcePath
import TorusForceBracket

/-!
# Vacuum tangency and the remaining momentum tests

At an exact datum, the ADM vector annihilates the differential of every
smeared constraint. A different path of exact data with the same metric
velocity must therefore have momentum residual orthogonal to every ADM
metric velocity. No momentum equation along that path is assumed.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter LatticeLift
open LatticeShear (generator)
open EinsteinKinetic (MatJet)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

theorem motion_sym (z : Q) (N : R) (X : Vec R) (W : State R) :
    Sym (motion z N X W.P) := by
  rw [motion_eq z N X W 0]
  exact sym_plus (Force.normalVelocity_sym (g z) W (minimal 0) N) (lie_sym chart X _ (g z).sq)

section Curve
variable {c : ℝ} {z : ℝ → Q} {P : ℝ → Tensor R} {hs : ∀ t, Sym (P t)}
  {N : R} {X : Vec R} {T : Tensor R}

/-- At a vacuum point the differential along any path satisfying the
metric equation depends only on the shifted momentum residual. -/
theorem residual_derivative
    (hv : LatticeExact.Vacuum c (z 0) (initial (z 0) c (P 0) (hs 0)))
    (hq : MatJet (fun t => (g (z t)).q)
      (motion (z 0) N X (initial (z 0) c (P 0) (hs 0)).P))
    (hP : MatJet P T) (M : R) (U : Vec R) :
    HasDerivAt (fun t => generator c M U (P t) (hs t) (z t))
      (avg (pair (T - momentumRate c (z 0) (P 0) (hs 0) N X)
        (motion (z 0) M U (initial (z 0) c (P 0) (hs 0)).P))) 0 := by
  rw [sub_pair,map_sub,vacuum_tangent hv N X M U]
  exact generator_hasDerivAt c z P hs M U hq hP

/-- The test lapse M and shift U are arbitrary smooth periodic fields.
Exactness is only required in a neighborhood of the chosen instant. -/
theorem vacuum_residual
    (hv : ∀ᶠ t in 𝓝 (0:ℝ), LatticeExact.Vacuum c (z t) (initial (z t) c (P t) (hs t)))
    (hq : MatJet (fun t => (g (z t)).q)
      (motion (z 0) N X (initial (z 0) c (P 0) (hs 0)).P))
    (hP : MatJet P T) (M : R) (U : Vec R) :
    avg (pair (T - momentumRate c (z 0) (P 0) (hs 0) N X)
      (motion (z 0) M U (initial (z 0) c (P 0) (hs 0)).P)) = 0 := by
  rw [sub_pair,map_sub,vacuum_derivative hv hq hP M U,
    vacuum_tangent hv.self_of_nhds N X M U,sub_self]

/-- An alternative interface using ordinary pointwise time derivatives
and joint smoothness near the time slice instead of jet hypotheses. -/
theorem vacuum_residual_of_smooth
    (hv : ∀ᶠ t in 𝓝 (0:ℝ), LatticeExact.Vacuum c (z t) (initial (z t) c (P t) (hs t)))
    (sq : ∀ i j x, ContDiffAt ℝ ∞
      (fun y : ℝ × Point => eval y.2 ((g (z y.1)).q i j)) (0,x))
    (sP : ∀ i j x, ContDiffAt ℝ ∞ (fun y : ℝ × Point => eval y.2 (P y.1 i j)) (0,x))
    (hq : ∀ i j x, HasDerivAt (fun t => eval x ((g (z t)).q i j))
      (eval x (motion (z 0) N X (initial (z 0) c (P 0) (hs 0)).P i j)) 0)
    (hP : ∀ i j x, HasDerivAt (fun t => eval x (P t i j)) (eval x (T i j)) 0)
    (M : R) (U : Vec R) :
    avg (pair (T - momentumRate c (z 0) (P 0) (hs 0) N X)
      (motion (z 0) M U (initial (z 0) c (P 0) (hs 0)).P)) = 0 :=
  vacuum_residual hv
    (Force.matJet_of_smooth (P := fun t => (g (z t)).q) sq hq)
    (Force.matJet_of_smooth sP hP) M U

end Curve

/-- The ADM rates are realized by a curve in the positive metric region
whose constraints have zero first derivative for every smearing. This
curve is only a first-order witness, with no assumption of vacuum away
from zero and no assertion of a solution of the evolution equations. -/
theorem tangent_curve {c : ℝ} {z : Q} {P : Tensor R} {hp : Sym P}
    (hv : LatticeExact.Vacuum c z (initial z c P hp)) (N : R) (X : Vec R) :
    ∃ (u : ℝ → Q) (B : ℝ → Tensor R) (hs : ∀ t, Sym (B t)),
      u 0 = z ∧ B 0 = P ∧
      MatJet (fun t => (g (u t)).q) (motion z N X (initial z c P hp).P) ∧
      MatJet B (momentumRate c z P hp N X) ∧
      ∀ M U, HasDerivAt (fun t => generator c M U (B t) (hs t) (u t)) 0 0 := by
  let A := motion z N X (initial z c P hp).P
  let T := momentumRate c z P hp N X
  let u := region.move z (pack (A,0))
  let B := fun t : ℝ => P + t • T
  have ha : Sym A := motion_sym z N X (initial z c P hp)
  have ht : Sym T := momentumRate_sym c z P hp N X
  have hs : ∀ t, Sym (B t) := fun t => sym_plus hp (sym_scale ht t)
  have hu : u 0 = z := region.start z _
  have hb : B 0 = P := by simp [B]
  have hq : MatJet (fun t => (g (u t)).q) A := by
    intro i j
    simpa only [read_q,velocity_q,project_pack (A,0) ha,unpack_pack] using
      region.jet z (metric.q i j) (pack (A,0))
  have hP : MatJet B T := fun i j => JetVariation.line (P i j) (T i j)
  refine ⟨u,B,hs,hu,hb,hq,hP,fun M U => ?_⟩
  have e : ∀ {y : Q} {D : Tensor R} (hs' : Sym D), y = z → D = P →
      avg (pair T (motion y M U (initial y c D hs').P)) -
        avg (pair (momentumRate c y D hs' M U) A) = 0 := by
    intro y D hD hy hd
    subst y D
    exact sub_eq_zero.mpr (vacuum_tangent hv N X M U)
  have h := generator_hasDerivAt c u B hs M U hq hP
  rw [e (hs 0) hu hb] at h
  exact h

#print axioms motion_sym
#print axioms residual_derivative
#print axioms vacuum_residual
#print axioms vacuum_residual_of_smooth
#print axioms tangent_curve
end ADM.Quantum.TorusModuli.Hamilton
