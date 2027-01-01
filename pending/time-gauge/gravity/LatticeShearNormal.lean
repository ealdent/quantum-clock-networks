import LatticeShearBase

/-! # The ADM force tested against a fixed TT metric displacement

P is held fixed after subtraction of c times the volume gradient.
The path uses the actual SPD region, and H and D are the full constraints.
-/
noncomputable section
namespace ADM.Quantum.LatticeShear
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open LatticeChart
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)


def bending (θ P : Tensor R) : R :=
  2 * pair θ (act P P) - pair delta P * pair θ P

def density (c : ℝ) (θ P : Tensor R) : R :=
  bending θ P - (c/2:ℝ) • pair θ P

def generator (c : ℝ) (N : R) (X : Vec R) (P : Tensor R) (hp : Sym P) (z : Q) :=
  (g z).H (initial z c P hp) (minimal (3*c^2/16)) integral N +
  (g z).D (initial z c P hp) integral X

def force (c : ℝ) (N : R) (X : Vec R) (θ P : Tensor R) (hp : Sym P) :=
  -deriv (fun t => generator c N X P hp (path θ t)) 0

variable {θ P : Tensor R}

theorem trace_deriv (a b : R) : half R * (b*a + a*b) = a*b := by
  rw [mul_comm b a,← two_mul,← mul_assoc,mul_comm (half R),two_half,one_mul]

theorem bending_jet (hθ : Transverse θ) (hp : Sym P) :
    JetVariation (fun t => inv θ t * kin (g (path θ t)).q P P) (bending θ P) := by
  let A := fun t => (g (path θ t)).q
  have ha : MatJet A θ := metric_jet hθ
  have e : A 0 = delta := by unfold A; rw [path_start,flat_q]
  have hb : MatJet (fun t => both (A t) P) (act θ P + act P θ) := by
    have v (t : ℝ) : both (A t) P = act (A t) (act P (A t)) := by
      rw [both_act,sym_transpose (g _).sq]
    simpa only [v,e,delta_act,act_delta,zero_add] using ha.mul ((MatJet.const P).mul ha)
  have h₁ := pair_jet (MatJet.const P) hb
  have h₂ := pair_jet ha (MatJet.const P)
  have h₃ := (w_jet hθ).mul (h₁.sub ((JetVariation.const (half R)).mul (h₂.mul h₂)))
  simp only [inv_base,zero_mul,zero_add,one_mul,e,zero_pair,pair_zero,add_zero,trace_deriv,
    pair_add,pair_act_right P θ P,pair_act P P θ,sym_transpose hp,← two_mul,
    pair_comm (act P P) θ] at h₃
  exact h₃

theorem density_jet (c : ℝ) (hθ : Transverse θ) (hp : Sym P) :
    JetVariation (fun t => (g (path θ t)).energy
      (initial (path θ t) c P hp) (minimal (3*c^2/16))) (density c θ P) := by
  have hs : JetVariation (fun t => (g (path θ t)).ric) 0 := by
    simpa only [path,scalar_read,scalar_linear hθ] using
      region.jet (flat 0) metric.ric (pack (θ,0))
  have he := ((bending_jet hθ hp).sub
    ((pair_jet (metric_jet hθ) (MatJet.const P)).smul (c/2))).sub ((v_jet hθ).mul hs)
  simp only [pair_zero,add_zero,zero_mul,mul_zero,sub_zero] at he
  simp only [energy_eq]
  exact he

theorem normal_derivative (c : ℝ) (N : R) (hθ : Transverse θ) (hp : Sym P) :
    HasDerivAt (fun t => (g (path θ t)).H (initial (path θ t) c P hp)
      (minimal (3*c^2/16)) integral N) (avg (N * density c θ P)) 0 := by
  have hd := ((Variation.const N).mul (density_jet c hθ hp).base).average
  rw [zero_mul,zero_add] at hd
  exact hd

theorem shift_derivative (c : ℝ) (X : Vec R) (hθ : Sym θ) (hp : Sym P) :
    HasDerivAt (fun t => (g (path θ t)).D (initial (path θ t) c P hp) integral X)
      (avg (dot X (flux θ P))) 0 := by
  have hd := (Variation.line (dot X (flux delta P)) (dot X (flux θ P))).average
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [path_q hθ] with t ht
  rw [initial_shift,ht]
  simp only [dot,flux_left,flux_scale_left,mul_add,mul_smul_comm,
    Finset.sum_add_distrib,Finset.smul_sum]

theorem generator_derivative (c : ℝ) (N : R) (X : Vec R) (hθ : Transverse θ) (hp : Sym P) :
    HasDerivAt (fun t => generator c N X P hp (path θ t))
      (avg (N * density c θ P) + avg (dot X (flux θ P))) 0 :=
  (normal_derivative c N hθ hp).add (shift_derivative c X hθ.sym hp)

theorem force_eq (c : ℝ) (N : R) (X : Vec R) (hθ : Transverse θ) (hp : Sym P) :
    force c N X θ P hp = -(avg (N * density c θ P) + avg (dot X (flux θ P))) := by
  rw [force,(generator_derivative c N X hθ hp).deriv]

#print axioms density_jet
#print axioms generator_derivative
#print axioms force_eq
end ADM.Quantum.LatticeShear
