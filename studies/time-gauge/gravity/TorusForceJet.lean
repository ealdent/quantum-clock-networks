import TorusForce

/-!
# Identification with the jets in the ADM bracket calculation

The physical momentum changes by c times the volume Hessian when
the shifted momentum is fixed. This term is kept throughout the
calculation until its two contributions cancel by symmetry.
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

namespace Force

/-- The metric derivative of the translation from P to π. -/
def correction (c : ℝ) (z : Q) (A : Tensor R) : Tensor R :=
  c • (unpack (region.hess z metric.v (pack (A,0)))).1

theorem correction_sym (c : ℝ) (z : Q) (A B : Tensor R) :
    avg (pair (correction c z A) B) = avg (pair (correction c z B) A) := by
  have h := region.symmetric z metric.v (pack (A,0)) (pack (B,0))
  rw [pairing_unpack,pairing_unpack,unpack_pack,unpack_pack,Symbol.test,Symbol.test,
    Symbol.contract,Symbol.contract,mul_zero,mul_zero,add_zero,add_zero] at h
  rw [correction,correction,rate_pair,rate_pair,map_smul,map_smul]
  exact congrArg (c • ·) h

theorem physical_prolong (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P) (A : Tensor R) :
    (region.prolong z (pack (A,0))).tensor (physical c P) =
      jetT (initial z c P hp).P (correction c z A) := by
  funext i j
  apply Prod.ext (read_physical c z P hp i j)
  change region.velocity z (physical c P i j) (pack (A,0)) = _
  rw [physical,Region.velocity_add,Region.velocity_const,add_zero]
  apply region.unique
  simp only [map_smul]
  exact (region.jet z (region.momenta metric.v (some (i,j))) (pack (A,0))).smul c

theorem drag_prolong (z : Q) (X : Vec R) {A : Tensor R} (ha : Sym A) :
    (region.prolong z (pack (A,0))).tensor (drag X) =
      jetT (lie chart X (g z).q) (lie chart X A) := by
  funext i j
  apply Prod.ext (read_drag z X i j)
  change region.velocity z (drag X i j) (pack (A,0)) = lie chart X A i j
  simp only [drag,lie,velocity_sum,Region.velocity_add,Region.velocity_mul,
    Region.velocity_const,Region.read_const,Region.velocity_space,Region.read_space,
    velocity_q,project_pack (A,0) ha,unpack_pack,map_zero,zero_mul,mul_zero,zero_add,add_zero]

/-- The prolongation of the kinetic term allows a nonzero background
momentum and a nonzero variation of that momentum. -/
private theorem kinetic_prolong (K : Prolong region.space chart) (G : Metric chart)
    (p : Coupling) (W : State L) (w : State R) (T Y : Tensor R)
    (hq : K.tensor metric.q = jetT G.q (both G.q T))
    (hπ : K.tensor W.P = jetT w.P Y) :
    K.j (metric.kinetic W p) =
      let q := jetT G.q (both G.q T)
      let π := jetT w.P Y
      let τ := jetPair q π
      jetPair π (actJ q (actJ π (transpose q))) - (constR R p.lam, 0) ⋆ τ ⋆ τ := by
  have ht : K.tensor (transpose metric.q) = transpose (K.tensor metric.q) := rfl
  simp only [Metric.kinetic,Metric.tau,both_act,pow_two,← mul_assoc,map_sub,K.mul,
    K.pair_j,K.act_j,ht,hq,hπ,K.constant]

theorem energy_prolong (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P) (p : Coupling)
    {A : Tensor R} (ha : Sym A) :
    (region.prolong z (pack (A,0))).j (metric.energy (localState c P hp) p) =
      (g z).energyJet (initial z c P hp) p (both (g z).b A) (correction c z A) 0 0 := by
  let K := region.prolong z (pack (A,0))
  let W := localState c P hp
  let w := initial z c P hp
  let T := both (g z).b A
  have hq : K.tensor metric.q = jetT (g z).q (both (g z).q T) := by
    simpa only [project_pack (A,0) ha,unpack_pack] using metric_prolongation z (pack (A,0))
  have hb := K.inverse_j metric (g z) hq (read_b z)
  have ht : Sym T := both_sym _ ha
  have hG := K.connection_j metric (g z) ht hq hb
  have hv : K.j metric.v = ((g z).v,(g z).dv T) := by
    unfold K T
    rw [Region.prolong_apply,read_v,velocity_v,project_pack (A,0) ha,
      unpack_pack]
  have hw : K.j metric.w = ((g z).w,(g z).dw T) := by
    unfold K T
    rw [Region.prolong_apply,read_w,velocity_w,project_pack (A,0) ha,
      unpack_pack]
  have hφ : K.j W.φ = (w.φ,0) := map_zero K.j
  have hV : K.j W.V = (w.V,w.Vφ*0) := by rw [mul_zero]; exact map_zero K.j
  have hρ : K.j W.ρ = (w.ρ,0) := map_zero K.j
  have hΛ : K.j (2 * constR L p.Λ) = (2 * constR R p.Λ,0) := by
    simp only [K.mul,K.two,K.constant,jetMul,zero_mul,mul_zero,add_zero]
  have hπ : K.tensor W.P = jetT w.P (correction c z A) := physical_prolong c z P hp A
  change K.j (metric.energy W p) = (g z).energyJet w p T (correction c z A) 0 0
  simp only [Metric.energy,Metric.ric,Metric.normGrad,Metric.energyJet,pow_two,← mul_assoc,
    map_add,map_sub,hΛ,K.mul,hv,hw,hρ,hV,K.half_const,K.constant,
    kinetic_prolong K (g z) p W w T _ hq hπ,K.pair_j,hb,K.ricci_j,hG,K.outer_j hφ]

theorem density_rate (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P)
    (N : R) (X : Vec R) {A : Tensor R} (ha : Sym A) :
    let w := initial z c P hp
    let p := minimal (3*c^2/16)
    let Y := correction c z A
    region.velocity z (density c P hp N X) (pack (A,0)) =
      N * ((g z).energyJet w p (both (g z).b A) Y 0 0).2 +
        ((g z).shiftJet w X A Y 0 0).2 := by
  have e := congrArg Prod.snd (energy_prolong c z P hp (minimal (3*c^2/16)) ha)
  rw [Region.prolong_apply] at e
  dsimp only at e
  have hd := (region.prolong z (pack (A,0))).pair_j (physical c P) (drag X)
  rw [Region.prolong_apply,physical_prolong c z P hp,drag_prolong z X ha,jetPair_eq] at hd
  have hρ : (initial z c P hp).ρ = 0 := rfl
  simp only [density,Region.velocity_add,Region.velocity_mul,Region.velocity_const,
    Region.read_const,zero_mul,zero_add,e,(Prod.mk.inj hd).2,Metric.shift_expansion,hρ,add_zero]

#print axioms correction_sym
#print axioms energy_prolong
#print axioms density_rate
end Force
end ADM.Quantum.TorusModuli.Hamilton
