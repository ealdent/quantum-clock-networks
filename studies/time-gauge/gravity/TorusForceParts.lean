import TorusForceJet

/-!
# The normal and shift contributions in canonical variables

These identities are off shell. The momentum derivative in the normal
part is read from the unsmeared kinetic energy, including its trace term.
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

variable (G : Metric chart) (w : State R) (p : Coupling)

/-- Covariant metric velocity supplied by the normal part. -/
def normalVelocity (N : R) : Tensor R := both G.q (N • G.velocity w p)

theorem normalVelocity_sym (N : R) : Sym (normalVelocity G w p N) :=
  both_sym _ (fun i j => congrArg (N * ·) (G.velocity_sym w p i j))

/-- Metric variation of H[N] at fixed physical momentum. -/
def normalPart (N : R) (A : Tensor R) : ℝ :=
  avg (N * (G.energyJet w p (both G.b A) 0 0 0).2)

private theorem lowered_split (q π H Y : Tensor R) :
    loweredChange q π H Y = loweredChange q π H 0 + both q Y := by
  rw [loweredChange,loweredChange,zero_act,zero_add,act_add,both_act]
  abel

theorem energy_split (T Y : Tensor R) :
    (G.energyJet w p T Y 0 0).2 =
      (G.energyJet w p T 0 0 0).2 + pair Y (both G.q (G.velocity w p)) := by
  rw [Metric.energy_expansion,Metric.energy_expansion]
  simp only [Metric.first,Metric.localPart,Metric.dK,Metric.velocity,
    lowered_split G.q w.P _ Y,zero_pair,pair_zero,pair_add,both_mul,both_sub,
    G.lower_inverse,pair_mul,pair_sub,pair_both G.q w.P Y G.sq,pair_comm G.q Y]
  ring

theorem normal_split (N : R) (A Y : Tensor R) :
    avg (N * (G.energyJet w p (both G.b A) Y 0 0).2) =
      normalPart G w p N A + avg (pair Y (normalVelocity G w p N)) := by
  rw [energy_split,mul_add,map_add,normalPart,normalVelocity,both_mul,pair_mul]

theorem shift_split (X : Vec R) (A Y : Tensor R) :
    avg (G.shiftJet w X A Y 0 0).2 =
      avg (pair Y (lie chart X G.q)) - avg (pair (ADM.momentumRate chart X w.P) A) := by
  have h := G.shift_variation w integral X A Y 0 0
  simpa only [integral,zero_mul,add_zero,mul_zero,sub_zero,map_sub] using h

/-- The two mixed terms arise from the same jet as in the ADM bracket. -/
theorem mixed (hf : w.φ = 0) (hr : w.ρ = 0) (N : R) (U : Vec R) :
    G.mixedBracket w p U integral N =
      normalPart G w p N (lie chart U G.q) +
        avg (pair (ADM.momentumRate chart U w.P) (normalVelocity G w p N)) := by
  have hf' : chart.dir U w.φ = 0 := by simp [hf,Electric.Chart.dir]
  have hr' : densityRate chart U w.ρ = 0 := by simp [hr,densityRate,Electric.Chart.dir]
  simpa only [Metric.mixedBracket,hf',hr',Metric.shiftT,integral] using
    normal_split G w p N (lie chart U G.q) (ADM.momentumRate chart U w.P)

theorem normal_normal (hr : w.ρ = 0) (N M : R) :
    G.canonicalBracket w p integral N M =
      normalPart G w p N (normalVelocity G w p M) -
        normalPart G w p M (normalVelocity G w p N) := by
  have hs : G.speed w p = 0 := by rw [Metric.speed,hr,mul_zero]
  simp only [Metric.canonicalBracket,Metric.along,hs,mul_zero,integral,map_sub,normalPart,
    normalVelocity,both_cancel _ _ G.inverse]

theorem shift_shift (hf : w.φ = 0) (hr : w.ρ = 0) (X U : Vec R) :
    G.shiftBracket w integral X U =
      avg (pair (ADM.momentumRate chart U w.P) (lie chart X G.q)) -
        avg (pair (ADM.momentumRate chart X w.P) (lie chart U G.q)) := by
  have hf' : chart.dir U w.φ = 0 := by simp [hf,Electric.Chart.dir]
  have hr' : densityRate chart U w.ρ = 0 := by simp [hr,densityRate,Electric.Chart.dir]
  rw [Metric.shiftBracket,hf',hr']
  exact shift_split G w X _ _

theorem rate_parts (c : ℝ) (z : Q) (P : Tensor R) (hp : Sym P)
    (N : R) (X : Vec R) {A : Tensor R} (ha : Sym A) :
    let W := initial z c P hp
    let b := minimal (3*c^2/16)
    avg (pair (momentumRate c z P hp N X) A) =
      -normalPart (g z) W b N A + avg (pair (ADM.momentumRate chart X W.P) A) -
        avg (pair (correction c z (motion z N X W.P)) A) := by
  dsimp only
  rw [momentumRate_pair,density_rate c z P hp N X ha]
  rw [map_add,normal_split,shift_split,correction_sym c z (motion z N X (initial z c P hp).P) A,
    motion_eq z N X (initial z c P hp) (3*c^2/16),pair_add,map_add,normalVelocity]
  ring

#print axioms energy_split
#print axioms mixed
#print axioms normal_normal
#print axioms shift_shift
#print axioms rate_parts
end Force
end ADM.Quantum.TorusModuli.Hamilton
