import SplitTraceWaveMetric

/-! # Factoring the two momentum powers from the actual kinetic density -/
noncomputable section
namespace ADM.Split.TraceWave
open SplitLimit TorusSpace Finset Filter SplitADM Repeat
open Dispersion (Nonalias cosMode oldSq newSq Second)
open FlatPair (pol)
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

open Dispersion (detQ)

def metric (U : ℝ) : Tensor ℝ := delta + U • pol

def kineticAt (U : ℝ) (M : Tensor ℝ) : ℝ :=
  (detQ U)^2 * (pair M (both (metric U) M) - (pair (metric U) M)^2/2)

theorem kineticAt_zero (M : Tensor ℝ) : kineticAt 0 M = energy M := by
  have he : pair (delta : Tensor ℝ) M = diag M := by simp [pair,delta,diag]
  simp [kineticAt,metric,detQ,delta_both,he,energy]

theorem kineticAt_continuous (M : Tensor ℝ) : Continuous (fun U => kineticAt U M) := by
  simp only [kineticAt,metric,detQ,pair,both,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

private theorem sub_read (z : Raw n) (x : Cell n) (e f : E) :
    read z x (.sub e f) = read z x e - read z x f := rfl

private theorem kinetic_eval {z : Raw n} {x : Cell n} {t U : ℝ} {M : Tensor ℝ}
    (hq : ∀ i j, read z x (q i j) = metric U i j)
    (hp : ∀ i j, read z x (p i j) = t * M i j)
    (hd : read z x deltaE = detQ U) :
    read z x kinetic = t^2 * kineticAt U M := by
  have he : read z x kinetic =
      detQ U * detQ U * (pair (t • M) (both (metric U) (t • M)) -
        (1/2) * (pair (metric U) (t • M) * pair (metric U) (t • M))) := by
    simp only [kinetic,pairE,loweredE,read_mul,read_total,sub_read,read_half,hq,hp,hd,pair,both,
      Pi.smul_apply,smul_eq_mul]
  rw [he,both_mul,pair_mul,pair_comm (t • M),pair_mul,pair_comm _ M,pair_mul,kineticAt]
  ring

private theorem pol_sym (i j : I) : pol i j = pol j i := by simp only [pol,and_comm]

theorem line_momentum (u v : Cell n → ℝ) {P : Tensor ℝ} (hP : Sym P) (x : Cell n) (t : ℝ)
    (i j : I) :
    read (line (diagStep n) (withMomentum u v P) t) x (p i j) =
      t * ((v x/2) • pol + P) i j := by
  simp only [read_p,momentumAt,line,diagStep,withMomentum,Dispersion.direction,↓reduceIte,
    pol_sym j i,hP j i,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem line_kinetic (u v : Cell n → ℝ) {P : Tensor ℝ} (hP : Sym P) (x : Cell n) (t : ℝ) :
    read (line (diagStep n) (withMomentum u v P) t) x kinetic =
      t^2 * kineticAt (t * u x) ((v x/2) • pol + P) := by
  have hq (i j : I) : read (line (diagStep n) (withMomentum u v P) t) x (q i j) =
      metric (t * u x) i j :=
    ((same_line u v P t).metric x i j).trans (Dispersion.line_metric u v x t i j)
  refine kinetic_eval hq (line_momentum u v hP x t) ?_
  simp +decide [deltaE,read_mul,read_add,sub_read,hq,metric,pol,delta,detQ]
  ring

#print axioms metric
#print axioms kineticAt
#print axioms kineticAt_zero
#print axioms kineticAt_continuous
#print axioms line_momentum
#print axioms line_kinetic
end ADM.Split.TraceWave
