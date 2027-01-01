import LatticeTTNorm

/-! Exact integrated spatial Einstein action on a closed slice.
The Palatini divergence evaluated on the connection itself removes
all second spatial derivatives before making a metric expansion. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

section
variable {S : Type} [CommRing S]

/-- The sign follows from the project's convention for `ricci`. -/
def contract (D : Tensor S) (U V : Connection S) : S :=
  ∑ k, pair D (act (U k) (slice V k) - trace U k • V k)

theorem contract_subtract {D : Tensor S} (hd : Sym D) (G : Connection S)
    (ht : ∀ k, Sym (G k)) [Algebra ℝ S] (C : Chart S) :
    pair D (ricci C G) = pair D (ricciChange C G G) + contract D G G := by
  rw [ricci, ricciChange, pair_sub, pair_sub, pair_sum, pair_sum, sub_add_eq_add_sub, contract,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have e := pair_transpose D (act (G k) (slice G k))
  rw [transpose_act, sym_transpose (ht k), sym_transpose hd] at e
  simp only [component, pair_sub, pair_add, e]
  abel
end

/-- Average per unit comoving coordinate cell. -/
def action (z : Q) : ℝ := avg ((g z).v * (g z).ric)

theorem gamma_gamma (z : Q) :
    action z = avg (contract (g z).dens (g z).G (g z).G) := by
  have h : Sym (g z).dens := fun i j => by
    simp only [Metric.dens, Pi.smul_apply, (g z).sb i j]
  have d : (g z).v * (g z).ric = pair (g z).dens (ricci chart (g z).G) := by
    rw [Metric.dens, pair_comm, pair_mul, pair_comm _ (g z).b, Metric.ric]
  have a : avg (pair (g z).dens (ricciChange chart (g z).G (g z).G)) = 0 := by
    have e := (g z).palatini_smeared integral 1 (g z).G
    simpa [dot,grad] using e
  rw [action, d, contract_subtract h _ (g z).torsion, map_add, a, zero_add]

#print axioms contract_subtract
#print axioms gamma_gamma
end ADM.Quantum.EinsteinVertex
