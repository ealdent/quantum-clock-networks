import TorusCanonicalEndpointVacuum

/-! The same remote vacuum letters work uniformly on the chart away
from the diagonal. No unbounded operator occurs in these tests. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open Pair (gain waveAngle)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Singular (clear quiet vacancy Vacates)
open Pair (left right wedge)
variable {s c t : ℝ} {A S : Finset Site} {i : Site} {μ : AllOcc}
  {x y : Space} {U : Motion} {n : ℕ}

open AntiWick.Infinite (vacuum vacuum_unit)
variable {v : ↥neutral}

open Real (sinh cos sin exp)
open Pair.Escape (high high_injective)
open Action (transferA transferB alpha beta)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
variable {r k a δ : ℝ} {u : Atlas s c}

variable {ε : ℝ} {K : Set ↥neutral}

def localTest (n : ℕ) : ↥instruments :=
  ⟨clear (band n),mem_instruments.mpr
    ⟨_,Singular.clear_supported _,by rw [Singular.clear_sa]; exact Singular.clear_supported _⟩⟩

def probe (n : ℕ) : ↥completed := includeOp (localTest n)

theorem probe_val (n : ℕ) : (probe n).val = clear (band n) := rfl

theorem probe_norm (n : ℕ) : ‖probe n‖ = 1 := Singular.clear_norm _

theorem probe_read (w : Window u a) (p q : Reading a) (n : ℕ) :
    (closedDynamics w p q (probe n)).val =
      transport s c (band n) p q (clear (band n)) := by
  rw [probe,closedDynamics_include,includeOp_val]
  exact dynamics_apply w _ _ (localTest n) (Singular.clear_supported _)

theorem small (w : Window u a) (hd : 0 < δ) (x : ↥neutral) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r t : ℝ, |r| ≤ a → |t| ≤ a → δ ≤ |t-r| →
      ‖transport s c (band n) r t (clear (band n)) x‖ < ε := by
  obtain ⟨η,hη,hx⟩ := vacates.transfer x he
  filter_upwards [hx,vacuum_price s u.branch a hd,
    (decay_zero hd).eventually (gt_mem_nhds (sq_pos_of_pos hη))] with n hn hv hη' r t hr ht hgap
  refine hn _ (transport_supported w hr ht (Singular.clear_supported _))
    (by rw [transport_norm,Singular.clear_norm]) (lt_of_pow_lt_pow_left₀ 2 hη.le ?_)
  exact (hv r t hr ht hgap _ (Finset.Subset.refl _)).trans_lt hη'

theorem compact_small (w : Window u a) (hd : 0 < δ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ∀ r t : ℝ, |r| ≤ a → |t| ≤ a → δ ≤ |t-r| →
      ‖transport s c (band n) r t (clear (band n)) x‖ < ε := by
  obtain ⟨D,_,hD,hcov⟩ := hK.finite_cover_balls (half_pos he)
  filter_upwards [(eventually_all_finite hD).mpr (fun x _ => small w hd x (half_pos he))]
    with n hn x hx r t hr ht hgap
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov hx)
  let P := transport s c (band n) r t (clear (band n))
  have h₁ : ‖P x - P y‖ < ε/2 := by
    rw [←map_sub]
    refine (P.le_opNorm _).trans_lt ?_
    rw [show ‖P‖ = 1 from (transport_norm ..).trans (Singular.clear_norm _),one_mul,←dist_eq_norm]
    exact hxy
  exact (norm_le_norm_sub_add _ (P y)).trans_lt
    ((add_lt_add h₁ (hn y hy r t hr ht hgap)).trans_eq (add_halves _))

theorem uniform (w : Window u a) (hd : 0 < δ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ∀ p q : Reading a, δ ≤ |q.val-p.val| →
      ‖(closedDynamics w p q (probe n)).val x‖ < ε := by
  filter_upwards [compact_small w hd hK he] with n hn x hx p q hgap
  rw [probe_read]
  exact hn x hx p q p.property q.property hgap

theorem strong (w : Window u a) {p q : Reading a} (hne : p ≠ q) (x : ↥neutral) :
    Tendsto (fun n => (closedDynamics w p q (probe n)).val x) atTop (𝓝 0) := by
  have h : 0 < |q.val - p.val| := abs_pos.mpr (sub_ne_zero.mpr (mt Subtype.ext (Ne.symm hne)))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [uniform w h (isCompact_singleton (x:=x)) he] with n hn
  rw [dist_zero_right]
  exact hn x rfl p q le_rfl

#print axioms probe_read
#print axioms compact_small
#print axioms uniform
#print axioms strong

end ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint
