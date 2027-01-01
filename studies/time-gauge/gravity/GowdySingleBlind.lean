import GowdySingleSupported

/-! # A detector that handles the full compact prior including its diagonal

A forbidden set is a closed set of true and reported pairs, containing
no indistinguishable pair from the calibration set. The same finite input
and detector work for every such test. This includes consistency across
arbitrarily short intervals without pretending to read a common endpoint.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set
open Endpoints.Tomography (logs logs_continuous)
open scoped Classical

def Reader.penalty (T : Reader) (x : fixed) (z : Point) (D : Set (Point × Point)) :=
  T.device.mass (evolve z.1 z.2 x)
    (Finset.univ.filter (fun j => (z,restore (T.table j)) ∈ D))

theorem Reader.penalty_nearby (T : Reader) (x y : fixed) (z : Point)
    (D : Set (Point × Point)) :
    T.penalty x z D ≤ 2 * T.penalty y z D + 2 * ‖x-y‖^2 := by
  have h := T.device.nearby (evolve z.1 z.2 x) (evolve z.1 z.2 y)
    (Finset.univ.filter (fun j => (z,restore (T.table j)) ∈ D))
  rw [←map_sub,LinearIsometryEquiv.norm_map] at h
  exact h

def Faithful (K : Set Point) (x : ℝ → fixed) (T : ℝ → Reader) : Prop :=
  ∀ D : Set (Point × Point), Forbidden K D →
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      ∀ z ∈ K, (T r).penalty (x r) z D ≤ C / Real.sqrt r

theorem Design.faithful {K : Set Point} (d : Design K) (hK : IsCompact K) :
    Faithful K (prepared d.sites) (d.reader hK) := by
  intro D hD
  obtain ⟨C,hC,h⟩ := d.event_rate hK hD
  refine ⟨C,hC,fun r hr z hz => ?_⟩
  simpa only [Reader.penalty,reader,table,restore_logs,error,output,Code.bad]
    using h r hr z hz

theorem Faithful.truncate {S : Finset ℕ} {K : Set Point} {T : ℝ → Reader}
    (h : Faithful K (prepared S) T) : Faithful K (finiteInput S) T := by
  intro D hd
  obtain ⟨C,hp,hb⟩ := h D hd
  refine ⟨2*C+32*S.card,by positivity,fun r hr z hz => ?_⟩
  refine ((T r).penalty_nearby _ (prepared S r) z D).trans ?_
  have hp' := zero_lt_one.trans_le hr
  have hl : Real.sqrt r ≤ r^2 := by
    nlinarith only [hr,Real.sq_sqrt hp'.le,sq_nonneg (Real.sqrt r-1),sq_nonneg (r-1)]
  have hc : ‖finiteInput S r - prepared S r‖^2 ≤ 16*S.card/Real.sqrt r :=
    (finiteInput_error S hr).trans (div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr hp') hl)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hb r hr z hz) (by norm_num))
    (mul_le_mul_of_nonneg_left hc (by norm_num))).trans (le_of_eq ?_)
  ring

/-- The outcome always names a candidate in the calibration set, when there is one. -/
def Within (K : Set Point) (T : ℝ → Reader) : Prop :=
  K.Nonempty → ∀ (r : ℝ) (j : (T r).Outcome), restore ((T r).table j) ∈ K

theorem Design.within_calibration {K : Set Point} (d : Design K) (hK : IsCompact K) :
    Within K (d.reader hK) := by
  rintro ⟨z,hz⟩ r j
  change restore (logs (d.code.decode hK _ j)) ∈ K
  rw [restore_logs]
  exact (d.code.decode_fit hK hz _ j).1

theorem all_compact {K : Set Point} (hK : IsCompact K) :
    ∃ (S : Finset ℕ) (T : ℝ → Reader), 0 ∈ S ∧ Within K T ∧
      Faithful K (prepared S) T ∧ Faithful K (finiteInput S) T ∧
      ∀ r, Nonempty (Supported S (T r).device) := by
  obtain ⟨d⟩ := design hK
  exact ⟨d.sites,d.reader hK,d.first,d.within_calibration hK,d.faithful hK,(d.faithful hK).truncate,
    fun r => ⟨d.reader_support hK r⟩⟩

#print axioms Design.faithful
#print axioms all_compact

end ADM.Gowdy.Single
