import GowdyVolumeSequenceOne

/-! # A joint law for finite histories of sharp, selective tests -/
noncomputable section
namespace ADM.Gowdy.VolumeSequence
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History VolumeProp VolumeFlow VolumeChannel VolumeCrossing
open Set MeasureTheory ArealWindow
open ArealFourier (tensor tensor_sub tensor_norm)
open scoped InnerProductSpace ENNReal
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
variable {A : ∀ n, Model (E n)} {v : ∀ n, E n} {s : ℕ → ℝ} {d : ℝ → ℝ}

theorem Matches.sequence (h : Matches A v s d) (es : List Test) (g : Weyl.H) :
    Tendsto (fun n => ‖run (A n) es (encode (s n) (v n) g) -
      encode (s n) (v n) (event (accepted d es) g)‖) atTop (𝓝 0) := by
  induction es generalizing g with
  | nil =>
    change Tendsto (fun n => ‖encode (s n) (v n) g -
      encode (s n) (v n) (event MeasurableSet.univ g)‖) _ _
    simp only [event_univ,sub_self,norm_zero]
    exact tendsto_const_nhds
  | cons e es ih =>
    have ht := (h.one e g).add (ih (event (measurable d e) g))
    rw [zero_add] at ht
    simp only [event_inter] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    rw [run]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (run_le _ es _ _) le_rfl)

theorem Matches.probability (h : Matches A v s d) (hv : ∀ n, ‖v n‖ = 1)
    (es : List Test) (g : Weyl.H) :
    Tendsto (fun n => ‖run (A n) es (encode (s n) (v n) g)‖^2) atTop
      (𝓝 (law g (accept d es)).toReal) := by
  rw [law_apply (accepted d es),ENNReal.toReal_ofReal (sq_nonneg _)]
  refine Tendsto.pow ?_ 2
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(h.sequence es g).eventually_lt_const hε] with n hn
  rw [Real.dist_eq]
  have he := (abs_norm_sub_norm_le _ _).trans_lt hn
  rwa [encode_norm,hv,mul_one] at he

theorem Matches.same (h : Matches A v s d) {l r : List Test}
    (hs : accept d l = accept d r) (g : Weyl.H) :
    Tendsto (fun n => ‖run (A n) l (encode (s n) (v n) g) -
      run (A n) r (encode (s n) (v n) g)‖) atTop (𝓝 0) := by
  have eq : event (accepted d l) g = event (accepted d r) g :=
    congrArg (fun t : {S : Set ℝ // MeasurableSet S} => event t.2 g)
      (show (⟨_,accepted d l⟩ : {S : Set ℝ // MeasurableSet S}) =
        ⟨_,accepted d r⟩ from Subtype.ext hs)
  have ht := (h.sequence l g).add (h.sequence r g)
  rw [zero_add,eq] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [norm_sub_rev (run (A n) r _)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem Matches.reorder (h : Matches A v s d) {l r : List Test}
    (he : ∀ e, e ∈ l ↔ e ∈ r) (g : Weyl.H) :
    Tendsto (fun n => ‖run (A n) l (encode (s n) (v n) g) -
      run (A n) r (encode (s n) (v n) g)‖) atTop (𝓝 0) := by
  apply h.same _ g
  ext q
  simp only [accept_iff,he]

#print axioms Matches.sequence
#print axioms Matches.probability
#print axioms Matches.same
#print axioms Matches.reorder

end ADM.Gowdy.VolumeSequence
