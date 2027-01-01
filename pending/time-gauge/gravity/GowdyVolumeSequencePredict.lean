import GowdyVolumeSequenceLimit

/-! # Logical implications and exclusions of limiting clock histories -/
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

theorem matches_of_compact (hu : ∀ I, IsCompact I → TracksOn A v s d I)
    (hv : ∀ n, ‖v n‖ = 1) : Matches A v s d :=
  matches_of_tracking (fun b => (hu {b} isCompact_singleton).at_time (mem_singleton b)) hv

theorem Matches.impossible (h : Matches A v s d) {es : List Test}
    (he : accept d es = ∅) (g : Weyl.H) :
    Tendsto (fun n => ‖run (A n) es (encode (s n) (v n) g)‖) atTop (𝓝 0) := by
  have hz : event (accepted d es) g = 0 := by
    have hh := accepted d es
    change event hh g = 0
    revert hh
    rw [he]
    exact fun _ => event_empty g
  have he' (n) : encode (s n) (v n) (event (accepted d es) g) = 0 := by
    rw [← norm_eq_zero,encode_norm,hz,norm_zero,zero_mul]
  simpa only [he',sub_zero] using h.sequence es g

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem run_append (T : Model F) (l r : List Test) (x : Kin F) :
    run T (l ++ r) x = run T r (run T l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih => exact ih _

theorem Matches.predicted (h : Matches A v s d) (es : List Test) (g : Weyl.H) {b c : ℝ}
    (hne : ∀ q ∈ accept d es, c < q + (d b + 3/4*b)) :
    Tendsto (fun n => ‖passed (A n) c b (run (A n) es (encode (s n) (v n) g)) -
      run (A n) es (encode (s n) (v n) g)‖) atTop (𝓝 0) := by
  have hh : accept d (es ++ [above b c]) = accept d es := by
    ext q
    simp only [accept_iff,List.forall_mem_append,List.forall_mem_singleton]
    exact and_iff_left_of_imp fun hq => hne q ((accept_iff d es q).mpr hq)
  have ht := h.same hh g
  simp only [run_append] at ht
  exact ht

#print axioms matches_of_compact
#print axioms Matches.impossible
#print axioms run_append
#print axioms Matches.predicted

end ADM.Gowdy.VolumeSequence
