import SliceWeylBoundedPair

/-! # Arbitrary finite products of independently translated bounded probes -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bounded
open Filter Set
open WaveSharp
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {N n : ℕ} {a b : Mode → ℂ} {x : Core}

variable {ι : Type} (f : ι → Mode → ℂ) (hf : ∀ i, Summable (fun k => ‖f i k‖^2))
  (hz : ∀ i d, f i (0,d) = 0)

theorem word_below (L : List ι) (hx : Below n x) :
    Below (n+L.length) ((L.map (fun i => radiation (f i) (hf i) (hz i))).prod x) := by
  induction L with
  | nil => simpa only [List.map_nil,List.prod_nil,Module.End.one_apply,
      List.length_nil,Nat.add_zero] using hx
  | cons i L ih =>
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply,List.length_cons,← Nat.add_assoc]
    exact radiation_below (hf i) (hz i) ih

theorem word_exact (L : List ι) (hx : Below n x) (hn : n+L.length ≤ N) :
    (L.map (fun i => B N (f i) (hf i) (hz i))).prod (embed x) =
      embed ((L.map (fun i => radiation (f i) (hf i) (hz i))).prod x) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.length_cons,← Nat.add_assoc] at hn
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ContinuousLinearMap.mul_apply,
      ih (by omega),B_exact (hf i) (hz i) (word_below f hf hz L hx) hn]
    rfl

/-- Different letters may carry different shifts. Only word length
and the input occupation cap enter the exactness threshold. -/
theorem shifted_word_exact (τ : ι → ℝ) (L : List ι) (hx : Below n x) (hn : n+L.length ≤ N) :
    (L.map (fun i => flow (-τ i) * B N (f i) (hf i) (hz i) * flow (τ i))).prod (embed x) =
      embed ((L.map (fun i => radiation (shift (τ i) 0 (f i)) (shift_sum _ _ (hf i))
        (fun d => by rw [shift,hz i,mul_zero]))).prod x) := by
  simp only [B_shift]
  exact word_exact (fun i => shift (τ i) 0 (f i)) (fun i => shift_sum _ _ (hf i))
    (fun i d => by
      change shift (τ i) 0 (f i) (0,d) = 0
      rw [shift,hz i,mul_zero]) L hx hn

/-- For any fixed core input the cutoff here is uniform in the letters and
their translation parameters, even when the momentum support is infinite. -/
theorem all_short_words (x : Core) (l : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (ι : Type) (f : ι → Mode → ℂ)
      (hf : ∀ i, Summable (fun k => ‖f i k‖^2)) (hz : ∀ i d, f i (0,d) = 0)
      (τ : ι → ℝ) (L : List ι), L.length ≤ l →
    (L.map (fun i => flow (-τ i) * B N (f i) (hf i) (hz i) * flow (τ i))).prod (embed x) =
      embed ((L.map (fun i => radiation (shift (τ i) 0 (f i)) (shift_sum _ _ (hf i))
        (fun d => by rw [shift,hz i,mul_zero]))).prod x) := by
  obtain ⟨n,hx⟩ := has_cap x
  filter_upwards [eventually_ge_atTop (n+l)] with N hn ι f hf hz τ L hl
  exact shifted_word_exact f hf hz τ L hx ((Nat.add_le_add_left hl n).trans hn)

#print axioms word_below
#print axioms word_exact
#print axioms shifted_word_exact
#print axioms all_short_words
end ADM.Slice.Tidal.Fock.Bounded
