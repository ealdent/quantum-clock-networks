import TorusGravitonSequenceGentle

/-! # Repeated interrogations at an arbitrary finite sequence of signed times -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Sequence
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End)
open Sample (Hilbert signal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {v w x y : Hilbert} {M : End}
  {a b d δ ε t s h T : ℝ} {n : ℕ}

variable {K : ℝ → End} {U : ℝ → ℝ → Motion}


def floorProb (n : ℕ) := (1/20:ℝ)^n

theorem floorProb_pos (n : ℕ) : 0 < floorProb n := by unfold floorProb; positivity

theorem run_lower (M : End) (V : ℝ → Motion) (ts : Fin n → ℝ) (i : Word n) :
    floorProb n ≤ (run M V ts).ideal i := by
  rw [run_ideal]
  calc
    _ = ∏ _ : Fin n, (1/20:ℝ) := by simp [floorProb]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
      (fun j _ => coin_floor (ts j) (i j))

def margin (n : ℕ) (δ : ℝ) := min (δ/2) (min (floorProb n/4) (δ*floorProb n/8))

theorem margin_pos (n : ℕ) (hd : 0 < δ) : 0 < margin n δ := by
  have h := floorProb_pos n
  unfold margin
  positivity

theorem fixed {V : ℝ → Motion} {ts : Fin n → ℝ} (hx : ‖x‖ = 1) (hd : 0 < δ)
    (ha : 0 ≤ a) (hl : a ≤ margin n δ) (hp : (run M V ts).Close x a) :
    Gentle (run M V ts) x δ ∧
      ∀ i, floorProb n/2 ≤ (run M V ts).prob x i ∧
        ‖(run M V ts).post x i‖ = 1 ∧ ∀ (W : Motion) (B : End), ‖B‖ ≤ 1 →
          |Sample.ev (W ((run M V ts).post x i)) B - Sample.ev (W x) B| ≤ δ := by
  rw [margin,le_min_iff,le_min_iff] at hl
  refine ⟨hp.gentle ha hx (by linarith [hl.1]),fun i => ?_⟩
  have h₀ := hp.event ha hx {i}
  rw [Finset.sum_singleton,Finset.sum_singleton] at h₀
  have h₁ : floorProb n/2 ≤ (run M V ts).prob x i := by
    linarith [(abs_le.mp h₀).1,run_lower M V ts i,hl.2.1]
  have hi := lt_of_lt_of_le (half_pos (floorProb_pos n)) h₁
  refine ⟨h₁,Instrument.post_norm i hi,fun W B hb => ?_⟩
  rw [← ev_pullTest,← ev_pullTest]
  refine (hp.post_bound ha hx (pullTest_norm W hb) i hi).trans ((div_le_iff₀ hi).mpr ?_)
  linarith [mul_le_mul_of_nonneg_left h₁ hd.le,hl.2.2]

/-- At any fixed interrogation count even the individual conditional
states remain undisturbed, uniformly over records and intervention times. -/
theorem Tracks.fixed (p : Tracks T K U) (hx : ‖x‖ = 1) (n : ℕ) (hd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ts : Fin n → ℝ, (∀ i, |ts i| ≤ T) →
      Gentle (run (K h) (U h) ts) x δ ∧
        ∀ i, floorProb n/2 ≤ (run (K h) (U h) ts).prob x i ∧
          ‖(run (K h) (U h) ts).post x i‖ = 1 ∧ ∀ (W : Motion) (B : End), ‖B‖ ≤ 1 →
            |Sample.ev (W ((run (K h) (U h) ts).post x i)) B - Sample.ev (W x) B| ≤ δ := by
  have hp : 0 < margin n δ / (n+1) := div_pos (margin_pos n hd) (by positivity)
  filter_upwards [p.run_close hx hp] with h hh ts ht
  apply Sequence.fixed hx hd (mul_nonneg (Nat.cast_nonneg _) hp.le) _ (hh n ts ht)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  nlinarith [margin_pos n hd]

#print axioms Tracks.fixed

end ADM.Quantum.Osgood.Pair.Sequence
