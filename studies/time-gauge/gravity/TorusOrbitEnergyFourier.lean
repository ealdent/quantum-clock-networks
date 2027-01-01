import TorusOrbitEnergyDynamics

/-! # Every fixed weighted Fourier seminorm of the dyadic defect -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a}
  {m n k : ℕ} {f g h : ChartState → R}


open TorusAtlas.Smooth (Control twice readout_bound control_next)
open TorusAtlas.Project (readout frame_wave)
variable {A : ChartState → Tensor R}

theorem uniform_fourier (h : ∀ i j, JetBound s a m (fun d => A d i j)) (n : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ d ∈ domain s a, Control n (B*radiusTT d^m) (A d) := by
  induction n generalizing A with
  | zero =>
    choose C hC hB using fun i j => (h i j).of_cap
    refine ⟨∑ i, ∑ j, 2 * C i j, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by norm_num) (hC _ _),fun d hd i => ?_⟩
    rw [mul_zero,pow_zero,one_mul]
    refine (readout_bound (B:=fun l k => C l k * radiusTT d ^ m)
      (fun l k => hB l k d hd) i).trans_eq ?_
    simp only [Finset.sum_mul,mul_assoc]
  | succ n ih =>
    choose B hn hB using fun j =>
      ih (A:=fun d => twice j (A d)) (fun l k => ((h l k).d j).d j)
    refine ⟨∑ j, B j, Finset.sum_nonneg fun j _ => hn j, fun d hd => ?_⟩
    rw [Finset.sum_mul]
    exact control_next (fun j => hB j d hd)

theorem uniform_shear (h : ∀ i j, JetBound s a m (fun d => A d i j)) :
    ∃ B ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ g : Fin 5,
      |avg (pair (frame (shearUnit g)) (A d))| ≤ B * radiusTT d ^ m := by
  choose B hB hA using fun g : Fin 5 => (pair_jets
    (A:=fun _ => frame (shearUnit g)) (B:=A) (fun _ _ => JetBound.const _) h).of_cap
  refine ⟨∑ g, B g, Finset.sum_nonneg fun g _ => hB g,fun d hd g => ?_⟩
  have hh := cap_average _ (hA g d hd)
  rw [zero_add] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=B) (fun k _ => hB k) (Finset.mem_univ g))
    (pow_nonneg (radiusTT_nonneg _) _))

def modalRead (A : Tensor R) (b : Band) (k : Fin 2) :=
  avg (pair (frame (basisBand b k)) A)

theorem uniform_modal (h : ∀ i j, JetBound s a m (fun d => A d i j)) (n : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ b k,
      |modalRead (A d) b k| ≤ B * radiusTT d ^ m / bandFreq b ^ (2*n) := by
  obtain ⟨B,hB,hb⟩ := uniform_shear h
  obtain ⟨C,hC,hc⟩ := uniform_fourier h n
  refine ⟨B+C,add_nonneg hB hC,fun d hd b k => ?_⟩
  have hp := radiusTT_nonneg d
  cases b with
  | inl g =>
    rw [bandFreq,one_pow,div_one]
    by_cases hk : k = 0
    · simp only [modalRead,basisBand,if_pos hk]
      exact (hb d hd g).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC) (pow_nonneg hp _))
    simp only [modalRead,basisBand,if_neg hk,map_zero,zero_pair,map_zero,abs_zero]
    positivity
  | inr i =>
    rw [le_div_iff₀' (pow_pos (bandFreq_pos _) _)]
    have e : modalRead (A d) (.inr i) k = readout (A d) (idx i k) := by
      change avg (pair (frame (TorusAtlas.modeUnit (idx i k))) (A d)) = _
      rw [frame_wave]
      rfl
    rw [e]
    exact (hc d hd (idx i k)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hB) (pow_nonneg hp _))

#print axioms uniform_fourier
#print axioms uniform_shear
#print axioms uniform_modal
end ADM.Quantum.Osgood
