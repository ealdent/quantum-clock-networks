import Frontiers.path_capacity.extensions.QubitCompression

/-! A lower bound on the mean entropy of the individual signals has
the same sharp answer, after matching the entropy of the optimal pair.
It need not impose any restriction on an individual signal. -/
namespace PathQubit
open Real SignalRead SignalInfo PathCode Finset
open scoped ComplexOrder
noncomputable section
variable {L w s : ℝ} {n : ℕ}

def sourceEntropy (R : Ensemble n (Fin 2)) (p : Fin n → ℝ) :=
  ∑ i, p i * vNEntropy (R.ps i).isHermitian

theorem noise_level (h : s ∈ Set.Icc (0:ℝ) (log 2)) :
    ∃ w ∈ Set.Icc (0:ℝ) 1, ent (w^2) = s := by
  have c : Continuous curve := ent_cont.comp (continuous_id.pow 2)
  have a : curve 0 = 0 := by simp [curve,ent_zero]
  have b : curve 1 = log 2 := by simp [curve,ent,rad,binEntropy_two_inv]
  have e : s ∈ Set.Icc (curve 0) (curve 1) := by rw [a,b];exact h
  obtain ⟨w,t,k⟩ := intermediate_value_Icc zero_le_one c.continuousOn e
  exact ⟨w,t,k⟩

theorem at_least (R : Ensemble n (Fin 2)) {p : Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (v : ∀ i, s ≤ vNEntropy (R.ps i).isHermitian) :
    s ≤ sourceEntropy R p := by
  calc
    s = ∑ i, p i*s := by rw [← Finset.sum_mul,sp,one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (v i) (hp i).le

theorem entropy_ceiling (R : Ensemble (n+1) (Fin 2)) {p : Fin (n+1) → ℝ}
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (l : cost R ≤ L)
    (hw : 0 ≤ w) (m : ent (w^2) ≤ sourceEntropy R p) :
    R.chi hp ≤ noisyInfo w L := by
  rcases le_total w (averageHeight R p) with k|k
  · exact noise_ceiling R hp sp l hw k
  have a := each R hp sp fun i => (height_range (R.ps i) (R.tr i)).1
  have z := height_range (R.mix_pos hp) (trace_mix R sp)
  have v : height (R.mix p)^2 ≤ 1 := by nlinarith [z.1,z.2]
  rw [Ensemble.chi,state_entropy (R.mix_pos hp) (trace_mix R sp),noisyInfo]
  apply sub_le_sub _ m
  apply ent_strict.monotoneOn ⟨sq_nonneg _,v⟩
    ⟨le_min zero_le_one (add_nonneg (square_range _).1 (sq_nonneg _)),min_le_left _ _⟩
  exact le_min v (by linarith [spread R hp sp,floor R hp sp l,pow_le_pow_left₀ a k 2])

theorem entropy_optimum (a : 0 ≤ L) (b : s ∈ Set.Icc (0:ℝ) (log 2)) :
    ∃ w ∈ Set.Icc (0:ℝ) 1, ent (w^2) = s ∧
    ∃ T : Ensemble 2 (Fin 2), (∀ i, vNEntropy (T.ps i).isHermitian = s) ∧
      sourceEntropy T fair = s ∧ cost T ≤ L ∧ T.chi fair_pos = noisyInfo w L ∧
      ∀ (m : ℕ) (A : Ensemble (m+1) (Fin 2)) (q : Fin (m+1) → ℝ) (h : ∀ i, 0 < q i),
        (∑ i, q i) = 1 → cost A ≤ L → s ≤ sourceEntropy A q → A.chi h ≤ T.chi fair_pos := by
  obtain ⟨w,hw,e⟩ := noise_level b
  obtain ⟨T,d,_,_,t,k,_⟩ := noise_optimum a hw
  have u (i : Fin 2) : vNEntropy (T.ps i).isHermitian = s := by
    rw [state_entropy (T.ps i) (T.tr i),d,e]
  refine ⟨w,hw,e,T,u,?_,t,k,?_⟩
  · simp only [sourceEntropy,u,← Finset.sum_mul,fair_one,one_mul]
  · intro m A q h r l z
    exact (entropy_ceiling A h r l hw.1 (e.le.trans z)).trans k.ge

end
end PathQubit
