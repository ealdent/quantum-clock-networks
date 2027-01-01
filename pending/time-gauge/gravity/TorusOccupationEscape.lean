import TorusOccupation

/-! # A neutral family separating fixed-mode and total occupation bounds -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Occupation
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000
open LatticeCharge (Site)

namespace Escape

private theorem ket_support (μ ν : AllOcc) (hm : momentum μ = 0) (hn : (ket μ hm).val ν ≠ 0) :
    ν = μ := by
  by_contra h
  apply hn
  change basis AllMode μ ν = 0
  rw [← basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg h]

/-- The wave vector has positive components n+1, with a fixed polarization. -/
def site (n : ℕ) : Site :=
  (⟨fun _ => (n : ℤ)+1, Or.inl (by dsimp; omega)⟩,0)

def pairs (n : ℕ) : AllOcc :=
  n • (.inr (site n,true) ::ₘ .inr (site n,false) ::ₘ (0 : AllOcc))

theorem neutral_pairs (n : ℕ) : momentum (pairs n) = 0 := by
  funext j
  simp [momentum,pairs,Multiset.map_nsmul,Multiset.sum_nsmul,component]

theorem miss (i : AllMode) : ∀ᶠ n in atTop, i ∉ pairs n := by
  rcases i with a | ⟨s,b⟩
  · exact Eventually.of_forall fun _ => by simp [pairs,Multiset.mem_nsmul]
  filter_upwards [eventually_gt_atTop (s.1.val 0).natAbs] with n hn
  have hs : s ≠ site n := by
    intro h
    rw [h] at hn
    change (↑n + 1 : ℤ).natAbs < n at hn
    omega
  simp [pairs,Multiset.mem_nsmul,hs]

/-- Both signs occur with the same multiplicity ⌊1/h⌋ at one moving site. -/
def state (h : ℝ) := ket (pairs (Packet.rounds 1 h)) (neutral_pairs _)

theorem localized : Packet.Localized (0 : Packet.Labels) state := by
  refine localized_of_eventually_mode_bound (N:=fun _ _ => 0) (fun _ _ => ket_unit _ _)
    (fun i => ?_) (fun _ => by simp)
  filter_upwards [(Packet.rounds_tend (q:=1) (by decide)).eventually (miss i)] with h hi
  intro s
  apply le_of_eq
  refine Finset.sum_eq_zero fun μ _ => ?_
  by_cases hμ : (state h).val μ = 0
  · simp [hμ]
  rw [ket_support _ μ (neutral_pairs (Packet.rounds 1 h)) hμ,
    Multiset.count_eq_zero_of_notMem hi,Nat.cast_zero,zero_mul]

theorem actual_mean (h : ℝ) :
    HasSum (fun μ : AllOcc => (μ.card : ℝ) * ‖(state h).val μ‖^2)
      (2 * (Packet.rounds 1 h : ℝ)) := by
  refine (hasSum_ite_eq (pairs (Packet.rounds 1 h)) (2 * (Packet.rounds 1 h : ℝ))).congr_fun
    fun μ => ?_
  change (μ.card : ℝ) * ‖basis AllMode (pairs (Packet.rounds 1 h)) μ‖^2 = _
  rw [← basis_left,orthonormal_iff_ite.mp (basis AllMode).orthonormal]
  by_cases hμ : μ = pairs (Packet.rounds 1 h)
  · subst μ
    simp [pairs,Multiset.card_nsmul,mul_comm]
  simp [hμ]

theorem scaled_total_stays_large :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 1 ≤ h * (2 * (Packet.rounds 1 h : ℝ)) := by
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with h hh
  have hh' : 0 < h := hh.1
  have hi : h⁻¹ < (Packet.rounds 1 h : ℝ) + 1 := by
    simpa [Packet.rounds] using Nat.lt_floor_add_one h⁻¹
  have ht := mul_lt_mul_of_pos_left hi hh'
  rw [mul_inv_cancel₀ hh'.ne'] at ht
  linarith [hh.2]

/-- No total occupation upper bound for these same states is subcritical. -/
theorem no_subcritical_total_bound {M : ℝ → ℝ}
    (hb : ∀ h > 0, TotalBound (state h).val (M h)) :
    ¬ Tendsto (fun h => h * M h) (𝓝[>] 0) (𝓝 0) := by
  intro hl
  have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hm,hs⟩ := (hp.and
    (scaled_total_stays_large.and (hl.eventually (gt_mem_nhds zero_lt_one)))).exists
  have he : 2 * (Packet.rounds 1 h : ℝ) ≤ M h :=
    le_of_tendsto' (actual_mean h) (hb h hh)
  exact (not_lt.mpr (hm.trans (mul_le_mul_of_nonneg_left he hh.le))) hs

#print axioms localized
#print axioms actual_mean
#print axioms no_subcritical_total_bound

end Escape
end ADM.Quantum.AntiWick.Infinite.Occupation
