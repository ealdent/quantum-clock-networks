import TorusShellAlmostSure

/-! # Application to canonical data solving the actual vacuum constraints on the atlas -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


open TorusAtlas (Coord Ball State Atlas)
open Packet.Chart (canonical rawQ_canonical rawP_canonical balanced_iff)

def Decay (x : Coord) := Tendsto (fun j => x.2 j) cofinite (𝓝 0)

theorem Decay.squared {x : Coord} (hx : Decay x) :
    Tendsto (fun i => sqLength ((slots x).2 i)) cofinite (𝓝 0) := by
  have h (j : Fin 2) := Tendsto.comp hx (idx_inj j).tendsto_cofinite
  have ht := ((h 0).pow 2).add ((h 1).pow 2)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at ht
  exact ht

theorem canonical_bound (x : Coord) (i : Site) :
    sqLength ((slots x).2 i) ≤ 2 * ‖x‖^2 := by
  have h (j : Fin 2) : (x.2 (idx i j))^2 ≤ ‖x‖^2 := by
    have he := (x.2.norm_coe_le_norm (idx i j)).trans (norm_snd_le x)
    rw [Real.norm_eq_abs] at he
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [two_mul]
  exact add_le_add (h 0) (h 1)

theorem canonical_fades {x p : Coord} (hx : Decay x) (hp : Decay p) :
    FadesAt b ρ (canonical b ρ x p) := by
  unfold FadesAt
  simp only [rawQ_canonical,rawP_canonical]
  constructor
  · refine ⟨2 * (‖x‖ + ‖p‖ + 1),by positivity,fun _ _ i => ?_⟩
    have he : ‖x‖ ≤ ‖x‖ + ‖p‖ + 1 := by linarith [norm_nonneg p]
    have hf : ‖p‖ ≤ ‖x‖ + ‖p‖ + 1 := by linarith [norm_nonneg x]
    exact ⟨(canonical_bound x i).trans (by
      nlinarith [pow_le_pow_left₀ (norm_nonneg x) he 2,sq_nonneg ‖x‖]),
      (canonical_bound p i).trans (by
      nlinarith [pow_le_pow_left₀ (norm_nonneg p) hf 2,sq_nonneg ‖p‖])⟩
  intro A hA
  have hs := eventually_cofinite.mp
    ((hx.squared.eventually (gt_mem_nhds (pow_pos hA 2))).and
      (hp.squared.eventually (gt_mem_nhds (pow_pos hA 2))))
  refine ⟨hs.toFinset,fun _ _ i hi => ?_⟩
  obtain ⟨hu,hv⟩ := not_not.mp (mt (hs.mem_toFinset).mpr hi)
  exact ⟨hu.le,hv.le⟩

variable {s c : ℝ} {d : TorusAtlas.State} (u : Atlas s c)

/-- The chart datum is on the full vacuum constraint surface. A single
initialized neutral family has the optimal set of tracking sections. -/
theorem canonical_iff (hd : Ball s u.t d) (hv : LatticeExact.Vacuum c (u.z d) (u.W d))
    (hx : Decay d.2.1) (hp : Decay d.2.2) :
    ∃ ψ : ℝ → ↥neutral,
      Packet.Initialized (canonical b ρ d.2.1 d.2.2) ψ ∧
      ∀ J : ℝ → Finset Site,
        Tracks (fun _ => b) (fun _ => ρ) ψ J
          (fun _ => slots d.2.1) (fun _ => slots d.2.2) ↔ Criterion (fun _ => b) J := by
  have h := calibrated_iff b ρ ((balanced_iff b ρ u hd).mpr hv) (canonical_fades b ρ hx hp)
  simpa only [TracksAt,rawQ_canonical,rawP_canonical] using h

#print axioms canonical_iff

end ADM.Quantum.AntiWick.Infinite.Shell
