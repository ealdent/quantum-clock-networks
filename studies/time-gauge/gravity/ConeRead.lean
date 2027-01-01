import ConeReadProduct
import ConeSignRay

/-! # Uniform finite reading of the log-volume clock

The cuts, sample budget and rational table are chosen before the
unknown volume. Probabilities are under the actual product of the
normalized conditional shape laws at that volume. -/
noncomputable section
namespace ADM.Cone.Volume.Read
open KG MeasureTheory Set
set_option maxHeartbeats 950000

def success (T : Test) {N : ℕ} (D : T.Counts N → ℚ) (δ V : ℝ) : Set (Fin N → ℝ) :=
  {ω | |Real.log V - (D (T.observe (draws N) ω):ℝ)| < δ}

def Readable (Ψ : Field) (K : Set ℝ) (δ ρ : ℝ) : Prop :=
  ∃ T : Test, T.Resolves Ψ K (δ/2) ∧ ∃ n : ℕ, 0 < n ∧
    ∀ N : ℕ, n ≤ N → T.risk N ≤ ρ ∧ ∃ D : T.Counts N → ℚ, Test.Accurate Ψ K δ D ∧
      ∀ V ∈ K, IsProbabilityMeasure (repetitions (slice Ψ V) N) ∧
        MeasurableSet (success T D δ V) ∧
        1 - ρ ≤ (repetitions (slice Ψ V) N).real (success T D δ V)

variable {g : ℝ → ℂ} {Ψ : Field} {v κ q δ ρ : ℝ} {K : Set ℝ}

theorem uniform_reading (hv : 0 < v) (hq : 0 ≤ q)
    (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) (hne : g ≠ 0)
    (hpos : Sign.Positive g) (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ)
    (hK : IsCompact K) (hk : K ⊆ Ioi 0) (hd : 0 < δ) (hr : 0 < ρ) :
    Readable Ψ K δ ρ := by
  obtain ⟨T,ht⟩ := finite_test hv hq hg sg hne hpos hp hi hK hk (half_pos hd)
  obtain ⟨n,hn,hrisk⟩ := T.sample_size hr
  refine ⟨T,ht,n,hn,fun N hN => ?_⟩
  obtain ⟨D,ha⟩ := ht.table hd N
  refine ⟨hrisk N hN,D,ha,fun V hV => ?_⟩
  obtain ⟨hp',hs⟩ := physical_sampling hv hg sg hne hp hi (hk hV) T N
  letI := hp'
  obtain ⟨hm,hle⟩ := ha.reliable hV hs (hn.trans_le hN)
  exact ⟨hp',hm,(sub_le_sub_left (hrisk N hN) 1).trans hle⟩

theorem interval_reading (hv : 0 < v) (hq : 0 ≤ q)
    (hg : ContDiff ℝ 2 g) (sg : HasCompactSupport g) (hne : g ≠ 0)
    (hpos : Sign.Positive g) (hp : Physical v κ q Ψ) (hi : Starts κ g Ψ)
    {a b : ℝ} (ha : 0 < a) (hd : 0 < δ) (hr : 0 < ρ) :
    Readable Ψ (Icc a b) δ ρ :=
  uniform_reading hv hq hg sg hne hpos hp hi isCompact_Icc
    (fun _ hx => ha.trans_le hx.1) hd hr

theorem explicit_tensor_reading {M : ℝ} (hm : 0 < M) (c : ℝ) (k : ℕ) :
    ∃ Ψ, Physical (speed M) (M*c) (coupling M k) Ψ ∧ Starts (M*c) shapePacket Ψ ∧
      ∀ a b : ℝ, 0 < a → ∀ δ ρ : ℝ, 0 < δ → 0 < ρ → Readable Ψ (Icc a b) δ ρ := by
  obtain ⟨Ψ,hp,hi,_⟩ := explicit_tensor_clock hm c k
  exact ⟨Ψ,hp,hi,fun _ _ ha _ _ hd hr =>
    interval_reading (speed_pos hm) (coupling_nonneg hm k)
      shapePacket_c2 shapePacket_compact shapePacket_ne shapePacket_positive hp hi ha hd hr⟩

#print axioms uniform_reading
#print axioms interval_reading
#print axioms explicit_tensor_reading
end ADM.Cone.Volume.Read
