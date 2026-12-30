import TorusSmoothRates

/-! # Compact-uniform convergence in the rapidly decreasing mode space -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Smooth
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout projection sectionTT piece)
open TensorForm (K K_ge_one K_pos)
open LatticeAtlas (site)
open TorusMetric
variable {s c t : ℝ} {d : State} {u : Atlas s c} {S : Finset Site}

open Project (modes means)
open TorusModuli (basis)
variable {C : Set State} {F : Mat State} {D : State → Coord → ℝ}
  {G : ∀ S : Finset Site, State → TorusModuli.Coord S}

/-- All polynomially weighted absolute sums converge to zero for the difference
of finite and continuum mode coefficients. All five homogeneous rates converge too. -/
structure RapidLimit (C : Set State) (G : ∀ S : Finset Site, State → TorusModuli.Coord S)
    (D : State → Coord → ℝ) : Prop where
  present : ∀ d ∈ C, Rapid (modes (D d))
  finite : ∀ S, ∀ d ∈ C, Rapid (LatticeChart.extend (G S d).2)
  limit : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ S in atTop, ∀ d ∈ C,
    mass n (LatticeChart.extend (G S d).2 - modes (D d)) < ε
  shear : ∀ j, UniformOn C (fun S d => (G S d).1 j) (fun d => D d (shearUnit j))

theorem RapidLimit.summable (h : RapidLimit C G D) (S : Finset Site) {d : State}
    (hd : d ∈ C) (n : ℕ) : Summable (fun i =>
      K i ^ n * |LatticeChart.extend (G S d).2 i - D d (modeUnit i)|) :=
  rapid_sub (h.finite S d hd) (h.present d hd) n

theorem RapidLimit.point (h : RapidLimit C G D) (hd : d ∈ C) (n : ℕ) :
    Tendsto (fun S => mass n (LatticeChart.extend (G S d).2 - modes (D d))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.limit n ε he] with S hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ mass n _ from tsum_nonneg fun i =>
    mul_nonneg (pow_nonneg (K_pos i).le _) (abs_nonneg _))]
  exact hs _ hd

theorem wave_extension (p : TorusModuli.Coord S) (i : Index) :
    readout (TorusModuli.field p) i = LatticeChart.extend p.2 i := by
  rw [← lift_field,readout,← field_pair,atom_pack,frame_read]
  exact congrFun (LatticeAtlas.toSequence_coeff p.2) i

theorem section_read (S : Finset Site) (A : Tensor R) (i : Index) :
    readout (sectionField S A) i = keepModes S (readout A) i :=
  Project.synth_wave (TorusModuli.project A) (rapid_keep S (Project.readout_rapid A)) i

theorem HasJets.rapid_limit (hf : HasJets s t F) (hk : IsCompact C)
    (hd : ∀ y ∈ C, Ball s t y)
    (hD : ∀ d ∈ C, Project.Matches (D d) (F d))
    (hG : ∀ S, ∀ d ∈ C, TorusModuli.field (G S d) = sectionField S (F (cutoff S d))) :
    RapidLimit C G D := by
  have m (d : State) (hd : d ∈ C) : modes (D d) = readout (F d) := (funext (hD d hd).2).symm
  have w (S : Finset Site) (d : State) (h : d ∈ C) :
      LatticeChart.extend (G S d).2 = keepModes S (readout (F (cutoff S d))) := by
    funext i
    rw [← wave_extension,hG _ d h,section_read]
  refine ⟨fun d h => Project.rapid_of_matches (hD d h),?_,?_,?_⟩
  · intro S d h
    rw [w S d h]
    exact rapid_keep _ (Project.readout_rapid _)
  · intro n ε he
    have e := eventually_comap.mp ((hf.error_mass hk hd n).eventually (gt_mem_nhds he))
    filter_upwards [e] with S hs d h
    rw [m d h,w S d h]
    exact hs (S,⟨d,h⟩) rfl
  intro j ε he
  have e := eventually_comap.mp (Metric.tendsto_nhds.mp (hf.test hk hd (basis j)) ε he)
  filter_upwards [e] with S hs d h
  have ew : (G S d).1 j = avg (pair (basis j) (F (cutoff S d))) := by
    change (liftCoord S (G S d)).1 j = _
    rw [← frame_hom,lift_field,hG S d h]
    exact Project.synth_hom _ (rapid_keep S (Project.readout_rapid _)) _
  rw [ew,← (hD d h).1 j,Real.dist_eq]
  simpa only [Real.dist_eq,sub_zero] using hs (S,⟨d,h⟩) rfl

#print axioms RapidLimit.summable
#print axioms RapidLimit.point
#print axioms HasJets.rapid_limit
end ADM.Quantum.TorusAtlas.Smooth
