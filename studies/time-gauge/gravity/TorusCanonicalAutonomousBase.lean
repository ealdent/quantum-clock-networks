import TorusCanonicalTrigger
/-! # Coherent records in the full neutral Hilbert space -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

abbrev System := ↥neutral
abbrev Bank (ι : Type) := PiLp 2 (fun _ : ι => System)

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

/-- An amplitude-preserving transition acting on an entire record layer. -/
def wire (W : (ι → System) → κ → System)
    (hl : ∀ x y c j, W (fun i => x i + (c:ℂ) • y i) j = W x j + c • W y j)
    (hi : ∀ x, ∑ j, ‖W x j‖^2 = ∑ i, ‖x i‖^2) :
    Bank ι →ₗᵢ[ℂ] Bank κ where
  toFun x := WithLp.toLp 2 (W x)
  map_add' x y := by
    apply PiLp.ext
    intro j
    simpa only [one_smul] using hl x y 1 j
  map_smul' c y := by
    have hz : W (fun _ => 0) = 0 := by
      funext i
      have hu := hl (fun _ => 0) (fun _ => 0) 1 i
      simp only [one_smul,zero_add] at hu
      exact (add_left_cancel (hu.symm.trans (add_zero _).symm))
    apply PiLp.ext
    intro j
    simpa only [hz,Pi.zero_apply,zero_add] using hl (fun _ => 0) y c j
  norm_map' x := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    exact (PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 (W x))).trans
      ((hi x).trans (PiLp.norm_sq_eq_of_L2 _ x).symm)

/-- Coherent, reversible-on-image recording of an instrument. -/
def column {A : ι → End} (ha : Complete A) : System →ₗᵢ[ℂ] Bank ι where
  toFun x := WithLp.toLp 2 (fun j => A j x)
  map_add' x y := PiLp.ext fun j => map_add (A j) x y
  map_smul' c x := PiLp.ext fun j => map_smul (A j) c x
  norm_map' x := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    exact ha.iso x

theorem column_at {A : ι → End} (ha : Complete A) (x : System) (j : ι) :
    column ha x j = A j x := rfl

/-- Append a fresh record by a channel controlled only by the previous record. -/
def append (W : ι → System →ₗᵢ[ℂ] Bank κ) : Bank ι →ₗᵢ[ℂ] Bank (ι × κ) :=
  wire (fun x i => W i.1 (x i.1) i.2)
    (by intro x y c j; dsimp only; rw [map_add,map_smul]; rfl)
    (by
      intro x
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ =>
        (PiLp.norm_sq_eq_of_L2 _ (W i (x i))).symm.trans
          (congrArg (· ^ 2) ((W i).norm_map _)))

theorem append_at (W : ι → System →ₗᵢ[ℂ] Bank κ) (x : Bank ι) (i : ι) (j : κ) :
    append W x (i,j) = W i (x i) j := rfl

/-- Process a subrecord without erasing its controlling prefix. -/
def controlled (W : ι → Bank κ →ₗᵢ[ℂ] Bank τ) :
    Bank (ι × κ) →ₗᵢ[ℂ] Bank (ι × τ) :=
  wire (fun x i => W i.1 (WithLp.toLp 2 fun j => x (i.1,j)) i.2)
    (by
      intro x y c i
      change W i.1 (WithLp.toLp 2 (fun j => x (i.1,j)) +
        c • WithLp.toLp 2 (fun j => y (i.1,j))) i.2 = _
      rw [map_add,map_smul]; rfl)
    (by
      intro x
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      let z : Bank κ := WithLp.toLp 2 fun j => x (i,j)
      exact (PiLp.norm_sq_eq_of_L2 _ (W i z)).symm.trans
        ((congrArg (· ^ 2) ((W i).norm_map z)).trans (PiLp.norm_sq_eq_of_L2 _ z)))

theorem controlled_at (W : ι → Bank κ →ₗᵢ[ℂ] Bank τ) (x : Bank (ι × κ)) (i : ι) (j : τ) :
    controlled W x (i,j) = W i (WithLp.toLp 2 (fun z => x (i,z))) j := rfl

#print axioms column_at
#print axioms append_at
#print axioms controlled_at

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
