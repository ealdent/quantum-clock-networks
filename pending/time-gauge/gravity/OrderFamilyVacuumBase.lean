import OrderFamilyLift

/-! # The vacuum sector

All sequence representatives are allowed. The specialization ideal at zero
is exactly the kernel of the zeroth component. In particular it removes
no nonzero constant sequence. -/
noncomputable section
namespace ADM.Quantum.Response.Order.Family
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

def ground (B : Theory) : Sector B where
  start := 0
  step := 0
  α := 0
  offset := 0
  balance := by simp
  space := ⊤
  index := fun _ _ => Submodule.mem_top
  scale := fun _ _ _ => Submodule.mem_top
  scalar := fun _ _ _ => Submodule.mem_top
  normal := fun _ _ _ => Submodule.mem_top
  spatial := fun _ _ _ => Submodule.mem_top
  kinetic := fun _ _ => Submodule.mem_top

def constantWave (w : Wave) : E := fun _ => w

theorem ground_base (B : Theory) (j : ℕ) : (ground B).base j = 0 := by
  change (0:ℤ) + 0 * (j:ℤ) = 0
  rw [zero_mul,add_zero]

theorem ground_null_iff (B : Theory) (p : E) : p ∈ (ground B).null ↔ p 0 = 0 := by
  constructor
  · rintro ⟨q,_,rfl⟩
    rw [shift_at,show (ground B).α = 0 from rfl,Nat.cast_zero,sub_zero,zero_smul]
  · intro hp
    refine ⟨fun j => (j:ℂ)⁻¹ • p j,Submodule.mem_top,?_⟩
    funext j
    rw [shift_at,show (ground B).α = 0 from rfl,sub_zero]
    by_cases h : j = 0
    · rw [h,hp,smul_zero,smul_zero]
    · exact smul_inv_smul₀ (by exact_mod_cast h : (j:ℂ) ≠ 0) (p j)

theorem ground_constant_iff (B : Theory) (w : Wave) :
    constantWave w ∈ (ground B).null ↔ w = 0 :=
  ground_null_iff B _

theorem ground_pure (B : Theory) {w : Wave} (hw : Joint 0 0 w) :
    Pure (ground B) 0 0 (constantWave w) := by
  refine ⟨Submodule.mem_top,fun j => ?_⟩
  rw [ground_base,add_zero]
  exact hw

theorem ground_of (B : Theory) {w : Wave} (h : Joint 0 0 w) (hs : Spatial w)
    (hn : ∀ r, limitNormal B.c B.m r w = 0) : Holds (ground B) 2 (constantWave w) := by
  have b := (ground_pure B h).block
  refine ⟨.term le_rfl ⟨b,fun _ => hs⟩,fun N => ?_⟩
  have e : readout (leading B) N (constantWave w) = view 0 := by
    funext j z
    change (limitNormal B.c B.m (N*sigma z) w).val z = 0
    rw [hn]
    rfl
  have r := b.leading N Block.zero e
  rwa [sub_zero,zero_add] at r

theorem seed_joint : Joint 0 0 seed := by
  constructor
  · intro t
    rw [char_const,one_smul]
    apply Subtype.ext
    funext z
    rw [pre_at,seed_apply,seed_apply]
  · intro t
    rw [char_const,one_smul,rho_seed]

theorem ground_holds (B : Theory) : Holds (ground B) 2 (constantWave seed) :=
  ground_of B seed_joint (fun X => D_seed X) (vacuum B.c B.m)

#print axioms ground
#print axioms ground_null_iff
#print axioms ground_of
#print axioms ground_holds

end ADM.Quantum.Response.Order.Family
