import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/- The constraints of flat space and time: energy, momentum, rotation and
   change of velocity. Here ε is 1/c², where c is the speed of light. -/
namespace Flat
open Module

abbrev V := Fin 3 → ℝ
/-- (energy, momentum, rotation, change of velocity) -/
abbrev E := (ℝ × V) × (V × V)

def cross (a b : V) : V := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
def dot (a b : V) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem cross0 (a b : V) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
theorem cross1 (a b : V) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
theorem cross2 (a b : V) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl
theorem ext3 {a b : V} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The commutators. The speed of light enters in two places: a change of
    velocity and a momentum give ε times the energy, and two changes of
    velocity give ε times a rotation. -/
def comm (ε : ℝ) (x y : E) : E :=
  ((ε * (dot x.2.2 y.1.2 - dot y.2.2 x.1.2),
    cross x.2.1 y.1.2 - cross y.2.1 x.1.2 + y.1.1 • x.2.2 - x.1.1 • y.2.2),
   (cross x.2.1 y.2.1 - ε • cross x.2.2 y.2.2, cross x.2.1 y.2.2 - cross y.2.1 x.2.2))

def Closed (ε : ℝ) (H : Submodule ℝ E) : Prop := ∀ x ∈ H, ∀ y ∈ H, comm ε x y ∈ H

macro "coords" : tactic =>
  `(tactic| (apply ext3 <;> simp only [cross0, cross1, cross2, dot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] <;> ring))

/-- These are the commutators of a consistent algebra. -/
theorem jacobi (ε : ℝ) (x y w : E) :
    comm ε x (comm ε y w) + comm ε y (comm ε w x) + comm ε w (comm ε x y) = 0 := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp only [comm, cross0, cross1, cross2, dot, Prod.fst_add, Prod.fst_zero, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  all_goals
    simp only [comm, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    coords

/-! ## Directions in space -/

/-- A set of directions that every rotation keeps is all or nothing. -/
theorem all_or_none {W : Submodule ℝ V} (inv : ∀ a, ∀ x ∈ W, cross a x ∈ W) (h : W ≠ ⊥) : W = ⊤ := by
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have pos : dot x x ≠ 0 := by
    intro z
    have : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 0 := z
    apply x0
    apply ext3 <;> rw [Pi.zero_apply] <;>
      nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
  refine (Submodule.eq_top_iff').mpr fun f => ?_
  have h1 := W.add_mem (inv x _ (inv f x hx)) (W.smul_mem (dot x f) hx)
  have : cross x (cross f x) + dot x f • x = dot x x • f := by coords
  rw [this] at h1
  have := W.smul_mem (dot x x)⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ pos, one_smul] at this

/-- A plane of rotations is not closed: two of them give the third. -/
theorem no_plane {W : Submodule ℝ V} (cl : ∀ x ∈ W, ∀ y ∈ W, cross x y ∈ W) (h : finrank ℝ (V ⧸ W) ≤ 1) :
    W = ⊤ := by
  by_contra ne
  obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr ne)
  -- W is the plane at right angles to a
  obtain ⟨a, ha⟩ : ∃ a : V, ∀ x, φ x = dot a x := ⟨![φ ![1, 0, 0], φ ![0, 1, 0], φ ![0, 0, 1]], fun x => by
    have : x = x 0 • ![1, 0, 0] + x 1 • ![0, 1, 0] + x 2 • ![0, 0, 1] := by apply ext3 <;> simp
    conv_lhs => rw [this]
    simp only [map_add, map_smul, smul_eq_mul]
    show _ = φ ![1, 0, 0] * x 0 + φ ![0, 1, 0] * x 1 + φ ![0, 0, 1] * x 2
    ring⟩
  have sub : W ≤ LinearMap.ker φ := hφ
  have dim : finrank ℝ (LinearMap.ker φ) ≤ finrank ℝ W := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : 0 < finrank ℝ (LinearMap.range φ) := by
      rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, ne_eq, LinearMap.range_eq_bot]
      exact φ0
    have h3 := Submodule.finrank_quotient_add_finrank W
    omega
  have eq := Submodule.eq_of_le_of_finrank_le sub dim
  have mem : ∀ e, cross a e ∈ W := fun e => by
    rw [eq, LinearMap.mem_ker, ha, dot, cross0, cross1, cross2]; ring
  have key : ∀ e f, cross (cross a e) (cross a f) = dot a (cross e f) • a := fun e f => by coords
  have aW : ∀ e f, dot a (cross e f) • a ∈ W := fun e f => key e f ▸ cl _ (mem e) _ (mem f)
  have zero : ∀ e f, dot a (cross e f) * dot a a = 0 := fun e f => by
    have := aW e f
    rw [eq, LinearMap.mem_ker, map_smul, smul_eq_mul, ha] at this
    exact this
  apply φ0
  have e0 : dot a (cross ![0, 1, 0] ![0, 0, 1]) = a 0 := by simp [dot, cross]
  have e1 : dot a (cross ![0, 0, 1] ![1, 0, 0]) = a 1 := by simp [dot, cross]
  have e2 : dot a (cross ![1, 0, 0] ![0, 1, 0]) = a 2 := by simp [dot, cross]
  have aa : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 0 := by
    by_contra ne
    have z : ∀ {r : ℝ}, r * dot a a = 0 → r = 0 := fun h => (mul_eq_zero.mp h).resolve_right ne
    have z0 : a 0 = 0 := z (by rw [← e0]; exact zero _ _)
    have z1 : a 1 = 0 := z (by rw [← e1]; exact zero _ _)
    have z2 : a 2 = 0 := z (by rw [← e2]; exact zero _ _)
    apply ne
    rw [z0, z1, z2]; ring
  have : a = 0 := by
    apply ext3 <;> rw [Pi.zero_apply] <;>
      nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]
  exact LinearMap.ext fun x => by rw [ha]; simp [dot, this]

/-! ## Parts of a set of constraints -/

variable {ε : ℝ} {H : Submodule ℝ E}

theorem part_finrank {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [FiniteDimensional ℝ B] (f : A →ₗ[ℝ] B) (H : Submodule ℝ B) :
    finrank ℝ (A ⧸ H.comap f) ≤ finrank ℝ (B ⧸ H) := by
  refine LinearMap.finrank_le_finrank_of_injective (f := (H.comap f).mapQ H f le_rfl) ?_
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ a
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((Submodule.Quotient.mk_eq_zero H).mp ha)

def inP : V →ₗ[ℝ] E := LinearMap.inl ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _
def inJ : V →ₗ[ℝ] E := LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inl ℝ _ _
def inK : V →ₗ[ℝ] E := LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _

theorem comm_JJ (a b : V) : comm ε (inJ a) (inJ b) = inJ (cross a b) := by
  refine Prod.ext (Prod.ext ?_ (ext3 ?_ ?_ ?_)) (Prod.ext (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_)) <;>
    simp [inJ, comm, cross0, cross1, cross2, dot]
theorem comm_JP (a b : V) : comm ε (inJ a) (inP b) = inP (cross a b) := by
  refine Prod.ext (Prod.ext ?_ (ext3 ?_ ?_ ?_)) (Prod.ext (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_)) <;>
    simp [inJ, inP, comm, cross0, cross1, cross2, dot]
theorem comm_JK (a b : V) : comm ε (inJ a) (inK b) = inK (cross a b) := by
  refine Prod.ext (Prod.ext ?_ (ext3 ?_ ?_ ?_)) (Prod.ext (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_)) <;>
    simp [inJ, inK, comm, cross0, cross1, cross2, dot]
/-- The energy. -/
def energy : E := ((1, 0), (0, 0))
theorem comm_KP (a b : V) : comm ε (inK a) (inP b) = (ε * dot a b) • energy := by
  refine Prod.ext (Prod.ext ?_ (ext3 ?_ ?_ ?_)) (Prod.ext (ext3 ?_ ?_ ?_) (ext3 ?_ ?_ ?_)) <;>
    simp [inK, inP, comm, energy, cross0, cross1, cross2, dot]

theorem ne_bot_of_small {W : Submodule ℝ V} (h : finrank ℝ (V ⧸ W) ≤ 2) : W ≠ ⊥ := by
  rintro rfl
  have h1 := Submodule.finrank_quotient_add_finrank (⊥ : Submodule ℝ V)
  rw [finrank_bot, finrank_fin_fun] at h1
  omega

/-- **At any speed of light.** If at most one independent constraint
    interacts, then momentum, rotation and change of velocity do not. -/
theorem only_energy (cl : Closed ε H) (h : finrank ℝ (E ⧸ H) ≤ 1) (x : E) (hx : x.1.1 = 0) : x ∈ H := by
  have J : H.comap inJ = ⊤ := no_plane (fun a ha b hb => by
    have := cl _ ha _ hb
    rwa [comm_JJ] at this) ((part_finrank inJ H).trans h)
  have hJ : ∀ a, inJ a ∈ H := fun a => (J ▸ Submodule.mem_top : a ∈ H.comap inJ)
  have P : H.comap inP = ⊤ := all_or_none (fun a b hb => by
    have := cl _ (hJ a) _ hb
    rwa [comm_JP] at this) (ne_bot_of_small ((part_finrank inP H).trans (h.trans one_le_two)))
  have K : H.comap inK = ⊤ := all_or_none (fun a b hb => by
    have := cl _ (hJ a) _ hb
    rwa [comm_JK] at this) (ne_bot_of_small ((part_finrank inK H).trans (h.trans one_le_two)))
  have hP : ∀ a, inP a ∈ H := fun a => (P ▸ Submodule.mem_top : a ∈ H.comap inP)
  have hK : ∀ a, inK a ∈ H := fun a => (K ▸ Submodule.mem_top : a ∈ H.comap inK)
  have := H.add_mem (H.add_mem (hP x.1.2) (hJ x.2.1)) (hK x.2.2)
  convert this using 1
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp [inP, inJ, inK, hx]

/-- With the energy and the rest, everything. -/
theorem everything (e : energy ∈ H) (low : ∀ x : E, x.1.1 = 0 → x ∈ H) : H = ⊤ :=
  (Submodule.eq_top_iff').mpr fun x => by
    have := H.add_mem (H.smul_mem x.1.1 e) (low (x - x.1.1 • energy) (by simp [energy]))
    rwa [add_sub_cancel] at this

/-- **Never exactly one at a finite speed of light.** The energy is itself a
    commutator, of a change of velocity and a momentum, so it cannot be the
    only constraint that interacts. -/
theorem never_one (hε : ε ≠ 0) (cl : Closed ε H) : finrank ℝ (E ⧸ H) ≠ 1 := by
  intro h
  have low := only_energy cl h.le
  have e : energy ∈ H := by
    have h1 := cl (inK ![1, 0, 0]) (low _ rfl) (inP ![1, 0, 0]) (low _ rfl)
    rw [comm_KP] at h1
    have := H.smul_mem ε⁻¹ h1
    rwa [smul_smul, show ε⁻¹ * (ε * dot ![1, 0, 0] ![1, 0, 0]) = 1 by simp [dot, hε], one_smul] at this
  rw [everything e low, finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

/-- **If the energy interacts, at least three do.** So at most seven of the
    ten are free of interaction. That is the number in the front form that
    Dirac described in 1949. -/
theorem three (hε : ε ≠ 0) (cl : Closed ε H) (e : energy ∉ H) : 3 ≤ finrank ℝ (E ⧸ H) := by
  by_contra low
  have low : finrank ℝ (E ⧸ H) ≤ 2 := by omega
  let Tr : Submodule ℝ (ℝ × V) := H.comap (LinearMap.inl ℝ _ _)
  let g : H →ₗ[ℝ] V × V := (LinearMap.snd ℝ (ℝ × V) (V × V)).domRestrict H
  let Lo : Submodule ℝ (V × V) := LinearMap.range g
  have dT : finrank ℝ (ℝ × V) = 4 := by rw [finrank_prod, finrank_self, finrank_fin_fun]
  have dL : finrank ℝ (V × V) = 6 := by rw [finrank_prod, finrank_fin_fun]
  have dE : finrank ℝ E = 10 := by rw [finrank_prod, dT, dL]
  -- the constraints missing from H are missing from its two parts
  have split : finrank ℝ ((ℝ × V) ⧸ Tr) + finrank ℝ ((V × V) ⧸ Lo) ≤ 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker g
    have h2 : finrank ℝ (LinearMap.ker g) ≤ finrank ℝ Tr := by
      let i : LinearMap.ker g →ₗ[ℝ] Tr :=
        { toFun := fun x => ⟨x.1.1.1, by
            have h : x.1.1.2 = 0 := x.2
            show ((x.1.1.1, 0) : E) ∈ H
            rw [← h]; exact x.1.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine LinearMap.finrank_le_finrank_of_injective (f := i) fun x y h => ?_
      have hx : x.1.1.2 = 0 := x.2
      have hy : y.1.1.2 = 0 := y.2
      exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val h) (hx.trans hy.symm)))
    have h3 := Submodule.finrank_quotient_add_finrank H
    have h4 := Submodule.finrank_quotient_add_finrank Tr
    have h5 := Submodule.finrank_quotient_add_finrank Lo
    have h6 : finrank ℝ (LinearMap.range g) = finrank ℝ Lo := rfl
    omega
  have some : 0 < finrank ℝ ((ℝ × V) ⧸ Tr) := by
    have : Nontrivial ((ℝ × V) ⧸ Tr) := Submodule.Quotient.nontrivial_of_lt_top Tr
      (lt_top_iff_ne_top.mpr fun t => e (by
        have : ((1, 0) : ℝ × V) ∈ Tr := by rw [t]; trivial
        exact this))
    exact Module.finrank_pos
  -- so rotations and changes of velocity are all in H, each with some shift
  have clLo : ∀ x ∈ Lo, ∀ y ∈ Lo, (cross x.1 y.1 - ε • cross x.2 y.2, cross x.1 y.2 - cross y.1 x.2) ∈ Lo := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨⟨_, cl _ x.2 _ y.2⟩, rfl⟩
  have czero : ∀ a : V, cross a 0 = 0 := fun a => by apply ext3 <;> simp [cross0, cross1, cross2]
  have zeroc : ∀ a : V, cross 0 a = 0 := fun a => by apply ext3 <;> simp [cross0, cross1, cross2]
  have R : Lo.comap (LinearMap.inl ℝ V V) = ⊤ := no_plane (fun a ha b hb => by
    have := clLo _ ha _ hb
    simpa [czero, zeroc] using this) ((part_finrank _ Lo).trans (by omega))
  have hR : ∀ a, ((a, 0) : V × V) ∈ Lo := fun a => (R ▸ Submodule.mem_top : a ∈ Lo.comap (LinearMap.inl ℝ V V))
  have Kv : Lo.comap (LinearMap.inr ℝ V V) = ⊤ := all_or_none (fun a b hb => by
    have := clLo _ (hR a) _ hb
    simpa [czero, zeroc] using this) (ne_bot_of_small ((part_finrank _ Lo).trans (by omega)))
  have hK : ∀ a, ((0, a) : V × V) ∈ Lo := fun a => (Kv ▸ Submodule.mem_top : a ∈ Lo.comap (LinearMap.inr ℝ V V))
  -- hence the shifts in H are all shifts in space, and then in time as well
  have P : Tr.comap (LinearMap.inr ℝ ℝ V) = ⊤ := all_or_none (fun a b hb => by
    obtain ⟨⟨x, hx⟩, h⟩ := hR a
    have h : x.2 = (a, 0) := h
    have := cl _ hx _ hb
    simpa [comm, h, czero, zeroc, dot] using this) (ne_bot_of_small ((part_finrank _ Tr).trans (by omega)))
  have hP : ((0, ![1, 0, 0]) : ℝ × V) ∈ Tr :=
    (P ▸ Submodule.mem_top : ![1, 0, 0] ∈ Tr.comap (LinearMap.inr ℝ ℝ V))
  obtain ⟨⟨x, hx⟩, h⟩ := hK ![1, 0, 0]
  have h : x.2 = (0, ![1, 0, 0]) := h
  have h1 := cl _ hx _ hP
  apply e
  have h2 := H.smul_mem ε⁻¹ h1
  convert h2 using 1
  simp [comm, h, czero, zeroc, dot, energy, hε]

/-- **Three is reached.** These are the seven constraints that keep a plane
    of light, in units with c = 1. -/
theorem light_plane : ∃ H : Submodule ℝ E,
    (∀ x, x ∈ H ↔ x.1.1 + x.1.2 2 = 0 ∧ x.2.2 0 = x.2.1 1 ∧ x.2.2 1 = - x.2.1 0) ∧
    Closed 1 H ∧ finrank ℝ (E ⧸ H) = 3 ∧ energy ∉ H := by
  let g : E →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun x => (x.1.1 + x.1.2 2, x.2.2 0 - x.2.1 1, x.2.2 1 + x.2.1 0)
      map_add' := fun x y => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
      map_smul' := fun c x => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring }
  have mem : ∀ x, x ∈ LinearMap.ker g ↔ x.1.1 + x.1.2 2 = 0 ∧ x.2.2 0 = x.2.1 1 ∧ x.2.2 1 = - x.2.1 0 := fun x => by
    rw [LinearMap.mem_ker]
    show (_, _, _) = ((0, 0, 0) : ℝ × ℝ × ℝ) ↔ _
    rw [Prod.mk.injEq, Prod.mk.injEq, sub_eq_zero, add_eq_zero_iff_eq_neg (a := x.2.2 1)]
  refine ⟨LinearMap.ker g, mem, fun x hx y hy => ?_, ?_, ?_⟩
  · rw [mem] at *
    obtain ⟨a1, a2, a3⟩ := hx
    obtain ⟨b1, b2, b3⟩ := hy
    have a1 : x.1.1 = - x.1.2 2 := by linear_combination a1
    have b1 : y.1.1 = - y.1.2 2 := by linear_combination b1
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [comm, cross0, cross1, cross2, dot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        a1, a2, a3, b1, b2, b3] <;> ring
  · have sg : Function.Surjective g := fun v => ⟨((v.1, 0), (0, ![v.2.1, v.2.2, 0])), by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [g]⟩
    rw [(g.quotKerEquivOfSurjective sg).finrank_eq, finrank_prod, finrank_prod, finrank_self]
  · rw [mem]; simp [energy]

/-- **Newton: exactly one is possible, and it is the energy.** -/
theorem newton : ∃ H : Submodule ℝ E, (∀ x, x ∈ H ↔ x.1.1 = 0) ∧ Closed 0 H ∧ finrank ℝ (E ⧸ H) = 1 := by
  let t : E →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _
  refine ⟨LinearMap.ker t, fun x => Iff.rfl, fun x hx y hy => ?_, ?_⟩
  · show (0 : ℝ) * _ = 0
    rw [zero_mul]
  · have st : Function.Surjective t := fun r => ⟨((r, 0), 0), rfl⟩
    rw [(t.quotKerEquivOfSurjective st).finrank_eq, finrank_self]

/-! ## One direction of space -/

/-- The same commutators when space has one direction and there are no
    rotations, in units with c = 1: (energy, momentum, change of velocity). -/
def comm1 (x y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.2.2 * y.2.1 - y.2.2 * x.2.1, y.1 * x.2.2 - x.1 * y.2.2, 0)

/-- They are those of `comm` for moves along one axis. -/
theorem comm1_eq (x y : ℝ × ℝ × ℝ) :
    comm 1 ((x.1, x.2.1 • ![1, 0, 0]), (0, x.2.2 • ![1, 0, 0]))
        ((y.1, y.2.1 • ![1, 0, 0]), (0, y.2.2 • ![1, 0, 0])) =
      (((comm1 x y).1, (comm1 x y).2.1 • ![1, 0, 0]), (0, (comm1 x y).2.2 • ![1, 0, 0])) := by
  have z : ∀ a : V, cross 0 a = 0 := fun a => by coords
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · simp [comm, comm1, dot]
  all_goals
    apply ext3 <;> simp [comm, comm1, z, cross0, cross1, cross2]

/-- **With one direction of space, one interaction is possible at a finite
    speed of light.** What it shows is when a ray of light passes. So the
    rotations are needed in `never_one`. -/
theorem one_direction : ∃ H : Submodule ℝ (ℝ × ℝ × ℝ), (∀ x, x ∈ H ↔ x.1 = x.2.1) ∧
    (∀ x ∈ H, ∀ y ∈ H, comm1 x y ∈ H) ∧ finrank ℝ ((ℝ × ℝ × ℝ) ⧸ H) = 1 ∧ (1, 0, 0) ∉ H := by
  let g : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _ - LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _
  have mem : ∀ x, x ∈ LinearMap.ker g ↔ x.1 = x.2.1 := fun x => by
    rw [LinearMap.mem_ker]
    exact sub_eq_zero
  refine ⟨LinearMap.ker g, mem, fun x hx y hy => ?_, ?_, ?_⟩
  · rw [mem] at *
    simp only [comm1, hx, hy]; ring
  · have sg : Function.Surjective g := fun r => ⟨(r, 0, 0), by simp [g]⟩
    rw [(g.quotKerEquivOfSurjective sg).finrank_eq, finrank_self]
  · rw [mem]; simp

#print axioms jacobi
#print axioms all_or_none
#print axioms no_plane
#print axioms only_energy
#print axioms everything
#print axioms never_one
#print axioms three
#print axioms light_plane
#print axioms newton
#print axioms comm1_eq
#print axioms one_direction
end Flat
