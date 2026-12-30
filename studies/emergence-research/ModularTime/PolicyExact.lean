import ModularTime.PolicySlack

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {m n i k : ℕ}

omit [InnerProductSpace ℝ H] in
theorem list_reflect (nm : n ≤ m) (kn : k ≤ n) (f : ℕ → H) :
    ∑ j ∈ Icc (m-k) n, f j = ∑ i ∈ Icc (m-n) k, f (m-i) := by
  apply sum_nbij' (m-·) (m-·)
  all_goals simp only [mem_Icc]
  all_goals intro a ha
  all_goals first | omega | rw [show m-(m-a) = a by omega]

theorem peel (nm : n < m) (A : Lab J H) (p : Policy J n) (h : History n) (c : ℝ)
    (eq : ∀ k ≤ n, combo A p (Icc (m-n) k) (scale m n) h =
      c • terminal A (leaf p h) (combo A p (Icc (m-k) n) (fun _ => 1) h))
    (L : m-n ≤ i) (hi : i ≤ n) :
    scale m n i • col A p i h = c • terminal A (leaf p h) (col A p (m-i) h) := by
  have r (k : ℕ) (u : k ≤ n) :
      ∑ i ∈ Icc (m-n) k, scale m n i • col A p i h =
      ∑ i ∈ Icc (m-n) k, c • terminal A (leaf p h) (col A p (m-i) h) := by
    have v := eq k u
    unfold combo at v
    rw [list_reflect nm.le u] at v
    simpa only [map_sum,Finset.smul_sum,one_smul] using v
  cases i with
  | zero => omega
  | succ i =>
    have v := r _ hi
    rw [sum_Icc_succ_top L,sum_Icc_succ_top L,r i (by omega)] at v
    exact add_left_cancel v

/-- Equality forces a reflection or signed identity correspondence at
each history, even where its physical probability has not yet been determined. -/
theorem Moments.exact (hm : Moments A B m) (nm : n < m) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : total n (delta A B p) = limit m n)
    (h : History n) (L : m-n ≤ i) (hi : i ≤ n) :
    scale m n i • col A p i h = terminal A (leaf p h) (col A p (m-i) h) ∧
    scale m n i • col B p i h = -terminal B (leaf p h) (col B p (m-i) h) := by
  have e (k : ℕ) (kn : k ≤ n) := full_budget a0 b0 p _ _ _ _ (slices nm.le kn)
    ((hm.band a0 b0 p).equality nm opt kn) h
  constructor
  · simpa using peel nm A p h 1 (fun k kn => by simpa using (e k kn).1) L hi
  simpa using peel nm B p h (-1) (fun k kn => by simpa using (e k kn).2) L hi


end ModularTime.Horizon

