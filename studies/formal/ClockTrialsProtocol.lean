import Formal.ClockSpectralDirectionResult
import Formal.ClockLampTrialsResult

/-!
A fresh binary experiment can select any named channel and
any real offset after seeing previous answers. Finite trees
include private coins and incomplete reports. Depth counts
only calls to the instrument.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ClockTrials
open Readout Resonance Register Offset Apparatus Grouped

variable {J Y A : Type} {ε : ℝ}

abbrev Table (J : Type) := J → ℝ → ℝ
abbrev Law (J Y : Type) := Table J → Y → ℝ
def Valid (p : Table J) := ∀ j s, p j s ∈ Set.Icc (0:ℝ) 1

def report (a : Y) : Law J Y := fun _ y => if a = y then 1 else 0
def step (f : Table J → ℝ) (u v : Law J Y) : Law J Y :=
  fun x y => f x * u x y + (1-f x) * v x y

inductive Tree : ℕ → Law J Y → Prop where
  | wait : Tree 0 (fun _ _ => 0)
  | done (a : Y) : Tree 0 (report a)
  | ask (j : J) (s : ℝ) {m n : ℕ} {u v : Law J Y} (l : Tree m u) (r : Tree n v) :
      Tree (max m n+1) (step (fun x => x j s) u v)
  | coin (p : ℝ) (b : p ∈ Set.Icc (0:ℝ) 1)
      {m n : ℕ} {u v : Law J Y} (l : Tree m u) (r : Tree n v) :
      Tree (max m n) (step (fun _ => p) u v)

structure Process (J Y : Type) where
  law : ℕ → Law J Y
  finite : ∀ n, ∃ k, Tree k (law n)
  keep : ∀ x, Valid x → ∀ y, Monotone fun n => law n x y

def fixed {k : ℕ} {F : Law J Y} (e : Tree k F) : Process J Y :=
  ⟨fun _ => F,fun _ => ⟨k,e⟩,fun _ _ _ _ _ _ => le_rfl⟩

def majority (D : Process J Y) (x : Table J) (y : Y) :=
  ∃ n, 1/2 < D.law n x y

def Better (x : A → Table J) (P : A → Y) :=
  ∃ D : Process J Y, ∀ a, majority D (x a) (P a)

variable {F : Law J Y} {k : ℕ}

theorem Tree.continuous (e : Tree k F) (y : Y) : Continuous fun x => F x y := by
  induction e with
  | wait | done => exact continuous_const
  | ask _ _ _ _ l r => unfold step; fun_prop
  | coin _ _ _ _ l r => unfold step; fun_prop

end ClockNetwork.ClockTrials
