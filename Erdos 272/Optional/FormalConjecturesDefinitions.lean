/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Lattice

/-! Definitions from `google-deepmind/formal-conjectures` at
`4cd9f908559b43f5c381bd90efdee87d94377ad2`. The AP definitions come from
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` and the remaining
ones come from `FormalConjectures/ErdosProblems/272.lean`. This standalone
module lets the Lean 4.19 project use those definitions without importing
the upstream Lean 4.33.1 project. The `Finset` casts use the Lean 4.19 coercions. -/

open Finset

section

variable {α : Type*} [AddCommMonoid α]

def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

end

namespace Erdos272

def IsArithInterSet (N : ℕ) (A : Finset (Finset ℕ)) : Prop :=
  A ⊆ (Finset.Icc 1 N).powerset ∧
    (A : Set (Finset ℕ)).Pairwise fun S T ↦ ∃ l > 0, ((S ∩ T : Finset ℕ) : Set ℕ).IsAPOfLength l

noncomputable def maxArithInterCard (N : ℕ) : ℕ :=
  sSup {#A | (A : _) (_ : IsArithInterSet N A)}

end Erdos272
