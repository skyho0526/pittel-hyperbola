/-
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
/-
Modified from the original: the definitions below are extracted from
`FormalConjecturesForMathlib/Combinatorics/StableMarriage.lean` and
`FormalConjectures/Arxiv/2406.10319/StableMatchingHyperbola.lean` of
google-deepmind/formal-conjectures. Only the declarations needed here are kept, and the body of
`uniformProfile` is written with `PMF.ofFintype`.
-/
module

public import Mathlib

@[expose] public section

namespace StableMarriage

/-- A preference profile for `n` men and `n` women. Each permutation maps a candidate to their
rank, with lower ranks preferred. -/
structure Profile (n : ℕ) where
  /-- The rank that each man assigns to each woman. -/
  manRank : Fin n → Equiv.Perm (Fin n)
  /-- The rank that each woman assigns to each man. -/
  womanRank : Fin n → Equiv.Perm (Fin n)
  deriving Inhabited

/-- Preference profiles form a finite type. -/
instance {n : ℕ} : Fintype (Profile n) :=
  Fintype.ofEquiv
    ((Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n)))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.manRank, p.womanRank)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A complete matching of `n` men to `n` women. -/
abbrev Matching (n : ℕ) := Equiv.Perm (Fin n)

/-- The discrete measurable structure on preference profiles. -/
instance {n : ℕ} : MeasurableSpace (Profile n) := ⊤

/-- The uniform probability mass function on preference profiles. -/
noncomputable def uniformProfile (n : ℕ) : PMF (Profile n) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (Profile n) : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

/-- A mask indicating which pairs may be matched. -/
abbrev Admissibility (n : ℕ) := (Fin n × Fin n) → Bool

/-- Each pair is admitted independently with probability `p`. -/
noncomputable def Admissibility.law (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    MeasureTheory.Measure (Admissibility n) :=
  MeasureTheory.Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p

instance (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IsProbabilityMeasure (Admissibility.law n p) := by
  unfold Admissibility.law
  infer_instance

/-- A partial matching is a set of pairs in which each participant appears at most once. -/
@[ext]
structure PartialMatching (n : ℕ) where
  /-- The pairs in the matching. -/
  pairs : Finset (Fin n × Fin n)
  /-- Each man has at most one partner. -/
  left_inj : Set.InjOn Prod.fst (pairs : Set (Fin n × Fin n))
  /-- Each woman has at most one partner. -/
  right_inj : Set.InjOn Prod.snd (pairs : Set (Fin n × Fin n))

/-- The partial matching consisting of the pairs of a complete matching. -/
def Matching.toPartialMatching {n : ℕ} (μ : Matching n) : PartialMatching n where
  pairs := Finset.univ.map ⟨fun m ↦ (m, μ m), fun _ _ h ↦ congrArg Prod.fst h⟩
  left_inj := by
    intro a ha b hb h
    obtain ⟨m, -, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨m', -, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg (fun i ↦ (i, μ i)) h
  right_inj := by
    intro a ha b hb h
    obtain ⟨m, -, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨m', -, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg (fun i ↦ (i, μ i)) (μ.injective h)

@[simp]
theorem mem_toPartialMatching_pairs {n : ℕ} (μ : Matching n) (m w : Fin n) :
    (m, w) ∈ μ.toPartialMatching.pairs ↔ μ m = w := by
  simp only [Matching.toPartialMatching, Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ i, (i, μ i) = (m, w)) ↔ μ m = w
  simp

/-- An admissible pair blocks a partial matching if each participant is unmatched or prefers
the other to their current partner. -/
def IsPartialBlockingPair {n : ℕ} (p : Profile n) (A : Admissibility n)
    (M : PartialMatching n) (m w : Fin n) : Prop :=
  A (m, w) ∧
    (∀ w', (m, w') ∈ M.pairs → p.manRank m w < p.manRank m w') ∧
    (∀ m', (m', w) ∈ M.pairs → p.womanRank w m < p.womanRank w m')

/-- A partial matching is stable if its pairs are admissible and no admissible pair blocks it. -/
def IsPartialStable {n : ℕ} (p : Profile n) (A : Admissibility n)
    (M : PartialMatching n) : Prop :=
  (∀ e ∈ M.pairs, A e) ∧ ∀ m w, ¬ IsPartialBlockingPair p A M m w

/-- One plus the number of admissible women whom `m` ranks ahead of `w`. -/
def wifeRank {n : ℕ} (p : Profile n) (A : Admissibility n) (m w : Fin n) : ℕ :=
  1 + (Finset.univ.filter fun v ↦ A (m, v) ∧ p.manRank m v < p.manRank m w).card

/-- One plus the number of admissible men whom `w` ranks ahead of `m`. -/
def husbandRank {n : ℕ} (p : Profile n) (A : Admissibility n) (m w : Fin n) : ℕ :=
  1 + (Finset.univ.filter fun u ↦ A (u, w) ∧ p.womanRank w u < p.womanRank w m).card

/-- The sum of the one-based ranks that matched men assign to their partners. -/
def totalWifeRank {n : ℕ} (p : Profile n) (A : Admissibility n) (M : PartialMatching n) : ℕ :=
  ∑ e ∈ M.pairs, wifeRank p A e.1 e.2

/-- The sum of the one-based ranks that matched women assign to their partners. -/
def totalHusbandRank {n : ℕ} (p : Profile n) (A : Admissibility n)
    (M : PartialMatching n) : ℕ :=
  ∑ e ∈ M.pairs, husbandRank p A e.1 e.2

end StableMarriage

open Filter MeasureTheory StableMarriage

open scoped Topology

namespace Arxiv.«2406.10319»

noncomputable def marketLaw (n : ℕ) (p : unitInterval) : Measure (Profile n × Admissibility n) :=
  (uniformProfile n).toMeasure.prod (Admissibility.law n p)

def hyperbolaEvent (n : ℕ) (p : unitInterval) (ε : ℝ) : Set (Profile n × Admissibility n) :=
  {ω |
    let s := Real.sqrt ((p : ℝ) * (n : ℝ) ^ 3)
    let q (M : PartialMatching n) := (totalWifeRank ω.1 ω.2 M : ℝ) / s
    let r (M : PartialMatching n) := (totalHusbandRank ω.1 ω.2 M : ℝ) / s
    0 < n ∧ 0 < (p : ℝ) ∧
      (∀ M, IsPartialStable ω.1 ω.2 M → |q M * r M - 1| ≤ ε) ∧
      ∀ t ∈ Set.Icc (2 / 3 : ℝ) (3 / 2), ∃ M, IsPartialStable ω.1 ω.2 M ∧
        max |q M - t| |r M - t⁻¹| ≤ ε}

end Arxiv.«2406.10319»
