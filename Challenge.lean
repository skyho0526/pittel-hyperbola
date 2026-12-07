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
module

public import Mathlib


@[expose] public section

/-!
# Pittel's hyperbola threshold (formulation of Formal Conjectures)

The definitions in namespace `StableMarriage` are copied from
`FormalConjecturesForMathlib/Combinatorics/StableMarriage.lean` of
google-deepmind/formal-conjectures. The statement is copied from
`FormalConjectures/Arxiv/2406.10319/StableMatchingHyperbola.lean`.

One change from the original: the body of `uniformProfile` is written with `PMF.ofFintype`
(each profile has probability `1 / card`), because `PMF.uniformOfFintype` was removed from
Mathlib.
-/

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

/-- The law of a random market: independent uniform preference orders together with
independent admissibility of each pair with probability `p`. -/
noncomputable def marketLaw (n : ℕ) (p : unitInterval) : Measure (Profile n × Admissibility n) :=
  (uniformProfile n).toMeasure.prod (Admissibility.law n p)

/-- With `q, r` the total wife and husband ranks divided by `sqrt (p * n ^ 3)`: every stable
partial matching has `|q * r - 1| ≤ ε`, and every point `(t, t⁻¹)` with `t ∈ [2/3, 3/2]` is
within `ε` of `(q, r)` for some stable partial matching. -/
def hyperbolaEvent (n : ℕ) (p : unitInterval) (ε : ℝ) : Set (Profile n × Admissibility n) :=
  {ω |
    let s := Real.sqrt ((p : ℝ) * (n : ℝ) ^ 3)
    let q (M : PartialMatching n) := (totalWifeRank ω.1 ω.2 M : ℝ) / s
    let r (M : PartialMatching n) := (totalHusbandRank ω.1 ω.2 M : ℝ) / s
    0 < n ∧ 0 < (p : ℝ) ∧
      (∀ M, IsPartialStable ω.1 ω.2 M → |q M * r M - 1| ≤ ε) ∧
      ∀ t ∈ Set.Icc (2 / 3 : ℝ) (3 / 2), ∃ M, IsPartialStable ω.1 ω.2 M ∧
        max |q M - t| |r M - t⁻¹| ≤ ε}

/-- There is a threshold `pStar n`, eventually above `(9/4) (log n)^2 / n`, such that above it
the hyperbola event holds with high probability for every tolerance, and below it the event fails
with high probability for some tolerance (at relative distance `δ` from the threshold). -/
theorem pittel_hyperbola_threshold :
    ∃ pStar : ℕ → Set.Ioo (0 : ℝ) 1,
      let d (n : ℕ) := min (pStar n : ℝ) (1 - (pStar n : ℝ))
      (∀ᶠ (n : ℕ) in atTop, (9 / 4 : ℝ) * (Real.log n) ^ 2 / n < (pStar n : ℝ)) ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        (∀ ε > 0, Tendsto (fun n ↦
          ⨆ p : {p : unitInterval // (pStar n : ℝ) + δ * d n ≤ (p : ℝ)},
            marketLaw n p.1 (hyperbolaEvent n p.1 ε)ᶜ) atTop (𝓝 0)) ∧
        ∃ ε > 0, Tendsto (fun n ↦
          ⨆ p : {p : unitInterval // (p : ℝ) ≤ (pStar n : ℝ) - δ * d n},
            marketLaw n p.1 (hyperbolaEvent n p.1 ε)) atTop (𝓝 0) := by
  sorry

end Arxiv.«2406.10319»
