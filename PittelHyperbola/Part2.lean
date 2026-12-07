module

public import PittelHyperbola.Part1

@[expose] public section

open Filter MeasureTheory StableMarriage

open scoped Topology

namespace Arxiv.«2406.10319»

lemma aux_bfs_explore_history {n k K fuel : ℕ} {s t : aux_BfsFrontier n} {x : (Fin n × Fin n) → Bool}
    (h : aux_bfsExplore k K x fuel s = some t) : s.history <+: t.history := by
  induction fuel generalizing s with
  | zero =>
    simp only [aux_bfsExplore] at h
    split at h
    · cases h
      exact List.prefix_refl _
    · contradiction
  | succ fuel ih =>
    simp only [aux_bfsExplore] at h
    split at h
    · split at h
      · cases h
        exact List.prefix_refl _
      · split at h
        · exact (List.prefix_append _ _).trans (ih h)
        · cases h
          exact List.prefix_refl _
    · contradiction

lemma aux_bfs_explore_cylinder {n k K fuel : ℕ} {s t : aux_BfsFrontier n}
    {x y : (Fin n × Fin n) → Bool} (h : aux_bfsExplore k K x fuel s = some t)
    (hy : y ∈ aux_bfsCylinder t.history) : aux_bfsExplore k K y fuel s = some t := by
  induction fuel generalizing s with
  | zero => simpa only [aux_bfsExplore] using h
  | succ fuel ih =>
    simp only [aux_bfsExplore] at h ⊢
    split at h
    next hc =>
      simp only [hc, ↓reduceIte]
      split at h
      next hq => simpa only [hq] using h
      next v tail _hq =>
        split at h
        next hd =>
          have hs := (aux_bfs_explore_history h).subset
          have hrecord : y ∈ aux_bfsCylinder (aux_bfsObserve s v (aux_bfsChildren s v x)) :=
            fun e he => hy e (hs (List.mem_append_right _ he))
          rw [if_pos hd, aux_bfs_observe_congr s v x y hrecord]
          exact ih h
        next hd => simpa only [hd, ↓reduceIte] using h
    next hc => contradiction

lemma aux_bfs_explore_history_valid {n k K fuel : ℕ} {s t : aux_BfsFrontier n}
    {x : (Fin n × Fin n) → Bool} (h : aux_bfsExplore k K x fuel s = some t)
    (hx : x ∈ aux_bfsCylinder s.history) : x ∈ aux_bfsCylinder t.history := by
  induction fuel generalizing s with
  | zero =>
    simp only [aux_bfsExplore] at h
    split at h
    · cases h
      exact hx
    · contradiction
  | succ fuel ih =>
    simp only [aux_bfsExplore] at h
    split at h
    · split at h
      · cases h
        exact hx
      · split at h
        · apply ih h
          intro e he
          exact (List.mem_append.mp he).elim (hx e) (aux_bfs_observe_mem _ _ _ e)
        · cases h
          exact hx
    · contradiction

lemma aux_bfs_initial_history_valid {n : ℕ} (r : Fin n × Fin n)
    (x : (Fin n × Fin n) → Bool) :
    x ∈ aux_bfsCylinder (aux_bfsInitial r).history ↔ x r = true := by
  simp [aux_bfsInitial, aux_bfsCylinder]

lemma aux_bfs_explore_fiber {n k K fuel : ℕ} (r : Fin n × Fin n) {t : aux_BfsFrontier n}
    {x : (Fin n × Fin n) → Bool}
    (h : aux_bfsExplore k K x fuel (aux_bfsInitial r) = some t) :
    {y | y r = true ∧ aux_bfsExplore k K y fuel (aux_bfsInitial r) = some t} =
      aux_bfsCylinder t.history := by
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    exact aux_bfs_explore_history_valid hys ((aux_bfs_initial_history_valid r y).mpr hy)
  · intro hy
    have hr : (r, true) ∈ t.history := (aux_bfs_explore_history h).subset (by simp [aux_bfsInitial])
    exact ⟨hy _ hr, aux_bfs_explore_cylinder h hy⟩

def aux_bfsQueueShape {n : ℕ} (q : List (aux_BfsVertex n)) : List (Bool × ℕ) :=
  q.map fun v => (v.side, v.depth)

lemma aux_bfs_advance_queue_shape {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (tail : List (aux_BfsVertex n)) (children : Finset (Fin n)) :
    aux_bfsQueueShape (aux_bfsAdvance s v tail children).queue =
      aux_bfsQueueShape tail ++ List.replicate children.card (!v.side, v.depth+1) := by
  simp [aux_bfsQueueShape, aux_bfsAdvance, Function.comp_def]

lemma aux_bfs_seen_advance {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (tail : List (aux_BfsVertex n)) (children : Finset (Fin n)) (b : Bool) :
    s.seen b ⊆ (aux_bfsAdvance s v tail children).seen b := by
  by_cases h : b = v.side
  · simp [aux_bfsAdvance, h]
  · exact fun _ hm => by simp [aux_bfsAdvance, h, hm]

lemma aux_bfs_seen_card_advance {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (tail : List (aux_BfsVertex n)) (children : Finset (Fin n))
    (hchildren : children ⊆ aux_bfsCandidates s v) (b : Bool) :
    ((aux_bfsAdvance s v tail children).seen b).card =
      (s.seen b).card + if b = v.side then 0 else children.card := by
  by_cases h : b = v.side
  · simp [aux_bfsAdvance, h]
  · have hb : b = !v.side := by cases hv : v.side <;> cases b <;> simp_all
    have hd : Disjoint (s.seen b) children := by
      apply Finset.disjoint_left.mpr
      intro i hi hc
      exact (Finset.mem_sdiff.mp (hchildren hc)).2 (hb ▸ hi)
    simpa [aux_bfsAdvance, h] using Finset.card_union_of_disjoint hd

def aux_bfsFrontierOK {n : ℕ} (r : Fin n × Fin n) (s : aux_BfsFrontier n) : Prop :=
  r.1 ∈ s.seen true ∧ r.2 ∈ s.seen false ∧
    (∀ b, s.done b ⊆ s.seen b) ∧
    (∀ e ∈ s.history.map Prod.fst, e = r ∨ e.1 ∈ s.done true ∨ e.2 ∈ s.done false) ∧
    (s.queue.map fun v => (v.side, v.label)).Nodup ∧
    ∀ v ∈ s.queue, v.label ∈ s.seen v.side ∧ v.label ∉ s.done v.side

lemma aux_bfs_initial_ok {n : ℕ} (r : Fin n × Fin n) :
    aux_bfsFrontierOK r (aux_bfsInitial r) := by
  simp [aux_bfsFrontierOK, aux_bfsInitial]

lemma aux_bfs_advance_ok {n : ℕ} (r : Fin n × Fin n) {s : aux_BfsFrontier n}
    {v : aux_BfsVertex n} {tail : List (aux_BfsVertex n)} {children : Finset (Fin n)}
    (hs : aux_bfsFrontierOK r s) (hq : s.queue = v :: tail)
    (hchildren : children ⊆ aux_bfsCandidates s v) :
    aux_bfsFrontierOK r (aux_bfsAdvance s v tail children) := by
  classical
  obtain ⟨hrm, hrw, hd, he, hnodup, hv⟩ := hs
  rw [hq, List.map_cons, List.nodup_cons] at hnodup
  have hv₀ := hv v (hq ▸ List.mem_cons_self)
  let t := aux_bfsAdvance s v tail children
  have hdone (b : Bool) : s.done b ⊆ t.done b := by
    intro i hi
    by_cases hb : b = v.side
    · subst b
      change i ∈ (if v.side = v.side then insert v.label (s.done v.side) else s.done v.side)
      exact if_pos rfl ▸ Finset.mem_insert_of_mem hi
    · change i ∈ (if b = v.side then insert v.label (s.done b) else s.done b)
      rw [if_neg hb]
      exact hi
  have hnew (i : Fin n) (hi : i ∈ children) : i ∉ s.seen (!v.side) :=
    (Finset.mem_sdiff.mp (hchildren hi)).2
  refine ⟨aux_bfs_seen_advance _ _ _ _ _ hrm, aux_bfs_seen_advance _ _ _ _ _ hrw, ?_, ?_, ?_, ?_⟩
  · intro b i hi
    by_cases hb : b = v.side
    · subst b
      simp only [aux_bfsAdvance, ↓reduceIte, Finset.mem_insert] at hi
      exact aux_bfs_seen_advance _ _ _ _ _ (hi.elim (· ▸ hv₀.1) (fun h => hd _ h))
    · simp only [aux_bfsAdvance, hb, ↓reduceIte] at hi
      exact aux_bfs_seen_advance _ _ _ _ _ (hd _ hi)
  · intro e hm
    simp only [aux_bfsAdvance, List.map_append, List.mem_append] at hm
    rcases hm with hm | hm
    · rcases he e hm with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hdone _ h))
      · exact Or.inr (Or.inr (hdone _ h))
    · obtain ⟨⟨e', b'⟩, hobs, rfl⟩ := List.mem_map.mp hm
      unfold aux_bfsObserve at hobs
      obtain ⟨i, _, hr⟩ := List.mem_map.mp hobs
      have h' : aux_bfsEdge v i = e' := congrArg Prod.fst hr
      subst e'
      cases hb : v.side
      · exact Or.inr (Or.inr (by simp [aux_bfsAdvance, aux_bfsEdge, hb]))
      · exact Or.inr (Or.inl (by simp [aux_bfsAdvance, aux_bfsEdge, hb]))
  · simp only [aux_bfsAdvance, List.map_append, List.map_map, Function.comp_def]
    apply hnodup.2.append
    · exact (Finset.sort_nodup _ _).map (fun _ _ h => (Prod.mk.inj h).2)
    · intro z hzt hzc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hzt
      obtain ⟨i, hi, hwi⟩ := List.mem_map.mp hzc
      have hm := hv w (hq ▸ List.mem_cons_of_mem _ hw)
      have hp := Prod.mk.inj hwi
      exact hnew i (by simpa using hi) (hp.2 ▸ hp.1 ▸ hm.1)
  · intro w hw
    simp only [aux_bfsAdvance, List.mem_append, List.mem_map] at hw
    rcases hw with hw | ⟨i, hi, rfl⟩
    · have hp := hv w (hq ▸ List.mem_cons_of_mem _ hw)
      refine ⟨aux_bfs_seen_advance _ _ _ _ _ hp.1, ?_⟩
      change w.label ∉ t.done w.side
      by_cases hb : w.side = v.side
      · simp only [t, aux_bfsAdvance, hb, ↓reduceIte, Finset.mem_insert, not_or]
        refine ⟨fun hlabel => hnodup.1 (List.mem_map.mpr ⟨w, hw, ?_⟩), hb ▸ hp.2⟩
        exact Prod.ext hb hlabel
      · simp [t, aux_bfsAdvance, hb, hp.2]
    · have hi' : i ∈ children := by simpa using hi
      have hb : (!v.side) ≠ v.side := by cases v.side <;> decide
      refine ⟨by simp [aux_bfsAdvance, hi'], ?_⟩
      change i ∉ (if (!v.side) = v.side then insert v.label (s.done (!v.side)) else s.done (!v.side))
      rw [if_neg hb]
      exact fun h => hnew i hi' (hd _ h)

lemma aux_bfs_explore_ok {n k K fuel : ℕ} {s t : aux_BfsFrontier n}
    {r : Fin n × Fin n} {x : (Fin n × Fin n) → Bool}
    (h : aux_bfsExplore k K x fuel s = some t) (hs : aux_bfsFrontierOK r s) :
    aux_bfsFrontierOK r t := by
  induction fuel generalizing s with
  | zero =>
    simp only [aux_bfsExplore] at h
    split at h
    · cases h
      exact hs
    · contradiction
  | succ fuel ih =>
    simp only [aux_bfsExplore] at h
    split at h
    · split at h
      · cases h
        exact hs
      · next v tail hq =>
        split at h
        · exact ih h (aux_bfs_advance_ok r hs hq (Finset.filter_subset _ _))
        · cases h
          exact hs
    · contradiction

lemma aux_bfs_collision_test_fresh {n : ℕ} (s : aux_BfsFrontier n)
    {e : Fin n × Fin n} (he : e ∈ aux_bfsCollisionTests (s.seen true) (s.seen false) s.history) :
    e ∉ s.history.map Prod.fst :=
  (Finset.mem_filter.mp he).2

lemma aux_bfs_explore_cap {n k K fuel : ℕ} {s t : aux_BfsFrontier n}
    {x : (Fin n × Fin n) → Bool}
    (h : aux_bfsExplore k K x fuel s = some t) :
    (t.seen true).card + (t.seen false).card ≤ K := by
  induction fuel generalizing s with
  | zero =>
    simp only [aux_bfsExplore] at h
    split at h
    · next hc => cases h; exact hc
    · contradiction
  | succ fuel ih =>
    simp only [aux_bfsExplore] at h
    split at h
    · next hc =>
      split at h
      · cases h
        exact hc
      · split at h
        · exact ih h
        · cases h
          exact hc
    · contradiction

lemma aux_bfs_explore_succ_right {n : ℕ} (k K fuel : ℕ) (x : (Fin n × Fin n) → Bool)
    (s : aux_BfsFrontier n) :
    aux_bfsExplore k K x (fuel+1) s =
      (aux_bfsExplore k K x fuel s).bind (aux_bfsExplore k K x 1) := by
  induction fuel generalizing s with
  | zero =>
    by_cases hK : (s.seen true).card + (s.seen false).card ≤ K
    · simp [aux_bfsExplore, hK]
    · simp [aux_bfsExplore, hK]
  | succ fuel ih =>
    by_cases hK : (s.seen true).card + (s.seen false).card ≤ K
    · cases hq : s.queue with
      | nil => simp [aux_bfsExplore, hK, hq]
      | cons v tail =>
        by_cases hk : v.depth < k
        · simpa only [aux_bfsExplore, hK, ↓reduceIte, hq, hk] using
            ih (aux_bfsAdvance s v tail (aux_bfsChildren s v x))
        · simp [aux_bfsExplore, hK, hq, hk]
    · simp [aux_bfsExplore, hK]

lemma aux_bfs_cylinder_fresh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (r e : ι) (h : List (ι × Bool))
    (hr : (r, true) ∈ h) (he : e ∉ h.map Prod.fst) :
    aux_bfsRootLaw p r (aux_bfsCylinder h ∩ aux_bfsEdgesPresent {e}) =
      aux_bfsRootLaw p r (aux_bfsCylinder h) * ENNReal.ofReal (p : ℝ) := by
  rw [aux_bfs_cylinder_reveal]
  exact aux_bfs_history_fresh p hp r e _ h hr he

def aux_bfsCollision {n : ℕ} (r : Fin n × Fin n) (k K fuel : ℕ) :
    Set ((Fin n × Fin n) → Bool) :=
  {x | x r = true ∧ ∃ t, aux_bfsExplore k K x fuel (aux_bfsInitial r) = some t ∧
    ∃ e ∈ aux_bfsCollisionTests (t.seen true) (t.seen false) t.history, x e = true}

lemma aux_bfs_fiber_collision_cap {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K fuel : ℕ) {t : aux_BfsFrontier n}
    {x : (Fin n × Fin n) → Bool} (h : aux_bfsExplore k K x fuel (aux_bfsInitial r) = some t) :
    aux_bfsRootLaw p r ({y | y r = true ∧ aux_bfsExplore k K y fuel (aux_bfsInitial r) = some t} ∩
       (⋃ e ∈ aux_bfsCollisionTests (t.seen true) (t.seen false) t.history, aux_bfsEdgesPresent {e})) ≤
      (K : ENNReal)^2 * ENNReal.ofReal (p : ℝ) * aux_bfsRootLaw p r (aux_bfsCylinder t.history) := by
  classical
  rw [aux_bfs_explore_fiber r h]
  let μ := aux_bfsRootLaw p r
  let H := aux_bfsCylinder t.history
  let T := aux_bfsCollisionTests (t.seen true) (t.seen false) t.history
  have hr : (r, true) ∈ t.history := (aux_bfs_explore_history h).subset (by simp [aux_bfsInitial])
  have hs : H ∩ (⋃ e ∈ T, aux_bfsEdgesPresent {e}) = ⋃ e ∈ T, H ∩ aux_bfsEdgesPresent {e} := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨hy, e, he, hx⟩ => ⟨e, he, hy, hx⟩, fun ⟨e, he, hy, hx⟩ => ⟨hy, e, he, hx⟩⟩
  have hcard := aux_bfs_explore_cap h
  have hK : T.card ≤ K ^ 2 := aux_bfs_collision_tests_card (by omega) (by omega) t.history
  change μ (H ∩ (⋃ e ∈ T, aux_bfsEdgesPresent {e})) ≤ _
  rw [hs]
  calc
    _ ≤ ∑ e ∈ T, μ (H ∩ aux_bfsEdgesPresent {e}) := measure_biUnion_finset_le _ _
    _ = ∑ _e ∈ T, μ H * ENNReal.ofReal (p : ℝ) := by
      exact Finset.sum_congr rfl fun e he =>
        aux_bfs_cylinder_fresh p hp r e t.history hr (aux_bfs_collision_test_fresh t he)
    _ = (T.card : ENNReal) * ENNReal.ofReal (p : ℝ) * μ H := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ac_rfl
    _ ≤ _ := by gcongr; exact_mod_cast hK

def aux_bfsStateFiber {n : ℕ} (r : Fin n × Fin n) (k K l : ℕ) (s : aux_BfsFrontier n) :
    Set ((Fin n × Fin n) → Bool) :=
  {x | x r = true ∧ aux_bfsExplore k K x l (aux_bfsInitial r) = some s}

lemma aux_bfs_reachable_finite {n : ℕ} (r : Fin n × Fin n) (k K l : ℕ) :
    {s | (aux_bfsStateFiber r k K l s).Nonempty}.Finite := by
  have hr := Set.finite_range (fun x : (Fin n × Fin n) → Bool =>
    aux_bfsExplore k K x l (aux_bfsInitial r))
  have hs : Function.Injective (some : aux_BfsFrontier n → _) := fun _ _ h => Option.some.inj h
  exact (hr.preimage hs.injOn).subset (by rintro s ⟨x, hr, hx⟩; exact ⟨x, hx⟩)

noncomputable def aux_bfsStates {n : ℕ} (r : Fin n × Fin n) (k K l : ℕ) : Finset (aux_BfsFrontier n) :=
  (aux_bfs_reachable_finite r k K l).toFinset

lemma aux_bfs_states_mem {n : ℕ} {r : Fin n × Fin n} {k K l : ℕ} {s : aux_BfsFrontier n} :
    s ∈ aux_bfsStates r k K l ↔ (aux_bfsStateFiber r k K l s).Nonempty := by
  simp [aux_bfsStates]

lemma aux_bfs_fibers_disjoint {n : ℕ} (r : Fin n × Fin n) (k K l : ℕ)
    (T : Finset (aux_BfsFrontier n)) :
    (↑T : Set (aux_BfsFrontier n)).PairwiseDisjoint (aux_bfsStateFiber r k K l) := by
  intro a _ b _ hab
  change Disjoint (aux_bfsStateFiber r k K l a) (aux_bfsStateFiber r k K l b)
  rw [Set.disjoint_left]
  intro x hx hy
  exact hab (Option.some.inj (hx.2.symm.trans hy.2))

lemma aux_bfs_fiber_measurable {n : ℕ} (r : Fin n × Fin n) (k K l : ℕ)
    (s : aux_BfsFrontier n) : MeasurableSet (aux_bfsStateFiber r k K l s) :=
  MeasurableSet.of_discrete

lemma aux_bfs_explore_collision_cap {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K l : ℕ) :
    aux_bfsRootLaw p r (aux_bfsCollision r k K l) ≤ (K : ENNReal)^2 * ENNReal.ofReal (p : ℝ) := by
  classical
  let μ := aux_bfsRootLaw p r
  let T := aux_bfsStates r k K l
  let F := aux_bfsStateFiber r k K l
  let C (s : aux_BfsFrontier n) := ⋃ e ∈ aux_bfsCollisionTests (s.seen true) (s.seen false) s.history,
    aux_bfsEdgesPresent {e}
  have hC : aux_bfsCollision r k K l = ⋃ s ∈ T, F s ∩ C s := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, C]
    constructor
    · rintro ⟨hr, s, hs, e, he, hxe⟩
      exact ⟨s, aux_bfs_states_mem.mpr ⟨x, hr, hs⟩, ⟨hr, hs⟩, e, he, by simpa [aux_bfsEdgesPresent]⟩
    · rintro ⟨s, _, hs, e, he, hxe⟩
      exact ⟨hs.1, s, hs.2, e, he, by simpa [aux_bfsEdgesPresent] using hxe⟩
  have : IsProbabilityMeasure μ := aux_bfs_root_probability p hp r
  calc
    μ _ ≤ ∑ s ∈ T, μ (F s ∩ C s) := hC ▸ measure_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ T, ((K : ENNReal)^2 * ENNReal.ofReal (p : ℝ)) * μ (F s) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨x, hx⟩ := aux_bfs_states_mem.mp hs
      have h := aux_bfs_fiber_collision_cap p hp r k K l hx.2
      rw [← aux_bfs_explore_fiber r hx.2] at h
      exact h
    _ = ((K : ENNReal)^2 * ENNReal.ofReal (p : ℝ)) * μ (⋃ s ∈ T, F s) := by
      rw [measure_biUnion_finset (aux_bfs_fibers_disjoint r k K l T)
        (fun s _ => aux_bfs_fiber_measurable r k K l s), Finset.mul_sum]
    _ ≤ _ := mul_le_of_le_one_right' prob_le_one

lemma aux_bfs_explore_count_le {n k K l : ℕ} {s t : aux_BfsFrontier n}
    {x : (Fin n × Fin n) → Bool}
    (h : aux_bfsExplore k K x l s = some t) :
    t.count.length ≤ s.count.length + l := by
  induction l generalizing s with
  | zero =>
    simp only [aux_bfsExplore] at h
    split at h
    · cases h
      simp
    · contradiction
  | succ l ih =>
    simp only [aux_bfsExplore] at h
    split at h
    · split at h
      · cases h
        omega
      · split at h
        · have hl := ih h
          simp [aux_bfsAdvance] at hl
          omega
        · cases h
          omega
    · contradiction

lemma aux_bfs_seen_total_advance {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (tail : List (aux_BfsVertex n)) (children : Finset (Fin n))
    (hchildren : children ⊆ aux_bfsCandidates s v) :
    ((aux_bfsAdvance s v tail children).seen true).card +
        ((aux_bfsAdvance s v tail children).seen false).card =
      (s.seen true).card + (s.seen false).card + children.card := by
  rw [aux_bfs_seen_card_advance _ _ _ _ hchildren, aux_bfs_seen_card_advance _ _ _ _ hchildren]
  cases h : v.side <;> simp <;> omega

lemma aux_bfs_one_count {n k K : ℕ} {s t : aux_BfsFrontier n}
    {x : (Fin n × Fin n) → Bool} (h : aux_bfsExplore k K x 1 s = some t) :
    t.count = s.count ∨
      ∃ v tail, s.queue = v :: tail ∧ v.depth < k ∧ t = aux_bfsAdvance s v tail (aux_bfsChildren s v x) := by
  simp only [aux_bfsExplore] at h
  split at h
  · split at h
    · exact Or.inl (by cases h; rfl)
    · next v tail hq =>
      split at h
      · next hv =>
        split at h
        · cases h
          exact Or.inr ⟨v, tail, hq, hv, rfl⟩
        · contradiction
      · exact Or.inl (by cases h; rfl)
  · contradiction

lemma aux_bfs_one_exists {n k K : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (tail : List (aux_BfsVertex n)) (x : (Fin n × Fin n) → Bool)
    (hq : s.queue = v :: tail) (hk : v.depth < k)
    (hK : (s.seen true).card + (s.seen false).card + (aux_bfsChildren s v x).card ≤ K) :
    aux_bfsExplore k K x 1 s = some (aux_bfsAdvance s v tail (aux_bfsChildren s v x)) := by
  have hbefore : (s.seen true).card + (s.seen false).card ≤ K := by omega
  simp only [aux_bfsExplore, hbefore, ↓reduceIte, hq, hk]
  rw [aux_bfs_seen_total_advance s v tail (aux_bfsChildren s v x) (Finset.filter_subset _ _)]
  exact if_pos hK

def aux_bfsShapeEvent {n : ℕ} (r : Fin n × Fin n) (k K : ℕ) (g : List ℕ) :
    Set ((Fin n × Fin n) → Bool) :=
  {x | ∃ s, x ∈ aux_bfsStateFiber r k K g.length s ∧ s.count = g}

lemma aux_bfs_shape_step {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K : ℕ) (g : List ℕ) (j N : ℕ)
    (hshape : ∀ s, (aux_bfsStateFiber r k K g.length s).Nonempty → s.count = g →
      ∃ v tail, s.queue = v :: tail ∧ v.depth < k ∧
        (s.seen true).card + (s.seen false).card + j ≤ K ∧ (aux_bfsCandidates s v).card = N) :
    aux_bfsRootLaw p r (aux_bfsShapeEvent r k K (g ++ [j])) =
      aux_bfsRootLaw p r (aux_bfsShapeEvent r k K g) * ProbabilityTheory.binomial N p {j} := by
  classical
  let F := aux_bfsStateFiber r k K g.length
  let T := (aux_bfsStates r k K g.length).filter fun s => s.count = g
  let E (s : aux_BfsFrontier n) : Set ((Fin n × Fin n) → Bool) :=
    {x | ∃ v tail, s.queue = v :: tail ∧ (aux_bfsChildren s v x).card = j}
  have hT (s : aux_BfsFrontier n) : s ∈ T ↔ (F s).Nonempty ∧ s.count = g := by
    simp [T, F, aux_bfs_states_mem]
  have hbase : aux_bfsShapeEvent r k K g = ⋃ s ∈ T, F s := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨s, hx, hs⟩ => ⟨s, (hT s).mpr ⟨⟨x, hx⟩, hs⟩, hx⟩,
      fun ⟨s, hs, hx⟩ => ⟨s, hx, ((hT s).mp hs).2⟩⟩
  have hnext : aux_bfsShapeEvent r k K (g ++ [j]) = ⋃ s ∈ T, F s ∩ E s := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨t, ⟨hx, ht⟩, hcount⟩
      simp only [List.length_append, List.length_singleton] at ht
      rw [aux_bfs_explore_succ_right] at ht
      cases hs : aux_bfsExplore k K x g.length (aux_bfsInitial r) with
      | none => simp [hs] at ht
      | some s =>
        have hstep : aux_bfsExplore k K x 1 s = some t := by simpa [hs] using ht
        rcases aux_bfs_one_count hstep with h | ⟨v, tail, hq, _, rfl⟩
        · have hlen := aux_bfs_explore_count_le hs
          have he := congrArg List.length (hcount.symm.trans h)
          simp [aux_bfsInitial] at hlen
          simp at he
          omega
        · have hpair := List.append_inj' hcount (by simp : [(aux_bfsChildren s v x).card].length = [j].length)
          exact ⟨s, (hT s).mpr ⟨⟨x, hx, hs⟩, hpair.1⟩, ⟨hx, hs⟩,
            v, tail, hq, List.singleton_inj.mp hpair.2⟩
    · rintro ⟨s, ht, hx, v, tail, hq, hj⟩
      obtain ⟨_, _, hq', hk, hK, _⟩ := hshape s ((hT s).mp ht).1 ((hT s).mp ht).2
      rw [hq] at hq'
      obtain ⟨rfl, rfl⟩ := List.cons.inj hq'
      have ho := aux_bfs_one_exists s v tail x hq hk (hj.symm ▸ hK)
      refine ⟨aux_bfsAdvance s v tail (aux_bfsChildren s v x), ⟨hx.1, ?_⟩, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        rw [aux_bfs_explore_succ_right, hx.2]
        exact ho
      · simp [aux_bfsAdvance, ((hT s).mp ht).2, hj]
  rw [hbase, hnext]
  apply aux_bfs_shape_step_mass _ T F E _
    (fun s _ => aux_bfs_fiber_measurable r k K g.length s) (fun _ _ => MeasurableSet.of_discrete)
    (aux_bfs_fibers_disjoint r k K g.length T)
  intro s hs
  obtain ⟨⟨x, hx⟩, hg⟩ := (hT s).mp hs
  obtain ⟨v, tail, hq, _, _, hN⟩ := hshape s ⟨x, hx⟩ hg
  have hset : E s = {x | (aux_bfsChildren s v x).card = j} := by
    ext y
    simp [E, hq]
  have hroot : (r, true) ∈ s.history := (aux_bfs_explore_history hx.2).subset (by simp [aux_bfsInitial])
  obtain ⟨hm, hw, hd, he, _, hv⟩ := aux_bfs_explore_ok hx.2 (aux_bfs_initial_ok r)
  have hf : v.label ∉ s.done v.side := (hv v (hq ▸ List.mem_cons_self)).2
  change aux_bfsRootLaw p r (aux_bfsStateFiber r k K g.length s ∩ E s) =
    aux_bfsRootLaw p r (aux_bfsStateFiber r k K g.length s) * _
  rw [hset, show aux_bfsStateFiber r k K g.length s = aux_bfsCylinder s.history from
    aux_bfs_explore_fiber r hx.2, aux_bfs_cylinder_reveal, ← hN]
  exact aux_bfs_candidate_mass p hp r _ s v s.history ⟨hm, hw⟩ hroot hd hf he j

structure aux_BfsShapeState where
  queue : List (Bool × ℕ)
  seen : Bool → ℕ

def aux_bfsEraseLabels {n : ℕ} (s : aux_BfsFrontier n) : aux_BfsShapeState :=
  ⟨aux_bfsQueueShape s.queue, fun b => (s.seen b).card⟩

def aux_bfsInitialShape : aux_BfsShapeState :=
  ⟨[(true, 0), (false, 0)], fun _ => 1⟩

def aux_bfsShapeAdvance (s : aux_BfsShapeState) (v : Bool × ℕ)
    (tail : List (Bool × ℕ)) (j : ℕ) : aux_BfsShapeState :=
  ⟨tail ++ List.replicate j (!v.1, v.2+1), fun b => s.seen b + if b = v.1 then 0 else j⟩

def aux_bfsReplay (k K : ℕ) : List ℕ → aux_BfsShapeState → Option aux_BfsShapeState
  | [], s => if s.seen true + s.seen false ≤ K then some s else none
  | a :: g, s =>
    if s.seen true + s.seen false ≤ K then
      match s.queue with
      | [] => none
      | v :: tail =>
        if v.2 < k then aux_bfsReplay k K g (aux_bfsShapeAdvance s v tail a) else none
    else none

lemma aux_bfs_initial_erase_labels {n : ℕ} (r : Fin n × Fin n) :
    aux_bfsEraseLabels (aux_bfsInitial r) = aux_bfsInitialShape := by
  unfold aux_bfsEraseLabels aux_bfsInitialShape
  congr
  funext b
  cases b <;> simp [aux_bfsInitial]

lemma aux_bfs_advance_erase_labels {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (tail : List (aux_BfsVertex n)) (children : Finset (Fin n))
    (hc : children ⊆ aux_bfsCandidates s v) :
    aux_bfsEraseLabels (aux_bfsAdvance s v tail children) =
      aux_bfsShapeAdvance (aux_bfsEraseLabels s) (v.side, v.depth) (aux_bfsQueueShape tail) children.card := by
  unfold aux_bfsEraseLabels aux_bfsShapeAdvance
  congr
  · exact aux_bfs_advance_queue_shape _ _ _ _
  · funext b
    exact aux_bfs_seen_card_advance _ _ _ _ hc b

lemma aux_bfs_explore_count_prefix {n k K l : ℕ} {s t : aux_BfsFrontier n}
    {x : (Fin n × Fin n) → Bool} (h : aux_bfsExplore k K x l s = some t) :
    s.count <+: t.count := by
  induction l generalizing s with
  | zero =>
    simp only [aux_bfsExplore] at h
    split at h
    · cases h
      exact List.prefix_refl _
    · contradiction
  | succ l ih =>
    simp only [aux_bfsExplore] at h
    split at h
    · split at h
      · cases h
        exact List.prefix_refl _
      · split at h
        · exact (List.prefix_append _ _).trans (ih h)
        · cases h
          exact List.prefix_refl _
    · contradiction

lemma aux_bfs_explore_replay {n k K : ℕ} (g : List ℕ) {s t : aux_BfsFrontier n}
    {x : (Fin n × Fin n) → Bool} (h : aux_bfsExplore k K x g.length s = some t)
    (hg : t.count = s.count ++ g) :
    aux_bfsReplay k K g (aux_bfsEraseLabels s) = some (aux_bfsEraseLabels t) := by
  induction g generalizing s with
  | nil =>
    simp only [List.length_nil, aux_bfsExplore] at h
    split at h
    · next hK =>
      cases h
      simp [aux_bfsReplay, aux_bfsEraseLabels, hK]
    · contradiction
  | cons a g ih =>
    simp only [List.length_cons, aux_bfsExplore] at h
    unfold aux_bfsReplay
    change (if (s.seen true).card + (s.seen false).card ≤ K then
      (match aux_bfsQueueShape s.queue with
        | [] => none
        | v :: tail => if v.2 < k then aux_bfsReplay k K g
          (aux_bfsShapeAdvance (aux_bfsEraseLabels s) v tail a) else none) else none) = _
    split at h
    next hK =>
      rw [if_pos hK]
      split at h
      · cases h
        have he := congrArg List.length hg
        simp at he
      · next v tail hq =>
        have hqs : aux_bfsQueueShape s.queue = (v.side, v.depth) :: aux_bfsQueueShape tail := by
          rw [hq]; rfl
        rw [hqs]
        split at h
        · next hk =>
          have ht := aux_bfs_explore_count_prefix h
          change s.count ++ [(aux_bfsChildren s v x).card] <+: t.count at ht
          rw [hg, List.prefix_append_right_inj, List.singleton_prefix_cons_iff] at ht
          simp only [hk, ↓reduceIte]
          rw [← ht, ← aux_bfs_advance_erase_labels s v tail (aux_bfsChildren s v x) (Finset.filter_subset _ _)]
          apply ih h
          simp [aux_bfsAdvance, hg, List.append_assoc, ht]
        · cases h
          have he := congrArg List.length hg
          simp at he
    next hK => contradiction

lemma aux_bfs_replay_append (k K : ℕ) (g h : List ℕ) (s : aux_BfsShapeState) :
    aux_bfsReplay k K (g ++ h) s =
      (aux_bfsReplay k K g s).bind (aux_bfsReplay k K h) := by
  induction g generalizing s with
  | nil =>
    by_cases hK : s.seen true + s.seen false ≤ K
    · simp [aux_bfsReplay, hK]
    · cases h <;> simp [aux_bfsReplay, hK]
  | cons a g ih =>
    by_cases hK : s.seen true + s.seen false ≤ K
    · cases hq : s.queue with
      | nil => simp [aux_bfsReplay, hK, hq]
      | cons v tail =>
        by_cases hk : v.2 < k
        · simpa only [List.cons_append, aux_bfsReplay, hK, ↓reduceIte, hq, hk] using
            ih (aux_bfsShapeAdvance s v tail a)
        · simp [aux_bfsReplay, hK, hq, hk]
    · simp [aux_bfsReplay, hK]

lemma aux_bfs_replay_one {k K j : ℕ} {s t : aux_BfsShapeState}
    (h : aux_bfsReplay k K [j] s = some t) :
    ∃ v tail, s.queue = v :: tail ∧ v.2 < k ∧ s.seen true + s.seen false + j ≤ K := by
  simp only [aux_bfsReplay] at h
  split at h
  · split at h
    · contradiction
    · next v tail hq =>
      split at h
      · next hk =>
        split at h
        · next hK =>
          refine ⟨v, tail, hq, hk, ?_⟩
          simp only [aux_bfsShapeAdvance] at hK
          cases hb : v.1 <;> simp [hb] at hK <;> omega
        · contradiction
      · contradiction
  · contradiction

lemma aux_bfs_planned_step {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K : ℕ) (g : List ℕ) (j : ℕ) {s t : aux_BfsShapeState}
    (h₁ : aux_bfsReplay k K g aux_bfsInitialShape = some s)
    (h₂ : aux_bfsReplay k K [j] s = some t)
    {v : Bool × ℕ} {tail : List (Bool × ℕ)} (hq : s.queue = v :: tail) :
    aux_bfsRootLaw p r (aux_bfsShapeEvent r k K (g ++ [j])) =
      aux_bfsRootLaw p r (aux_bfsShapeEvent r k K g) *
        ProbabilityTheory.binomial (n - s.seen (!v.1)) p {j} := by
  obtain ⟨u, rest, hu, hk, hK⟩ := aux_bfs_replay_one h₂
  rw [hq] at hu
  obtain ⟨rfl, rfl⟩ := List.cons.inj hu
  apply aux_bfs_shape_step p hp r k K g j _
  rintro f ⟨x, hx⟩ hg
  have hf := aux_bfs_explore_replay g hx.2 (by simpa [aux_bfsInitial] using hg)
  rw [aux_bfs_initial_erase_labels, h₁] at hf
  have he : s = aux_bfsEraseLabels f := Option.some.inj hf
  have hqueue : aux_bfsQueueShape f.queue = v :: tail := by
    change (aux_bfsEraseLabels f).queue = _
    rw [← he, hq]
  cases hqf : f.queue with
  | nil => simp [aux_bfsQueueShape, hqf] at hqueue
  | cons w ws =>
    have hv : (w.side, w.depth) = v := (List.cons.inj (by simpa [aux_bfsQueueShape, hqf] using hqueue)).1
    have hdepth : w.depth = v.2 := congrArg Prod.snd hv
    refine ⟨w, ws, rfl, hdepth.symm ▸ hk, ?_, ?_⟩
    · simpa [he, aux_bfsEraseLabels] using hK
    · simp [aux_bfsCandidates, Finset.card_sdiff_of_subset (Finset.subset_univ _), he, aux_bfsEraseLabels, ← hv]

lemma aux_bfs_shape_empty_mass {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K : ℕ) (hK : 2 ≤ K) :
    aux_bfsRootLaw p r (aux_bfsShapeEvent r k K []) = 1 := by
  have hs : aux_bfsShapeEvent r k K [] = aux_bfsEdgesPresent {r} := by
    ext x
    constructor
    · rintro ⟨s, hx, _⟩
      simpa [aux_bfsEdgesPresent] using hx.1
    · intro hx
      refine ⟨aux_bfsInitial r, ⟨by simpa [aux_bfsEdgesPresent] using hx, ?_⟩, rfl⟩
      simpa [aux_bfsExplore, aux_bfsInitial, aux_bfsStateFiber] using (show 1 < K from hK)
  rw [hs, aux_bfsRootLaw, ProbabilityTheory.cond_apply (aux_bfs_edges_present_measurable _),
    Set.inter_self, aux_bfs_edges_present_mass, Finset.card_singleton, pow_one,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]

def aux_bfsShapeTrials (k K : ℕ) (g : List ℕ) (i n : ℕ) : ℕ :=
  let s := (aux_bfsReplay k K (g.take i) aux_bfsInitialShape).getD aux_bfsInitialShape
  n - s.seen (!(s.queue.headD (false, 0)).1)

lemma aux_bfs_replay_prefix {k K : ℕ} {g : List ℕ} {s t : aux_BfsShapeState}
    (h : aux_bfsReplay k K g s = some t) (i : ℕ) :
    ∃ u, aux_bfsReplay k K (g.take i) s = some u := by
  have h' := h
  rw [← List.take_append_drop i g, aux_bfs_replay_append] at h'
  cases hi : aux_bfsReplay k K (g.take i) s with
  | none => rw [hi] at h'; contradiction
  | some u => exact ⟨u, rfl⟩

lemma aux_bfs_plan_prefix_step {k K : ℕ} {g : List ℕ} {t : aux_BfsShapeState}
    (h : aux_bfsReplay k K g aux_bfsInitialShape = some t) {i : ℕ} (hi : i < g.length) :
    ∃ s t v tail, aux_bfsReplay k K (g.take i) aux_bfsInitialShape = some s ∧
      aux_bfsReplay k K [g[i]] s = some t ∧ s.queue = v :: tail := by
  obtain ⟨s, hs⟩ := aux_bfs_replay_prefix h i
  obtain ⟨t, ht⟩ := aux_bfs_replay_prefix h (i+1)
  rw [List.take_succ_eq_append_getElem hi, aux_bfs_replay_append, hs] at ht
  obtain ⟨v, tail, hq, _, _⟩ := aux_bfs_replay_one ht
  exact ⟨s, t, v, tail, hs, ht, hq⟩

lemma aux_bfs_shape_trials_bounds {k K : ℕ} {g : List ℕ} {t : aux_BfsShapeState}
    (h : aux_bfsReplay k K g aux_bfsInitialShape = some t) {i : ℕ} (hi : i < g.length) (n : ℕ) :
    n - K ≤ aux_bfsShapeTrials k K g i n ∧ aux_bfsShapeTrials k K g i n ≤ n := by
  obtain ⟨s, t, v, tail, hs, ht, hq⟩ := aux_bfs_plan_prefix_step h hi
  obtain ⟨w, ws, hw, _, hsize⟩ := aux_bfs_replay_one ht
  rw [hq] at hw
  rcases List.cons.inj hw with ⟨rfl, rfl⟩
  have hcap : s.seen (!v.1) ≤ K := by
    cases hb : v.1 <;> simp <;> omega
  simp only [aux_bfsShapeTrials, hs, Option.getD_some, hq, List.headD_cons]
  omega

lemma aux_bfs_shape_product {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K : ℕ) (g : List ℕ) {t : aux_BfsShapeState}
    (h : aux_bfsReplay k K g aux_bfsInitialShape = some t) (hK : 2 ≤ K) :
    aux_bfsRootLaw p r (aux_bfsShapeEvent r k K g) =
      ∏ i ∈ Finset.range g.length,
        ProbabilityTheory.binomial (aux_bfsShapeTrials k K g i n) p {g[i]?.getD 0} := by
  let E (i : ℕ) := aux_bfsShapeEvent r k K (g.take i)
  let w (i : ℕ) := ProbabilityTheory.binomial (aux_bfsShapeTrials k K g i n) p {g[i]?.getD 0}
  have h₀ : aux_bfsRootLaw p r (E 0) = 1 := aux_bfs_shape_empty_mass p hp r k K hK
  have hstep (i : ℕ) (hi : i < g.length) :
      aux_bfsRootLaw p r (E (i+1)) = aux_bfsRootLaw p r (E i) * w i := by
    obtain ⟨s, t, v, tail, hs, ht, hq⟩ := aux_bfs_plan_prefix_step h hi
    simp only [E, w, List.take_succ_eq_append_getElem hi, aux_bfsShapeTrials, hs,
      Option.getD_some, hq, List.headD_cons, List.getElem?_eq_getElem hi]
    exact aux_bfs_planned_step p hp r k K (g.take i) g[i] hs ht hq
  simpa [E] using aux_bfs_chain_mass (aux_bfsRootLaw p r) E w h₀ hstep

/-- The root of the planned vertex, recovered from its side and depth. -/
def aux_bfsShapeOrigin (k K : ℕ) (g : List ℕ) (i : ℕ) : Bool :=
  let s := (aux_bfsReplay k K (g.take i) aux_bfsInitialShape).getD aux_bfsInitialShape
  let v := s.queue.headD (false, 0)
  aux_bfsPathMan v.1 v.2

/-- Within each root tree, the offspring counts are read in breadth-first order. -/
def aux_bfsShapeCoordinate (k K : ℕ) (g : List ℕ) (i : ℕ) : Bool × ℕ :=
  let b := aux_bfsShapeOrigin k K g i
  (b, ((Finset.range i).filter fun j => aux_bfsShapeOrigin k K g j = b).card)

lemma aux_bfs_shape_coordinate_injective (k K : ℕ) (g : List ℕ) :
    Function.Injective (aux_bfsShapeCoordinate k K g) := by
  intro i j he
  have hs : aux_bfsShapeOrigin k K g i = aux_bfsShapeOrigin k K g j := congrArg Prod.fst he
  have ht : ∀ {a b}, a < b → aux_bfsShapeOrigin k K g a = aux_bfsShapeOrigin k K g b →
      (aux_bfsShapeCoordinate k K g a).2 < (aux_bfsShapeCoordinate k K g b).2 := by
    intro a b hab hb
    change ((Finset.range a).filter fun j => aux_bfsShapeOrigin k K g j = _).card <
      ((Finset.range b).filter fun j => aux_bfsShapeOrigin k K g j = _).card
    rw [← hb]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [hab], by simp⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨hx.1.trans hab, hx.2⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact (ne_of_lt (ht h hs) (congrArg Prod.snd he)).elim
  · rfl
  · exact (ne_of_lt (ht h hs.symm) (congrArg Prod.snd he.symm)).elim

noncomputable def aux_poissonBfsLaw (c : NNReal) : Measure (Bool × ℕ → ℕ) :=
  Measure.infinitePi fun _ => ProbabilityTheory.poissonMeasure c

def aux_poissonBfsShape (k K : ℕ) (g : List ℕ) : Set (Bool × ℕ → ℕ) :=
  {N | ∀ i : Fin g.length, N (aux_bfsShapeCoordinate k K g i) = g[i]}

lemma aux_poisson_bfs_shape_mass (c : NNReal) (k K : ℕ) (g : List ℕ) :
    aux_poissonBfsLaw c (aux_poissonBfsShape k K g) =
      ∏ i ∈ Finset.range g.length, ProbabilityTheory.poissonMeasure c {g[i]?.getD 0} := by
  let f (i : Fin g.length) := aux_bfsShapeCoordinate k K g i
  let S : Set (Fin g.length → ℕ) := Set.univ.pi fun i => {g[i]}
  have hf : Function.Injective f := (aux_bfs_shape_coordinate_injective k K g).comp Fin.val_injective
  have hm : Measurable (fun (N : Bool × ℕ → ℕ) i => N (f i)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmap := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Bool × ℕ => ProbabilityTheory.poissonMeasure c) hf
  rw [Measure.infinitePi_eq_pi (ι := Fin g.length)] at hmap
  have hpre : aux_poissonBfsShape k K g = (fun (N : Bool × ℕ → ℕ) i => N (f i)) ⁻¹' S := by
    ext N
    simp [aux_poissonBfsShape, S, f]
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_singleton _
  rw [hpre, ← Measure.map_apply hm hS, aux_poissonBfsLaw, hmap, show S = _ from rfl, Measure.pi_pi]
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by simp

lemma aux_bfs_truncated_law (k K : ℕ) (g : List ℕ) {t : aux_BfsShapeState}
    (hshape : aux_bfsReplay k K g aux_bfsInitialShape = some t) (hK : 2 ≤ K)
    (p : ℕ → unitInterval) (r : ∀ n : ℕ, Fin (n+1) × Fin (n+1)) (c : NNReal) (hc : 0 < c)
    (hp : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ) * (p n : ℝ)) atTop (𝓝 (c : ℝ))) :
    Tendsto (fun n => aux_bfsRootLaw (p n) (r n)
      (aux_bfsShapeEvent (r n) k K g \ aux_bfsCollision (r n) k K g.length)) atTop
      (𝓝 (aux_poissonBfsLaw c (aux_poissonBfsShape k K g))) := by
  let p' (n : ℕ) := p (n-1)
  have hpred : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop (m+1)] with n hn
    omega
  have hadd : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hp' : Tendsto (fun n : ℕ => (n : ℝ) * (p' n : ℝ)) atTop (𝓝 (c : ℝ)) := by
    refine (hp.comp hpred).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have he : n - 1 + 1 = n := by omega
    change (((n - 1 + 1 : ℕ) : ℝ) * (p (n-1) : ℝ)) = (n : ℝ) * (p (n-1) : ℝ)
    rw [he]
  have hp0 : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 0) := by
    simpa [p', Function.comp_def] using (ProbabilityTheory.tendsto_zero_of_tendsto_mul_atTop hp').comp hadd
  have hppos : ∀ᶠ n in atTop, 0 < (p n : ℝ) := by
    filter_upwards [(tendsto_order.1 hp).1 0 (show (0 : ℝ) < (c : ℝ) from hc)] with n hn
    exact pos_of_mul_pos_right hn (by positivity)
  have hbin := aux_bfs_binomial_product_limit (p := p') c K g.length
    (aux_bfsShapeTrials k K g) (fun i => g[i]?.getD 0) hp'
    (fun i hi => .of_forall (aux_bfs_shape_trials_bounds hshape hi))
  have hraw : Tendsto (fun n => aux_bfsRootLaw (p n) (r n) (aux_bfsShapeEvent (r n) k K g))
      atTop (𝓝 (aux_poissonBfsLaw c (aux_poissonBfsShape k K g))) := by
    rw [aux_poisson_bfs_shape_mass]
    refine (hbin.comp hadd).congr' ?_
    filter_upwards [hppos] with n hn
    simpa [Function.comp_def, p'] using (aux_bfs_shape_product (p n) hn (r n) k K g hshape hK).symm
  have hz : Tendsto (fun n => (K : ENNReal)^2 * ENNReal.ofReal (p n : ℝ)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp0
    simpa [Function.comp_def] using ENNReal.Tendsto.const_mul
      (show Tendsto (fun n => ENNReal.ofReal (p n : ℝ)) atTop (𝓝 0) by simpa [Function.comp_def] using h)
      (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top K)))
  apply aux_bfs_shape_sdiff_limit _ _ _ _ _ (fun _ => MeasurableSet.of_discrete) _ hz hraw
  filter_upwards [hppos] with n hn
  exact aux_bfs_explore_collision_cap (p n) hn (r n) k K g.length

lemma aux_bfs_shape_origin_child (side : Bool) (j : ℕ) :
    aux_bfsPathMan (!side) (j+1) = aux_bfsPathMan side j := by
  have h : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases h with h | h
  · have hj : (j+1) % 2 ≠ 0 := by omega
    simp [aux_bfsPathMan, h, hj]
  · have hj : (j+1) % 2 = 0 := by omega
    simp [aux_bfsPathMan, h, hj]

lemma aux_poisson_bfs_streams (c : NNReal) :
    (aux_poissonBfsLaw c).map (MeasurableEquiv.curry Bool ℕ ℕ) =
      Measure.infinitePi fun _ : Bool => Measure.infinitePi fun _ : ℕ => ProbabilityTheory.poissonMeasure c :=
  Measure.infinitePi_map_curry (fun (_ : Bool) (_ : ℕ) => ProbabilityTheory.poissonMeasure c)

lemma aux_bfs_marks_condition {G A : Type*} [MeasurableSpace G] [MeasurableSpace A]
    (μ : Measure A) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : Set G) (hC : MeasurableSet C) (hpos : ν C ≠ 0) :
    MeasurePreserving Prod.fst
      (ProbabilityTheory.cond (μ.prod ν) ((Set.univ : Set A) ×ˢ C)) μ := by
  refine ⟨measurable_fst, ?_⟩
  ext D hD
  have hpre : Prod.fst ⁻¹' D = D ×ˢ (Set.univ : Set G) := by ext ⟨a,g⟩; simp
  rw [Measure.map_apply measurable_fst hD, hpre,
    ProbabilityTheory.cond_apply (MeasurableSet.univ.prod hC),
    show ((Set.univ : Set A) ×ˢ C) ∩ (D ×ˢ (Set.univ : Set G)) = D ×ˢ C by
      ext ⟨a,g⟩; simp [and_comm],
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
  calc
    _ = ((ν C)⁻¹ * ν C) * μ D := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]

lemma aux_bfs_marks_injective {I J : Type*} (e : J ↪ I) :
    MeasurePreserving (fun (x : I → ℝ) j => x (e j))
      (Measure.infinitePi fun _ : I => aux_unitScore)
      (Measure.infinitePi fun _ : J => aux_unitScore) := by
  have := aux_unitScore_probability
  exact ⟨measurable_pi_iff.mpr fun j => measurable_pi_apply (e j),
    Measure.map_infinitePi_infinitePi_of_inj e.injective⟩

lemma aux_bfs_marks_given_graph {G I J : Type*} [MeasurableSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν]
    (C : Set G) (hC : MeasurableSet C) (hpos : ν C ≠ 0) (e : J ↪ I) :
    MeasurePreserving (fun (z : (I → ℝ) × G) j => z.1 (e j))
      (ProbabilityTheory.cond ((Measure.infinitePi fun _ : I => aux_unitScore).prod ν)
        ((Set.univ : Set (I → ℝ)) ×ˢ C))
      (Measure.infinitePi fun _ : J => aux_unitScore) := by
  have := aux_unitScore_probability
  exact (aux_bfs_marks_injective e).comp (aux_bfs_marks_condition _ ν C hC hpos)

lemma aux_bfs_sort_rank_lt {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (v w : Fin n) :
    (Tuple.sort x).symm v < (Tuple.sort x).symm w ↔ x v < x w := by
  have hmono : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    (hmono.lt_iff_lt (a := (Tuple.sort x).symm v) (b := (Tuple.sort x).symm w)).symm

def aux_bfsScoreMessageRelation {n : ℕ} (x y : Fin n → Fin n → ℝ) (A : Admissibility n) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → Prop
  | .inl (m, w), .inr (m', v) => m = m' ∧ A (m, v) ∧ x m v < x m w
  | .inr (m, w), .inl (u, w') => w = w' ∧ A (u, w) ∧ y w u < y w m
  | _, _ => False

lemma aux_bfs_score_message_relation {n : ℕ} (x y : Fin n → Fin n → ℝ) (A : Admissibility n)
    (hx : ∀ m, Function.Injective (x m)) (hy : ∀ w, Function.Injective (y w)) :
    aux_marketMessageRelation (aux_scoreProfile (x,y)) A = aux_bfsScoreMessageRelation x y A := by
  funext e f
  apply propext
  cases e <;> cases f <;> simp [aux_marketMessageRelation, aux_bfsScoreMessageRelation, aux_scoreProfile,
    aux_bfs_sort_rank_lt, hx, hy]

lemma aux_bfs_score_rows_no_ties (n : ℕ) :
    ∀ᵐ x ∂aux_scoreRows n, ∀ m, Function.Injective (x m) := by
  have := aux_unitScore_probability
  have : NullSingletonClass aux_unitScore := ⟨aux_score_singleton_null⟩
  refine ae_all_iff.mpr fun m => ?_
  exact (measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : Fin n => aux_unitScore) m).quasiMeasurePreserving.ae (aux_scores_no_ties aux_unitScore)

lemma aux_bfs_market_score_messages_ae (n : ℕ) (A : Admissibility n) :
    ∀ᵐ xy ∂(aux_scoreRows n).prod (aux_scoreRows n),
      aux_marketMessageRelation (aux_scoreProfile xy) A = aux_bfsScoreMessageRelation xy.1 xy.2 A := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_scoreRows n) := by unfold aux_scoreRows; infer_instance
  filter_upwards [(measurePreserving_fst (μ := aux_scoreRows n) (ν := aux_scoreRows n)).quasiMeasurePreserving.ae (aux_bfs_score_rows_no_ties n),
    (measurePreserving_snd (μ := aux_scoreRows n) (ν := aux_scoreRows n)).quasiMeasurePreserving.ae (aux_bfs_score_rows_no_ties n)] with xy hx hy
  exact aux_bfs_score_message_relation xy.1 xy.2 A hx hy

lemma aux_bfs_message_transport {E D : Type*} (F : D → E) (B : E → E → Prop) (C : D → D → Prop)
    (k : ℕ) (root : D)
    (h : ∀ u ∈ aux_messageReach C root k, ∀ e, B (F u) e ↔ ∃ v, F v = e ∧ C u v) :
    ((aux_messageBounds B k).1 (F root) ↔ (aux_messageBounds C k).1 root) ∧
      ((aux_messageBounds B k).2 (F root) ↔ (aux_messageBounds C k).2 root) := by
  induction k generalizing root with
  | zero => exact ⟨Iff.rfl, Iff.rfl⟩
  | succ k ih =>
    have hr (e : E) := h root (Or.inl rfl) e
    have hf (v : D) (hv : C root v) := ih v fun u hu =>
      h u (Or.inr (Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hu⟩))
    simp only [aux_messageBounds, aux_messageUpdate]
    constructor
    · constructor
      · intro b v hv hc
        exact b (F v) ((hr (F v)).mpr ⟨v, rfl, hv⟩) ((hf v hv).2.mpr hc)
      · intro c e he hb
        obtain ⟨v, rfl, hv⟩ := (hr e).mp he
        exact c v hv ((hf v hv).2.mp hb)
    · constructor
      · intro b v hv hc
        exact b (F v) ((hr (F v)).mpr ⟨v, rfl, hv⟩) ((hf v hv).1.mpr hc)
      · intro c e he hb
        obtain ⟨v, rfl, hv⟩ := (hr e).mp he
        exact c v hv ((hf v hv).1.mp hb)

noncomputable def aux_bfsMessageCode {E : Type*} (B : E → E → Prop) (k : ℕ)
    (r : Bool → E) : Bool → Bool × Bool :=
  fun b => by
    classical
    exact (decide ((aux_messageBounds B k).1 (r b)), decide ((aux_messageBounds B k).2 (r b)))

lemma aux_bfs_message_code_transport {E D : Type*}
    (F : D → E) (B : E → E → Prop) (C : D → D → Prop) (k : ℕ) (r : Bool → D)
    (h : ∀ b u, u ∈ aux_messageReach C (r b) k →
      ∀ e, B (F u) e ↔ ∃ v, F v = e ∧ C u v) :
    aux_bfsMessageCode B k (F ∘ r) = aux_bfsMessageCode C k r := by
  funext b
  obtain ⟨hl, hu⟩ := aux_bfs_message_transport F B C k (r b) (h b)
  unfold aux_bfsMessageCode
  simpa only [Prod.mk.injEq, decide_eq_decide, Function.comp_apply] using And.intro hl hu

def aux_bfsRowsFromMarks {n : ℕ} (x : (Bool × (Fin n × Fin n)) → ℝ) :
    (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) :=
  (fun m w => x (true, (m,w)), fun w m => x (false, (m,w)))

lemma aux_bfs_rows_from_marks_law (n : ℕ) :
    MeasurePreserving (@aux_bfsRowsFromMarks n)
      (Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => aux_unitScore)
      ((aux_scoreRows n).prod (aux_scoreRows n)) := by
  have := aux_unitScore_probability
  let μ := Measure.infinitePi fun _ : Fin n × Fin n => aux_unitScore
  let e := MeasurableEquiv.curry Bool (Fin n × Fin n) ℝ
  let f := MeasurableEquiv.curry (Fin n) (Fin n) ℝ
  have he : MeasurePreserving e
      (Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => aux_unitScore)
      (Measure.infinitePi fun _ : Bool => μ) :=
    ⟨e.measurable, Measure.infinitePi_map_curry (fun (_ : Bool) (_ : Fin n × Fin n) => aux_unitScore)⟩
  have hpair : MeasurePreserving (fun x : Bool → (Fin n × Fin n) → ℝ => (x true, x false))
      (Measure.infinitePi fun _ : Bool => μ) (μ.prod μ) :=
    ⟨(measurable_pi_apply true).prodMk (measurable_pi_apply false),
      Measure.infinitePi_map_eval_prod (by decide)⟩
  have hf : MeasurePreserving f μ (aux_scoreRows n) := by
    have hm := Measure.infinitePi_map_curry (fun (_ _ : Fin n) => aux_unitScore)
    rw [Measure.infinitePi_eq_pi (ι := Fin n)] at hm
    simp_rw [Measure.infinitePi_eq_pi (ι := Fin n)] at hm
    exact ⟨f.measurable, hm⟩
  have hswap : MeasurePreserving (fun (x : (Fin n × Fin n) → ℝ) i => x i.swap) μ μ :=
    ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj Prod.swap_injective⟩
  exact (hf.prod (hf.comp hswap)).comp (hpair.comp he)

set_option maxHeartbeats 800000 in
lemma aux_bfs_marked_market_law (n : ℕ) (p : unitInterval) :
    MeasurePreserving
      (fun z : ((Bool × (Fin n × Fin n) → ℝ) × Admissibility n) =>
        (aux_scoreProfile (aux_bfsRowsFromMarks z.1), z.2))
      ((Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => aux_unitScore).prod
        (Admissibility.law n p)) (marketLaw n p) := by
  have := aux_unitScore_probability
  let I := (Bool × (Fin n × Fin n) → ℝ) × Admissibility n
  let J := ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) × Admissibility n
  let φ : I → J := Prod.map aux_bfsRowsFromMarks id
  let ψ : J → Profile n × Admissibility n := fun z => (aux_scoreProfile z.1, z.2)
  have hφ : MeasurePreserving φ
      ((Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => aux_unitScore).prod (Admissibility.law n p))
      (((aux_scoreRows n).prod (aux_scoreRows n)).prod (Admissibility.law n p)) :=
    (aux_bfs_rows_from_marks_law n).prod (MeasurePreserving.id (Admissibility.law n p))
  have hψ : MeasurePreserving ψ
      (((aux_scoreRows n).prod (aux_scoreRows n)).prod (Admissibility.law n p)) (marketLaw n p) :=
    ⟨((aux_score_profile_measurable n).comp measurable_fst).prodMk measurable_snd, aux_score_market n p⟩
  have he : (fun z : I => (aux_scoreProfile (aux_bfsRowsFromMarks z.1), z.2)) = ψ ∘ φ := rfl
  rw [he]
  exact hψ.comp hφ

lemma aux_bfs_marked_shape_mass {G I J Z : Type*}
    [MeasurableSpace G] [MeasurableSpace Z] (ν : Measure G) [IsProbabilityMeasure ν]
    (C : Set G) (hC : MeasurableSet C) (A : Set Z) (hA : MeasurableSet A)
    (e : G → J ↪ I) (Y : (I → ℝ) × G → Z) (f : (J → ℝ) → Z)
    (hY : Measurable Y) (hf : Measurable f)
    (hlocal : ∀ g ∈ C, ∀ᵐ x ∂Measure.infinitePi (fun _ : I => aux_unitScore),
      Y (x, g) = f (fun j => x (e g j))) :
    ((Measure.infinitePi fun _ : I => aux_unitScore).prod ν) {z | z.2 ∈ C ∧ Y z ∈ A} =
      ν C * (Measure.infinitePi fun _ : J => aux_unitScore) (f ⁻¹' A) := by
  classical
  have := aux_unitScore_probability
  let μ := Measure.infinitePi fun _ : I => aux_unitScore
  let μ' := Measure.infinitePi fun _ : J => aux_unitScore
  let E : Set ((I → ℝ) × G) := {z | z.2 ∈ C ∧ Y z ∈ A}
  have hE : MeasurableSet E := (measurable_snd hC).inter (hY hA)
  have hm (g : G) : μ ((fun x => (x,g)) ⁻¹' E) =
      C.indicator (fun _ => μ' (f ⁻¹' A)) g := by
    by_cases hg : g ∈ C
    · rw [Set.indicator_of_mem hg]
      have heq : ((fun x => (x, g)) ⁻¹' E) =ᵐ[μ]
          (fun (x : I → ℝ) j => x (e g j)) ⁻¹' (f ⁻¹' A) := by
        filter_upwards [hlocal g hg] with x hx
        change (g ∈ C ∧ Y (x,g) ∈ A) ↔ (f (fun j => x (e g j)) ∈ A)
        simp [hg, hx]
      rw [measure_congr heq,
        ← Measure.map_apply (aux_bfs_marks_injective (e g)).measurable (hf hA),
        (aux_bfs_marks_injective (e g)).map_eq]
    · rw [Set.indicator_of_notMem hg]
      have heq : (fun x => (x,g)) ⁻¹' E = ∅ := by ext x; simp [E, hg]
      rw [heq, measure_empty]
  change (μ.prod ν) E = _
  rw [Measure.prod_apply_symm hE]
  simp_rw [hm]
  rw [lintegral_indicator hC, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, mul_comm]

lemma aux_bfs_message_bounds_measurable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
    (B : Ω → E → E → Prop)
    (hB : ∀ e f, MeasurableSet {x | B x e f}) (k : ℕ) :
    (∀ e, MeasurableSet {x | (aux_messageBounds (B x) k).1 e}) ∧
      (∀ e, MeasurableSet {x | (aux_messageBounds (B x) k).2 e}) := by
  have hstep (a : Ω → E → Prop) (ha : ∀ e, MeasurableSet {x | a x e}) (e : E) :
      MeasurableSet {x | aux_messageUpdate (B x) (a x) e} := by
    rw [show {x | aux_messageUpdate (B x) (a x) e} =
      ⋂ f : E, ({x | B x e f} ∩ {x | a x f})ᶜ by
        ext x
        simp [aux_messageUpdate]
        exact forall_congr' fun _ => imp_iff_not_or]
    exact MeasurableSet.iInter fun f => ((hB e f).inter (ha f)).compl
  induction k with
  | zero => simp [aux_messageBounds]
  | succ k ih =>
    exact ⟨hstep (fun x => (aux_messageBounds (B x) k).2) ih.2,
      hstep (fun x => (aux_messageBounds (B x) k).1) ih.1⟩

lemma aux_bfs_measurable_decide {Ω : Type*} [MeasurableSpace Ω] (P : Ω → Prop)
    [DecidablePred P] (h : MeasurableSet {x | P x}) : Measurable (fun x => decide (P x)) := by
  apply measurable_to_countable'
  intro b
  cases b
  · rw [show (fun x => decide (P x)) ⁻¹' {false} = {x | P x}ᶜ by ext x; simp]
    exact h.compl
  · rw [show (fun x => decide (P x)) ⁻¹' {true} = {x | P x} by ext x; simp]
    exact h

lemma aux_bfs_message_code_measurable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
    (B : Ω → E → E → Prop) (hB : ∀ e f, MeasurableSet {x | B x e f}) (k : ℕ)
    (r : Bool → E) : Measurable (fun x => aux_bfsMessageCode (B x) k r) := by
  classical
  have h := aux_bfs_message_bounds_measurable B hB k
  apply measurable_pi_iff.mpr
  intro b
  exact (aux_bfs_measurable_decide _ (h.1 (r b))).prodMk (aux_bfs_measurable_decide _ (h.2 (r b)))

lemma aux_bfs_marked_shape_law {G I J Z : Type*}
    [MeasurableSpace G] [MeasurableSpace Z] (ν : Measure G) [IsProbabilityMeasure ν]
    (C : Set G) (hC : MeasurableSet C) (hpos : ν C ≠ 0)
    (e : G → J ↪ I) (Y : (I → ℝ) × G → Z) (f : (J → ℝ) → Z)
    (hY : Measurable Y) (hf : Measurable f)
    (hlocal : ∀ g ∈ C, ∀ᵐ x ∂Measure.infinitePi (fun _ : I => aux_unitScore),
      Y (x, g) = f (fun j => x (e g j))) :
    (ProbabilityTheory.cond ((Measure.infinitePi fun _ : I => aux_unitScore).prod ν)
      ((Set.univ : Set (I → ℝ)) ×ˢ C)).map Y =
        (Measure.infinitePi fun _ : J => aux_unitScore).map f := by
  have := aux_unitScore_probability
  ext A hA
  rw [Measure.map_apply hY hA, Measure.map_apply hf hA, ProbabilityTheory.cond_apply (MeasurableSet.univ.prod hC),
    Measure.prod_prod, measure_univ, one_mul,
    show ((Set.univ : Set (I → ℝ)) ×ˢ C) ∩ Y ⁻¹' A = {z | z.2 ∈ C ∧ Y z ∈ A} by ext z; simp,
    aux_bfs_marked_shape_mass ν C hC A hA e Y f hY hf hlocal, ← mul_assoc,
    ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]

lemma aux_bfs_marked_message_law {G I J E D : Type*} [MeasurableSpace G]
    [Countable E] [Countable D] (ν : Measure G) [IsProbabilityMeasure ν]
    (C : Set G) (hC : MeasurableSet C) (hpos : ν C ≠ 0)
    (e : G → J ↪ I) (F : G → D → E)
    (B : (I → ℝ) × G → E → E → Prop) (L : (J → ℝ) → D → D → Prop)
    (hB : ∀ a b, MeasurableSet {z | B z a b}) (hL : ∀ a b, MeasurableSet {z | L z a b})
    (k : ℕ) (r : Bool → E) (s : Bool → D)
    (hroot : ∀ g ∈ C, ∀ b, F g (s b) = r b)
    (hloc : ∀ g ∈ C, ∀ᵐ x ∂Measure.infinitePi (fun _ : I => aux_unitScore),
      ∀ b u, u ∈ aux_messageReach (L (fun j => x (e g j))) (s b) k → ∀ a,
        B (x, g) (F g u) a ↔ ∃ v, F g v = a ∧ L (fun j => x (e g j)) u v) :
    (ProbabilityTheory.cond ((Measure.infinitePi fun _ : I => aux_unitScore).prod ν)
      ((Set.univ : Set (I → ℝ)) ×ˢ C)).map (fun z => aux_bfsMessageCode (B z) k r) =
        (Measure.infinitePi fun _ : J => aux_unitScore).map (fun z => aux_bfsMessageCode (L z) k s) := by
  refine aux_bfs_marked_shape_law ν C hC hpos e _ _
    (aux_bfs_message_code_measurable B hB k r) (aux_bfs_message_code_measurable L hL k s) ?_
  intro g hg
  filter_upwards [hloc g hg] with x hx
  have hh : F g ∘ s = r := funext (hroot g hg)
  rw [← hh]
  exact aux_bfs_message_code_transport (F g) (B (x,g)) (L _) k s hx

lemma aux_poisson_pgf (c : NNReal) {q : ℝ} (hq : 0 ≤ q) :
    (∫⁻ n : ℕ, ENNReal.ofReal q ^ n ∂ProbabilityTheory.poissonMeasure c) =
      ENNReal.ofReal (Real.exp ((c : ℝ) * (q - 1))) := by
  have hsum : HasSum (fun n : ℕ => q^n * (Real.exp (-(c : ℝ)) * (c : ℝ)^n / n.factorial))
      (Real.exp ((c : ℝ) * (q - 1))) := by
    have hs := (NormedSpace.expSeries_div_hasSum_exp ((c : ℝ) * q)).mul_left (Real.exp (-(c : ℝ)))
    rw [← Real.exp_eq_exp_ℝ] at hs
    have hval : Real.exp ((c : ℝ) * (q - 1)) = Real.exp (-(c : ℝ)) * Real.exp ((c : ℝ) * q) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he :
        (fun n : ℕ => q^n * (Real.exp (-(c : ℝ)) * (c : ℝ)^n / n.factorial)) =
        (fun n : ℕ => Real.exp (-(c : ℝ)) * (((c : ℝ) * q)^n / n.factorial)) := by
      funext n
      rw [mul_pow]
      ring
    rw [he, hval]
    exact hs
  have hnonneg (n : ℕ) : 0 ≤ q^n * (Real.exp (-(c : ℝ)) * (c : ℝ)^n / n.factorial) := by positivity
  rw [lintegral_countable', ← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable]
  congr with n : 1
  rw [ProbabilityTheory.poissonMeasure_singleton, ← ENNReal.ofReal_pow hq, ENNReal.ofReal_mul (pow_nonneg hq _)]

noncomputable def aux_poissonChildLaw (b : unitInterval) : Measure (ℝ × Bool) :=
  aux_unitScore.prod (ProbabilityTheory.bernoulliMeasure true false b)

def aux_poissonChildBlocks (x : ℝ) : Set (ℝ × Bool) :=
  Set.Iio x ×ˢ {true}

lemma aux_poisson_child_block_mass (b x : unitInterval) :
    aux_poissonChildLaw b (aux_poissonChildBlocks x) = ENNReal.ofReal ((x : ℝ) * (b : ℝ)) := by
  have hs : aux_unitScore (Set.Iio (x : ℝ)) = ENNReal.ofReal (x : ℝ) := by
    simpa [aux_scoreAcceptable, aux_effectiveScore] using aux_score_acceptable_mass (some x)
  rw [aux_poissonChildLaw, aux_poissonChildBlocks, Measure.prod_prod, hs, ENNReal.ofReal_mul x.2.1]
  congr
  simp [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal_of_nonneg b.2.1]
  rfl

lemma aux_poisson_child_no_block (b x : unitInterval) :
    aux_poissonChildLaw b (aux_poissonChildBlocks x)ᶜ =
      ENNReal.ofReal (1 - (x : ℝ) * (b : ℝ)) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonChildLaw b) := by unfold aux_poissonChildLaw; infer_instance
  have hm : MeasurableSet (aux_poissonChildBlocks x) := measurableSet_Iio.prod (measurableSet_singleton _)
  rw [prob_compl_eq_one_sub hm, aux_poisson_child_block_mass, ENNReal.ofReal_sub 1 (mul_nonneg x.2.1 b.2.1), ENNReal.ofReal_one]

def aux_poissonNoBlock (m : ℕ) (x : ℝ) : Set (ℕ → ℝ × Bool) :=
  {z | ∀ i < m, z i ∉ aux_poissonChildBlocks x}

lemma aux_poisson_no_block_measurable (m : ℕ) (x : ℝ) :
    MeasurableSet (aux_poissonNoBlock m x) := by
  have he : aux_poissonNoBlock m x = (↑(Finset.range m) : Set ℕ).pi
      (fun _ => (aux_poissonChildBlocks x)ᶜ) := by
    ext z
    simp [aux_poissonNoBlock]
  rw [he]
  exact MeasurableSet.pi (Finset.range m).finite_toSet.countable
    (fun _ _ => (measurableSet_Iio.prod (measurableSet_singleton _)).compl)

lemma aux_poisson_no_block_mass (b x : unitInterval) (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => aux_poissonChildLaw b) (aux_poissonNoBlock m x) =
      ENNReal.ofReal (1 - (x : ℝ) * (b : ℝ)) ^ m := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonChildLaw b) := by unfold aux_poissonChildLaw; infer_instance
  have he : aux_poissonNoBlock m x = (↑(Finset.range m) : Set ℕ).pi
      (fun _ => (aux_poissonChildBlocks x)ᶜ) := by
    ext z
    simp [aux_poissonNoBlock]
  have hm : MeasurableSet (aux_poissonChildBlocks x) := measurableSet_Iio.prod (measurableSet_singleton _)
  rw [he, Measure.infinitePi_pi _ (fun _ _ => hm.compl)]
  simp [aux_poisson_child_no_block]

def aux_poissonParentAccepts (x : ℝ) : Set (ℕ × (ℕ → ℝ × Bool)) :=
  {z | z.2 ∈ aux_poissonNoBlock z.1 x}

lemma aux_poisson_parent_accepts_measurable (x : ℝ) :
    MeasurableSet (aux_poissonParentAccepts x) := by
  rw [show aux_poissonParentAccepts x =
      ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ aux_poissonNoBlock m x by ext ⟨m,z⟩; simp [aux_poissonParentAccepts]]
  exact MeasurableSet.iUnion fun m => (measurableSet_singleton m).prod (aux_poisson_no_block_measurable m x)

lemma aux_poisson_parent_accepts_mass (c : NNReal) (b x : unitInterval) :
    ((ProbabilityTheory.poissonMeasure c).prod (Measure.infinitePi fun _ : ℕ => aux_poissonChildLaw b))
      (aux_poissonParentAccepts x) = ENNReal.ofReal (Real.exp (-(c : ℝ) * (x : ℝ) * (b : ℝ))) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonChildLaw b) := by unfold aux_poissonChildLaw; infer_instance
  rw [Measure.prod_apply (aux_poisson_parent_accepts_measurable (x : ℝ))]
  simp_rw [show ∀ m : ℕ, Prod.mk m ⁻¹' aux_poissonParentAccepts (x : ℝ) = aux_poissonNoBlock m x from
      fun _ => rfl, aux_poisson_no_block_mass]
  have hx : 0 ≤ 1 - (x : ℝ) * (b : ℝ) := sub_nonneg.mpr (mul_le_one₀ x.2.2 b.2.1 b.2.2)
  rw [aux_poisson_pgf c hx]
  congr 2
  ring

def aux_poissonNewMessage : Set (ℝ × ℕ × (ℕ → ℝ × Bool)) :=
  {z | z.2 ∈ aux_poissonParentAccepts z.1}

lemma aux_poisson_new_message_measurable : MeasurableSet aux_poissonNewMessage := by
  have he : aux_poissonNewMessage = ⋂ i : ℕ,
      ({z : ℝ × ℕ × (ℕ → ℝ × Bool) | i < z.2.1} ∩
        {z | (z.2.2 i).1 < z.1 ∧ (z.2.2 i).2 = true})ᶜ := by
    ext z
    simp [aux_poissonNewMessage, aux_poissonParentAccepts, aux_poissonNoBlock, aux_poissonChildBlocks,
      not_and]
    exact forall_congr' fun i => by rw [imp_iff_not_or, not_lt]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.compl
  have hn : Measurable (fun z : ℝ × ℕ × (ℕ → ℝ × Bool) => z.2.1) := measurable_fst.comp measurable_snd
  have hc : Measurable (fun z : ℝ × ℕ × (ℕ → ℝ × Bool) => z.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  exact (hn measurableSet_Ioi).inter
    ((measurableSet_lt (measurable_fst.comp hc) measurable_fst).inter
      ((measurable_snd.comp hc) (measurableSet_singleton _)))

lemma aux_poisson_new_message_mass (c : NNReal) (b : unitInterval) :
    (aux_unitScore.prod
      ((ProbabilityTheory.poissonMeasure c).prod (Measure.infinitePi fun _ : ℕ => aux_poissonChildLaw b)))
        aux_poissonNewMessage =
      ENNReal.ofReal (aux_poissonResponse (c : ℝ) (b : ℝ)) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonChildLaw b) := by unfold aux_poissonChildLaw; infer_instance
  rw [Measure.prod_apply aux_poisson_new_message_measurable]
  simp_rw [show ∀ x : ℝ, Prod.mk x ⁻¹' aux_poissonNewMessage = aux_poissonParentAccepts x from fun _ => rfl]
  have hea : ∀ᵐ x ∂aux_unitScore, x ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  rw [lintegral_congr_ae (g := fun x => ENNReal.ofReal (Real.exp (-(c : ℝ) * x * (b : ℝ))))
    (hea.mono (fun x hx => aux_poisson_parent_accepts_mass c b ⟨x,hx⟩))]
  have hcont : Continuous (fun x : ℝ => Real.exp (-(c : ℝ) * x * (b : ℝ))) := by fun_prop
  exact (ofReal_integral_eq_lintegral_ofReal (hcont.continuousOn.integrableOn_compact isCompact_Icc)
    (ae_of_all _ fun x => (Real.exp_pos _).le)).symm

noncomputable def aux_poissonNodeLaw (c : NNReal) : Measure (ℝ × ℝ × ℕ) :=
  aux_unitScore.prod (aux_unitScore.prod (ProbabilityTheory.poissonMeasure c))

noncomputable def aux_poissonMarkedTree (c : NNReal) : Measure (List ℕ → ℝ × ℝ × ℕ) :=
  Measure.infinitePi fun _ => aux_poissonNodeLaw c

noncomputable def aux_poissonTreeMessage (X : List ℕ → ℝ × ℝ × ℕ) : ℕ → Bool → Bool
  | 0, b => b
  | k+1, b => by
    classical
    exact decide (∀ i < (X []).2.2,
      ¬ ((X [i]).1 < (X []).2.1 ∧ aux_poissonTreeMessage (fun s => X (i :: s)) k (!b) = true))

lemma aux_poisson_tree_message_measurable (k : ℕ) (b : Bool) :
    Measurable (fun X => aux_poissonTreeMessage X k b) := by
  classical
  induction k generalizing b with
  | zero => simpa only [aux_poissonTreeMessage] using
      (measurable_const : Measurable (fun _ : List ℕ → ℝ × ℝ × ℕ => b))
  | succ k ih =>
    let P (X : List ℕ → ℝ × ℝ × ℕ) := ∀ i < (X []).2.2,
      ¬ ((X [i]).1 < (X []).2.1 ∧ aux_poissonTreeMessage (fun s => X (i :: s)) k (!b) = true)
    have hP : MeasurableSet {X | P X} := by
      rw [show {X | P X} = ⋂ i : ℕ,
        ({X : List ℕ → ℝ × ℝ × ℕ | i < (X []).2.2} ∩
          ({X : List ℕ → ℝ × ℝ × ℕ | (X [i]).1 < (X []).2.1} ∩
            {X | aux_poissonTreeMessage (fun s => X (i :: s)) k (!b) = true}))ᶜ by
        ext X
        simp [P, not_and]
        exact forall_congr' fun i => by simp only [imp_iff_not_or, not_lt]]
      refine MeasurableSet.iInter fun i => ((?_ : MeasurableSet {X : List ℕ → ℝ × ℝ × ℕ | i < (X []).2.2}).inter
        ((measurableSet_lt (measurable_fst.comp (measurable_pi_apply [i]))
          (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply [])))).inter ?_)).compl
      · exact measurableSet_lt measurable_const
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply [])))
      · exact ((ih (!b)).comp (measurable_pi_iff.mpr fun s => measurable_pi_apply (i :: s)))
          (measurableSet_singleton _)
    apply measurable_to_countable'
    intro z
    change MeasurableSet ((fun X => decide (P X)) ⁻¹' {z})
    cases z
    · rw [show (fun X => decide (P X)) ⁻¹' {false} = {X | P X}ᶜ by ext X; simp]
      exact hP.compl
    · rw [show (fun X => decide (P X)) ⁻¹' {true} = {X | P X} by ext X; simp]
      exact hP

lemma aux_tree_root_children {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (X : List ℕ → A) => (X [], fun (i : ℕ) (s : List ℕ) => X (i :: s)))
      (Measure.infinitePi fun _ : List ℕ => μ)
      (μ.prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : List ℕ => μ)) := by
  let f : Unit ⊕ (ℕ × List ℕ) → List ℕ := Sum.elim (fun _ => []) (fun p => p.1 :: p.2)
  have hf : Function.Injective f := by
    rintro (_ | ⟨i,s⟩) (_ | ⟨j,t⟩) h <;> simp_all [f]
  have hpre : MeasurePreserving (fun (X : List ℕ → A) j => X (f j))
      (Measure.infinitePi fun _ : List ℕ => μ)
      (Measure.infinitePi fun _ : Unit ⊕ (ℕ × List ℕ) => μ) :=
    ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _, Measure.map_infinitePi_infinitePi_of_inj hf⟩
  have hs := aux_infinite_pi_sum (ι := Unit) (κ := ℕ × List ℕ) μ
  have hunit := measurePreserving_eval_infinitePi (fun _ : Unit => μ) ()
  let e := MeasurableEquiv.curry ℕ (List ℕ) A
  have hc : MeasurePreserving e (Measure.infinitePi fun _ : ℕ × List ℕ => μ)
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : List ℕ => μ) :=
    ⟨e.measurable, Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : List ℕ) => μ)⟩
  exact (hunit.prod hc).comp (hs.comp hpre)

noncomputable def aux_flagMean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Bool) : unitInterval :=
  ⟨(μ (f ⁻¹' {true})).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using (prob_le_one : μ (f ⁻¹' {true}) ≤ 1))⟩

lemma aux_flag_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → Bool} (hf : Measurable f) :
    μ.map f = ProbabilityTheory.bernoulliMeasure true false (aux_flagMean μ f) := by
  have : IsProbabilityMeasure (μ.map f) := (inferInstance)
  have htrue : μ.map f {true} = ProbabilityTheory.bernoulliMeasure true false (aux_flagMean μ f) {true} := by
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    simp [aux_flagMean, unitInterval.toNNReal]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.coe_ne_top).mp rfl
  apply Measure.ext_of_measureReal_singleton
  intro b
  cases b
  · have hfalse : ({false} : Set Bool) = {true}ᶜ := by ext z; cases z <;> simp
    simp only [measureReal_def, hfalse, prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
  · exact congrArg ENNReal.toReal htrue

noncomputable def aux_poissonMessageMean (c : NNReal) (k : ℕ) (b : Bool) : unitInterval := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonNodeLaw c) := by unfold aux_poissonNodeLaw; infer_instance
  have : IsProbabilityMeasure (aux_poissonMarkedTree c) := by unfold aux_poissonMarkedTree; infer_instance
  exact aux_flagMean (aux_poissonMarkedTree c) (fun X => aux_poissonTreeMessage X k b)

def aux_poissonAssemble (y : ℝ × ℕ) (Z : ℕ → List ℕ → ℝ × ℝ × ℕ) :
    List ℕ → ℝ × ℝ × ℕ
  | [] => (0,y)
  | i :: s => Z i s

lemma aux_poisson_child_message_law (c : NNReal) (k : ℕ) (b : Bool) :
    MeasurePreserving (fun X => ((X []).1, aux_poissonTreeMessage X k b))
      (aux_poissonMarkedTree c) (aux_poissonChildLaw (aux_poissonMessageMean c k b)) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonNodeLaw c) := by unfold aux_poissonNodeLaw; infer_instance
  have : IsProbabilityMeasure (aux_poissonMarkedTree c) := by unfold aux_poissonMarkedTree; infer_instance
  let T := Measure.infinitePi fun _ : ℕ => aux_poissonMarkedTree c
  let N := aux_unitScore.prod (ProbabilityTheory.poissonMeasure c)
  let W := aux_poissonMarkedTree c
  let e (X : List ℕ → ℝ × ℝ × ℕ) : ℝ × ((ℝ × ℕ) × (ℕ → List ℕ → ℝ × ℝ × ℕ)) :=
    ((X []).1, ((X []).2, fun i s => X (i :: s)))
  let g (y : (ℝ × ℕ) × (ℕ → List ℕ → ℝ × ℝ × ℕ)) : Bool :=
    aux_poissonTreeMessage (aux_poissonAssemble y.1 y.2) k b
  have he : MeasurePreserving e W (aux_unitScore.prod (N.prod T)) :=
    (measurePreserving_prodAssoc aux_unitScore N T).comp (aux_tree_root_children (aux_poissonNodeLaw c))
  have hg : Measurable g := by
    apply (aux_poisson_tree_message_measurable k b).comp
    apply measurable_pi_iff.mpr
    intro path
    cases path with
    | nil => exact measurable_const.prodMk measurable_fst
    | cons i s => exact (measurable_pi_apply s).comp ((measurable_pi_apply i).comp measurable_snd)
  let f (X : List ℕ → ℝ × ℝ × ℕ) := ((X []).1, aux_poissonTreeMessage X k b)
  have hf : Measurable f :=
    (measurable_fst.comp (measurable_pi_apply [])).prodMk (aux_poisson_tree_message_measurable k b)
  have hcomp : Prod.map id g ∘ e = f := by
    funext X
    cases k <;> rfl
  have hmap : W.map f = aux_unitScore.prod ((N.prod T).map g) := by
    rw [← hcomp, ← Measure.map_map (measurable_id.prodMap hg) he.measurable, he.map_eq,
      ← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id]
  have hflag : W.map (fun X => aux_poissonTreeMessage X k b) = (N.prod T).map g := calc
    _ = (W.map f).map Prod.snd := (Measure.map_map measurable_snd hf).symm
    _ = _ := by rw [hmap, (measurePreserving_snd (μ := aux_unitScore) (ν := (N.prod T).map g)).map_eq]
  refine ⟨hf, hmap.trans ?_⟩
  rw [← hflag, aux_flag_law W (aux_poisson_tree_message_measurable k b)]
  rfl

lemma aux_poisson_message_inputs (c : NNReal) (k : ℕ) (b : Bool) :
    MeasurePreserving
      (fun X : List ℕ → ℝ × ℝ × ℕ => ((X []).2.1, (X []).2.2,
        fun i => ((X [i]).1, aux_poissonTreeMessage (fun s => X (i :: s)) k b)))
      (aux_poissonMarkedTree c)
      (aux_unitScore.prod ((ProbabilityTheory.poissonMeasure c).prod
        (Measure.infinitePi fun _ : ℕ => aux_poissonChildLaw (aux_poissonMessageMean c k b)))) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonNodeLaw c) := by unfold aux_poissonNodeLaw; infer_instance
  have : IsProbabilityMeasure (aux_poissonMarkedTree c) := by unfold aux_poissonMarkedTree; infer_instance
  have : IsProbabilityMeasure (aux_poissonChildLaw (aux_poissonMessageMean c k b)) := by
    unfold aux_poissonChildLaw; infer_instance
  let f (X : List ℕ → ℝ × ℝ × ℕ) := ((X []).1, aux_poissonTreeMessage X k b)
  let T := Measure.infinitePi fun _ : ℕ => aux_poissonMarkedTree c
  let V := Measure.infinitePi fun _ : ℕ => aux_poissonChildLaw (aux_poissonMessageMean c k b)
  have hf : MeasurePreserving f (aux_poissonMarkedTree c)
      (aux_poissonChildLaw (aux_poissonMessageMean c k b)) := aux_poisson_child_message_law c k b
  have hc : MeasurePreserving (fun (Z : ℕ → List ℕ → ℝ × ℝ × ℕ) i => f (Z i)) T V := by
    refine ⟨measurable_pi_iff.mpr fun i => hf.measurable.comp (measurable_pi_apply i), ?_⟩
    unfold T V
    rw [Measure.infinitePi_map_pi _ (fun _ => hf.measurable)]
    simp_rw [hf.map_eq]
  have hroot : MeasurePreserving Prod.snd (aux_poissonNodeLaw c)
      (aux_unitScore.prod (ProbabilityTheory.poissonMeasure c)) :=
    measurePreserving_snd
  exact (measurePreserving_prodAssoc aux_unitScore (ProbabilityTheory.poissonMeasure c) V).comp
    ((hroot.prod hc).comp (aux_tree_root_children (aux_poissonNodeLaw c)))

lemma aux_poisson_message_update (c : NNReal) (k : ℕ) (b : Bool) :
    (aux_poissonMessageMean c (k+1) b : ℝ) =
      aux_poissonResponse (c : ℝ) (aux_poissonMessageMean c k (!b) : ℝ) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonNodeLaw c) := by unfold aux_poissonNodeLaw; infer_instance
  have : IsProbabilityMeasure (aux_poissonMarkedTree c) := by unfold aux_poissonMarkedTree; infer_instance
  have : IsProbabilityMeasure (aux_poissonChildLaw (aux_poissonMessageMean c k (!b))) := by
    unfold aux_poissonChildLaw; infer_instance
  let W := aux_poissonMarkedTree c
  let f (X : List ℕ → ℝ × ℝ × ℕ) := ((X []).2.1, (X []).2.2,
    fun i => ((X [i]).1, aux_poissonTreeMessage (fun s => X (i :: s)) k (!b)))
  have hf := aux_poisson_message_inputs c k (!b)
  have he : {X | aux_poissonTreeMessage X (k+1) b = true} = f ⁻¹' aux_poissonNewMessage := by
    ext X
    simp [aux_poissonTreeMessage, f, aux_poissonNewMessage, aux_poissonParentAccepts,
      aux_poissonNoBlock, aux_poissonChildBlocks]
  change (W {X | aux_poissonTreeMessage X (k+1) b = true}).toReal = _
  rw [he, ← Measure.map_apply hf.measurable aux_poisson_new_message_measurable, hf.map_eq,
    aux_poisson_new_message_mass, ENNReal.toReal_ofReal (aux_poisson_response_pos _ _).le]

lemma aux_poisson_tree_message_order (k : ℕ) :
    ∀ X, aux_poissonTreeMessage X k false = true → aux_poissonTreeMessage X k true = true := by
  induction k with
  | zero => simp [aux_poissonTreeMessage]
  | succ k ih =>
    intro X h
    simp only [aux_poissonTreeMessage, Bool.not_false, Bool.not_true, decide_eq_true_eq] at h ⊢
    intro i hi hb
    exact h i hi ⟨hb.1, ih _ hb.2⟩

lemma aux_poisson_tree_message_step_order (k : ℕ) :
    (∀ X, aux_poissonTreeMessage X k false = true → aux_poissonTreeMessage X (k+1) false = true) ∧
      (∀ X, aux_poissonTreeMessage X (k+1) true = true → aux_poissonTreeMessage X k true = true) := by
  induction k with
  | zero => simp only [aux_poissonTreeMessage, Bool.false_eq_true, false_implies, implies_true, and_self]
  | succ k ih =>
    constructor <;> intro X h
    · rw [aux_poissonTreeMessage, decide_eq_true_eq] at h ⊢
      simp only [Bool.not_false] at h ⊢
      intro i hi hb
      exact h i hi ⟨hb.1, ih.2 _ hb.2⟩
    · rw [aux_poissonTreeMessage, decide_eq_true_eq] at h ⊢
      simp only [Bool.not_true] at h ⊢
      intro i hi hb
      exact h i hi ⟨hb.1, ih.1 _ hb.2⟩

lemma aux_poisson_mean_le_of_subset (c : NNReal) {j k : ℕ} {b d : Bool}
    (h : ∀ X, aux_poissonTreeMessage X j b = true → aux_poissonTreeMessage X k d = true) :
    (aux_poissonMessageMean c j b : ℝ) ≤ (aux_poissonMessageMean c k d : ℝ) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonNodeLaw c) := by unfold aux_poissonNodeLaw; infer_instance
  have : IsProbabilityMeasure (aux_poissonMarkedTree c) := by unfold aux_poissonMarkedTree; infer_instance
  change ((aux_poissonMarkedTree c) {X | aux_poissonTreeMessage X j b = true}).toReal ≤
    ((aux_poissonMarkedTree c) {X | aux_poissonTreeMessage X k d = true}).toReal
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono fun X hx => h X hx

lemma aux_poisson_message_mean_bounds (c : NNReal) :
    Monotone (fun k => (aux_poissonMessageMean c k false : ℝ)) ∧
      Antitone (fun k => (aux_poissonMessageMean c k true : ℝ)) ∧
      ∀ k, 0 ≤ (aux_poissonMessageMean c k false : ℝ) ∧
        (aux_poissonMessageMean c k false : ℝ) ≤ (aux_poissonMessageMean c k true : ℝ) ∧
        (aux_poissonMessageMean c k true : ℝ) ≤ 1 := by
  exact ⟨monotone_nat_of_le_succ fun k => aux_poisson_mean_le_of_subset c (aux_poisson_tree_message_step_order k).1,
    antitone_nat_of_succ_le fun k => aux_poisson_mean_le_of_subset c (aux_poisson_tree_message_step_order k).2,
    fun k => ⟨(aux_poissonMessageMean c k false).2.1,
      aux_poisson_mean_le_of_subset c (aux_poisson_tree_message_order k),
      (aux_poissonMessageMean c k true).2.2⟩⟩

lemma aux_poisson_marked_message_coalesce (c : NNReal) (hc : 0 < (c : ℝ)) :
    Tendsto (fun k => (aux_poissonMessageMean c k true : ℝ) -
      (aux_poissonMessageMean c k false : ℝ)) atTop (𝓝 0) := by
  obtain ⟨hL, hB, hunit⟩ := aux_poisson_message_mean_bounds c
  exact aux_poisson_message_coalesce hc _ _ hL hB hunit
    (fun k => ⟨aux_poisson_message_update c k false, aux_poisson_message_update c k true⟩)

lemma aux_poisson_message_disagreement (c : NNReal) (k : ℕ) :
    ((aux_poissonMarkedTree c) {X | aux_poissonTreeMessage X k false ≠ aux_poissonTreeMessage X k true}).toReal =
      (aux_poissonMessageMean c k true : ℝ) - (aux_poissonMessageMean c k false : ℝ) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonNodeLaw c) := by unfold aux_poissonNodeLaw; infer_instance
  have : IsProbabilityMeasure (aux_poissonMarkedTree c) := by unfold aux_poissonMarkedTree; infer_instance
  let W := aux_poissonMarkedTree c
  let L : Set (List ℕ → ℝ × ℝ × ℕ) := {X | aux_poissonTreeMessage X k false = true}
  let B : Set (List ℕ → ℝ × ℝ × ℕ) := {X | aux_poissonTreeMessage X k true = true}
  have hL : MeasurableSet L := aux_poisson_tree_message_measurable k false (measurableSet_singleton _)
  have hsub : L ⊆ B := fun X => aux_poisson_tree_message_order k X
  have he : {X | aux_poissonTreeMessage X k false ≠ aux_poissonTreeMessage X k true} = B \ L := by
    ext X
    change _ ↔ (aux_poissonTreeMessage X k true = true ∧ aux_poissonTreeMessage X k false ≠ true)
    have hh := aux_poisson_tree_message_order k X
    cases h₁ : aux_poissonTreeMessage X k false <;> cases h₂ : aux_poissonTreeMessage X k true <;>
      simp_all
  change (W _).toReal = (W B).toReal - (W L).toReal
  rw [he, measure_sdiff hsub hL.nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]

noncomputable def aux_marketAmbiguousEdges {n : ℕ} (P : Profile n) (A : Admissibility n)
    (k : ℕ) : Finset (Fin n × Fin n) := by
  classical
  let b := aux_messageBounds (aux_marketMessageRelation P A) k
  exact Finset.univ.filter fun e => A e ∧
    (¬ (b.1 (.inl e) ↔ b.2 (.inl e)) ∨ ¬ (b.1 (.inr e) ↔ b.2 (.inr e)))

lemma aux_market_edge_difference_ambiguous {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M N : PartialMatching n} (hM : IsPartialStable P A M) (hN : IsPartialStable P A N)
    (k : ℕ) {m w : Fin n} (hMew : (m,w) ∈ M.pairs) (hNew : (m,w) ∉ N.pairs) :
    (m,w) ∈ aux_marketAmbiguousEdges P A k := by
  classical
  let b := aux_messageBounds (aux_marketMessageRelation P A) k
  have ha := hM.1 _ hMew
  have hMb := (aux_message_bounds _ (aux_marketMessage_fixed hM)).2.2 k
  have hNb := (aux_message_bounds _ (aux_marketMessage_fixed hN)).2.2 k
  have hMm := ((aux_message_fixed hM m w).2.2 ha).mp hMew
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ha, ?_⟩
  change ¬ (b.1 (.inl (m,w)) ↔ b.2 (.inl (m,w))) ∨
    ¬ (b.1 (.inr (m,w)) ↔ b.2 (.inr (m,w)))
  by_contra! h
  refine hNew (((aux_message_fixed hN m w).2.2 ha).mpr ⟨?_, ?_⟩)
  · exact hNb.1 (.inl (m,w)) (h.1.mpr (hMb.2 (.inl (m,w)) hMm.1))
  · exact hNb.1 (.inr (m,w)) (h.2.mpr (hMb.2 (.inr (m,w)) hMm.2))

lemma aux_market_same_wife_of_unambiguous {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M N : PartialMatching n} (hM : IsPartialStable P A M) (hN : IsPartialStable P A N)
    (k : ℕ) {m : Fin n} (hm : m ∉ (aux_marketAmbiguousEdges P A k).image Prod.fst) (w : Fin n) :
    (m,w) ∈ M.pairs ↔ (m,w) ∈ N.pairs := by
  classical
  constructor
  · intro h
    by_contra hn
    exact hm (Finset.mem_image.mpr ⟨(m,w), aux_market_edge_difference_ambiguous hM hN k h hn, rfl⟩)
  · intro h
    by_contra hn
    exact hm (Finset.mem_image.mpr ⟨(m,w), aux_market_edge_difference_ambiguous hN hM k h hn, rfl⟩)

def aux_wifeContribution {n : ℕ} (P : Profile n) (A : Admissibility n)
    (M : PartialMatching n) (m : Fin n) : ℕ :=
  ∑ w, if (m,w) ∈ M.pairs then wifeRank P A m w else 0

lemma aux_wife_contribution_le_degree {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M : PartialMatching n} (hM : IsPartialStable P A M) (m : Fin n) :
    aux_wifeContribution P A M m ≤ aux_admissibleDegree A m := by
  unfold aux_wifeContribution
  by_cases hm : ∃ w, (m,w) ∈ M.pairs
  · obtain ⟨w, hw⟩ := hm
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _) ?_, if_pos hw]
    · exact aux_wifeRank_le_degree P A (hM.1 _ hw)
    · intro v _ hv
      apply if_neg
      intro h
      exact hv (congrArg Prod.snd (M.left_inj h hw rfl))
  · push Not at hm
    simp [hm]

lemma aux_wife_contribution_sum {n : ℕ} (P : Profile n) (A : Admissibility n)
    (M : PartialMatching n) :
    totalWifeRank P A M = ∑ m, aux_wifeContribution P A M m := by
  classical
  unfold totalWifeRank aux_wifeContribution
  rw [← Finset.sum_product' Finset.univ Finset.univ
      (fun m w => if (m,w) ∈ M.pairs then wifeRank P A m w else 0),
    Finset.univ_product_univ, ← Finset.sum_filter]
  simp

def aux_degreeTailSum {n : ℕ} (A : Admissibility n) (D : ℕ) : ℕ :=
  ∑ m, if D < aux_admissibleDegree A m then aux_admissibleDegree A m else 0

lemma aux_wife_rank_difference_bound {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M N : PartialMatching n} (hM : IsPartialStable P A M) (hN : IsPartialStable P A N)
    (k D : ℕ) :
    |(totalWifeRank P A M : ℝ) - totalWifeRank P A N| ≤
      (D * (aux_marketAmbiguousEdges P A k).card + aux_degreeTailSum A D : ℕ) := by
  classical
  let U := aux_marketAmbiguousEdges P A k
  let S := U.image Prod.fst
  let d := aux_admissibleDegree A
  have he (m : Fin n) :
      |(aux_wifeContribution P A M m : ℝ) - aux_wifeContribution P A N m| ≤
        (if m ∈ S then (D : ℝ) else 0) + (if D < d m then (d m : ℝ) else 0) := by
    by_cases hm : m ∈ S
    · have hM' : (aux_wifeContribution P A M m : ℝ) ≤ (d m : ℝ) :=
        Nat.cast_le.mpr (aux_wife_contribution_le_degree hM m)
      have hN' : (aux_wifeContribution P A N m : ℝ) ≤ (d m : ℝ) :=
        Nat.cast_le.mpr (aux_wife_contribution_le_degree hN m)
      have hM₀ : 0 ≤ (aux_wifeContribution P A M m : ℝ) := by positivity
      have hN₀ : 0 ≤ (aux_wifeContribution P A N m : ℝ) := by positivity
      have habs : |(aux_wifeContribution P A M m : ℝ) - aux_wifeContribution P A N m| ≤ (d m : ℝ) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      apply habs.trans
      by_cases hD : D < d m
      · simp [hm, hD]
      · simpa [hm, hD] using (Nat.cast_le.mpr (Nat.le_of_not_gt hD) : (d m : ℝ) ≤ D)
    · have h := aux_market_same_wife_of_unambiguous hM hN k hm
      have heq : aux_wifeContribution P A M m = aux_wifeContribution P A N m := by
        unfold aux_wifeContribution
        exact Finset.sum_congr rfl fun w _ => if_congr (h w) rfl rfl
      rw [heq, sub_self, abs_zero]
      exact add_nonneg (by simp [hm]) (by split <;> positivity)
  have hcard : S.card ≤ U.card := Finset.card_image_le
  have H : ∑ m, (if m ∈ S then (D : ℝ) else 0) = (D : ℝ) * S.card := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  rw [aux_wife_contribution_sum, aux_wife_contribution_sum]
  push_cast
  calc
    _ ≤ ∑ m, |(aux_wifeContribution P A M m : ℝ) - aux_wifeContribution P A N m| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m, ((if m ∈ S then (D : ℝ) else 0) + (if D < d m then (d m : ℝ) else 0)) :=
      Finset.sum_le_sum fun m _ => he m
    _ = (D : ℝ) * S.card + aux_degreeTailSum A D := by
      rw [Finset.sum_add_distrib, H]
      simp [aux_degreeTailSum, d, Nat.cast_sum, apply_ite Nat.cast]
    _ ≤ _ := by gcongr

noncomputable def aux_wifeRankDiameter {n : ℕ} (P : Profile n) (A : Admissibility n) : ENNReal :=
  ⨆ M : {M : PartialMatching n // IsPartialStable P A M},
    ⨆ N : {N : PartialMatching n // IsPartialStable P A N},
      ENNReal.ofReal |(totalWifeRank P A M.val : ℝ) - totalWifeRank P A N.val|

lemma aux_wife_rank_diameter_le {n : ℕ} (P : Profile n) (A : Admissibility n) (k D : ℕ) :
    aux_wifeRankDiameter P A ≤ (D * (aux_marketAmbiguousEdges P A k).card + aux_degreeTailSum A D : ℕ) := by
  refine iSup_le fun M => iSup_le fun N => ?_
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal
    (aux_wife_rank_difference_bound M.2 N.2 k D)

lemma aux_market_two_edge_mass {n : ℕ} (p : unitInterval) (a b : Fin n × Fin n) :
    marketLaw n p {ω | ω.2 a ∧ ω.2 b} =
      ENNReal.ofReal (p : ℝ) ^ (if a = b then 1 else 2) := by
  have he : {ω : Profile n × Admissibility n | ω.2 a ∧ ω.2 b} =
      (Set.univ : Set (Profile n)) ×ˢ aux_bfsEdgesPresent {a,b} := by
    ext ω
    simp [aux_bfsEdgesPresent]
  rw [he, marketLaw, Measure.prod_prod, measure_univ, one_mul]
  change aux_bfsLaw p (aux_bfsEdgesPresent {a,b}) = _
  rw [aux_bfs_edges_present_mass]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, Finset.card_insert_of_notMem]

lemma aux_degree_card_sq_sum {n : ℕ} (A : Admissibility n) (m : Fin n) :
    (aux_admissibleDegree A m : ENNReal)^2 =
      ∑ w : Fin n, ∑ v : Fin n, if A (m,w) ∧ A (m,v) then 1 else 0 := by
  have hd : (aux_admissibleDegree A m : ENNReal) =
      ∑ w : Fin n, if A (m,w) then 1 else 0 := by
    simp [aux_admissibleDegree]
  rw [hd, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  by_cases hw : A (m,w) <;> by_cases hv : A (m,v) <;> simp [hw,hv]

lemma aux_market_degree_second_moment {n : ℕ} (p : unitInterval) (m : Fin n) :
    (∫⁻ ω : Profile n × Admissibility n, (aux_admissibleDegree ω.2 m : ENNReal)^2 ∂marketLaw n p) ≤
      (n : ENNReal) * ENNReal.ofReal (p : ℝ) + ((n : ENNReal) * ENNReal.ofReal (p : ℝ))^2 := by
  classical
  let μ := marketLaw n p
  let q := ENNReal.ofReal (p : ℝ)
  let E (w v : Fin n) : Set (Profile n × Admissibility n) := {ω | ω.2 (m,w) ∧ ω.2 (m,v)}
  let f (w v : Fin n) := (E w v).indicator (1 : (Profile n × Admissibility n) → ENNReal)
  have hf (w v : Fin n) : Measurable (f w v) := Measurable.of_discrete
  have hsum (ω : Profile n × Admissibility n) :
      (aux_admissibleDegree ω.2 m : ENNReal)^2 = ∑ w, ∑ v, f w v ω := by
    rw [aux_degree_card_sq_sum]
    simp only [f, E, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hmass (w v : Fin n) : μ (E w v) ≤ (if w = v then q else 0) + q^2 := by
    rw [show μ (E w v) = q ^ (if (m,w) = (m,v) then 1 else 2) from
      aux_market_two_edge_mass p (m,w) (m,v)]
    by_cases h : w = v <;> simp [h]
  simp_rw [hsum]
  rw [lintegral_finsetSum (f := fun w ω => ∑ v, f w v ω) _
    (fun w _ => Finset.measurable_sum _ fun v _ => hf w v)]
  calc
    _ = ∑ w, ∑ v, μ (E w v) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [lintegral_finsetSum (f := f w) _ (fun v _ => hf w v)]
      exact Finset.sum_congr rfl fun v _ => lintegral_indicator_one MeasurableSet.of_discrete
    _ ≤ ∑ w : Fin n, ∑ v : Fin n, ((if w = v then q else 0) + q^2) :=
      Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun v _ => hmass w v
    _ = _ := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul, q]
      ring

lemma aux_degree_tail_pointwise (D d : ℕ) (hD : 0 < D) :
    (if D < d then (d : ENNReal) else 0) ≤ (d : ENNReal)^2 / D := by
  by_cases h : D < d
  · rw [if_pos h]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hD.ne')) (Or.inl (ENNReal.natCast_ne_top D))).2
    rw [pow_two]
    gcongr
  · simp [h]

lemma aux_market_degree_tail_mean {n : ℕ} (p : unitInterval) (D : ℕ) (hD : 0 < D)
    (C : ENNReal) (hC : (n : ENNReal) * ENNReal.ofReal (p : ℝ) ≤ C) :
    (∫⁻ ω : Profile n × Admissibility n, (aux_degreeTailSum ω.2 D : ENNReal) ∂marketLaw n p) ≤
      (n : ENNReal) * (C + C^2) / D := by
  classical
  let μ := marketLaw n p
  let f (m : Fin n) (ω : Profile n × Admissibility n) : ENNReal :=
    if D < aux_admissibleDegree ω.2 m then (aux_admissibleDegree ω.2 m : ENNReal) else 0
  let g (m : Fin n) (ω : Profile n × Admissibility n) : ENNReal := (aux_admissibleDegree ω.2 m : ENNReal)^2
  have hsum (ω : Profile n × Admissibility n) :
      (aux_degreeTailSum ω.2 D : ENNReal) = ∑ m, f m ω := by simp [f, aux_degreeTailSum, Nat.cast_sum, apply_ite Nat.cast]
  have hmarkov (m : Fin n) : (∫⁻ ω, f m ω ∂μ) ≤ (C + C^2) / D := calc
    _ ≤ ∫⁻ ω, g m ω / D ∂μ := lintegral_mono fun ω => aux_degree_tail_pointwise D _ hD
    _ = (∫⁻ ω, g m ω ∂μ) / D := by simp [div_eq_mul_inv, lintegral_mul_const _ Measurable.of_discrete]
    _ ≤ _ := by
      gcongr
      exact (aux_market_degree_second_moment p m).trans (add_le_add hC (pow_le_pow_left' hC 2))
  simp_rw [hsum]
  rw [lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
  calc
    _ ≤ ∑ _m : Fin n, (C + C^2) / D := Finset.sum_le_sum fun m _ => hmarkov m
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]

lemma aux_wifeRankDiameter_ne_top {n : ℕ} (P : Profile n) (A : Admissibility n) :
    aux_wifeRankDiameter P A ≠ ⊤ := by
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (aux_wife_rank_diameter_le P A 0 0)

lemma aux_wife_rank_difference_le_diameter {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M N : PartialMatching n} (hM : IsPartialStable P A M) (hN : IsPartialStable P A N) :
    |(totalWifeRank P A M : ℝ) - totalWifeRank P A N| ≤ (aux_wifeRankDiameter P A).toReal := by
  have h : ENNReal.ofReal |(totalWifeRank P A M : ℝ) - totalWifeRank P A N| ≤ aux_wifeRankDiameter P A := by
    unfold aux_wifeRankDiameter
    exact le_iSup_of_le ⟨M,hM⟩ (le_iSup_of_le ⟨N,hN⟩ le_rfl)
  simpa using ENNReal.toReal_mono (aux_wifeRankDiameter_ne_top P A) h

lemma aux_market_diameter_mean_bound {n : ℕ} (p : unitInterval) (k D : ℕ) (hD : 0 < D)
    (C : ENNReal) (hC : (n : ENNReal) * ENNReal.ofReal (p : ℝ) ≤ C) :
    (∫⁻ ω : Profile n × Admissibility n, aux_wifeRankDiameter ω.1 ω.2 ∂marketLaw n p) ≤
      D * (∫⁻ ω : Profile n × Admissibility n,
        ((aux_marketAmbiguousEdges ω.1 ω.2 k).card : ENNReal) ∂marketLaw n p) +
      (n : ENNReal) * (C + C^2) / D := by
  let μ := marketLaw n p
  let f (ω : Profile n × Admissibility n) : ENNReal := (aux_marketAmbiguousEdges ω.1 ω.2 k).card
  let g (ω : Profile n × Admissibility n) : ENNReal := aux_degreeTailSum ω.2 D
  have hf : Measurable f := Measurable.of_discrete
  have hp (ω : Profile n × Admissibility n) :
      aux_wifeRankDiameter ω.1 ω.2 ≤ (D : ENNReal) * f ω + g ω := by
    simpa only [Nat.cast_add, Nat.cast_mul, f, g] using aux_wife_rank_diameter_le ω.1 ω.2 k D
  calc
    _ ≤ ∫⁻ ω, (D : ENNReal) * f ω + g ω ∂μ := lintegral_mono hp
    _ = (D : ENNReal) * (∫⁻ ω, f ω ∂μ) + ∫⁻ ω, g ω ∂μ := by
      have hDf : Measurable (fun ω => (D : ENNReal) * f ω) := measurable_const.mul hf
      rw [lintegral_add_left hDf, lintegral_const_mul _ hf]
    _ ≤ _ := add_le_add_right (aux_market_degree_tail_mean p D hD C hC) _

noncomputable def aux_marketRankDiameter {n : ℕ} (p : unitInterval)
    (ω : Profile n × Admissibility n) : ℝ :=
  (aux_wifeRankDiameter ω.1 ω.2).toReal / Real.sqrt ((p : ℝ) * (n : ℝ)^3)

lemma aux_market_rank_scale_eq {n : ℕ} (p : unitInterval) :
    Real.sqrt ((p : ℝ) * (n : ℝ)^3) = n * Real.sqrt ((p : ℝ) * n) := by
  rw [show (p : ℝ) * (n : ℝ)^3 = (n : ℝ)^2 * ((p : ℝ) * n) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

lemma aux_market_rank_diameter_markov {n : ℕ} (p : unitInterval) (hn : 0 < n)
    (hp : 0 < (p : ℝ)) {v : ℝ} (hv : 0 < v) :
    marketLaw n p {ω | v ≤ aux_marketRankDiameter p ω} ≤
      (∫⁻ ω : Profile n × Admissibility n, aux_wifeRankDiameter ω.1 ω.2 ∂marketLaw n p) /
        ENNReal.ofReal (v * Real.sqrt ((p : ℝ) * (n : ℝ)^3)) := by
  let s := Real.sqrt ((p : ℝ) * (n : ℝ)^3)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hp (pow_pos (Nat.cast_pos.mpr hn) _))
  let f (ω : Profile n × Admissibility n) := aux_wifeRankDiameter ω.1 ω.2
  change marketLaw n p {ω | v ≤ aux_marketRankDiameter p ω} ≤ (∫⁻ ω, f ω ∂marketLaw n p) / ENNReal.ofReal (v*s)
  calc
    _ ≤ marketLaw n p {ω | ENNReal.ofReal (v*s) ≤ f ω} := by
      apply measure_mono
      intro ω hω
      have h := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hs).mp hω)
      simpa [f, ENNReal.ofReal_toReal (aux_wifeRankDiameter_ne_top ω.1 ω.2)] using h
    _ ≤ _ := meas_ge_le_lintegral_div Measurable.of_discrete.aemeasurable
      (ENNReal.ofReal_pos.mpr (mul_pos hv hs)).ne' ENNReal.ofReal_ne_top

def aux_emptyRectangle {n : ℕ} (s t : Finset (Fin n)) : Set (Profile n × Admissibility n) :=
  {ω | ∀ m ∈ s, ∀ w ∈ t, ¬ ω.2 (m,w)}

lemma aux_unmatched_vertices {n : ℕ} (M : PartialMatching n) :
    (Finset.univ \ M.pairs.image Prod.fst).card = n - M.pairs.card ∧
      (Finset.univ \ M.pairs.image Prod.snd).card = n - M.pairs.card := by
  constructor
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injOn M.left_inj]
    simp
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injOn M.right_inj]
    simp

lemma aux_stable_emptyRectangle {n : ℕ} {P : Profile n} {A : Admissibility n} {M : PartialMatching n}
    (hM : IsPartialStable P A M) :
    (P,A) ∈ aux_emptyRectangle (Finset.univ \ M.pairs.image Prod.fst)
      (Finset.univ \ M.pairs.image Prod.snd) := by
  intro m hm w hw hA
  refine hM.2 m w ⟨hA, fun v hv => ?_, fun u hu => ?_⟩
  · exact False.elim ((Finset.mem_sdiff.mp hm).2 (Finset.mem_image_of_mem _ hv))
  · exact False.elim ((Finset.mem_sdiff.mp hw).2 (Finset.mem_image_of_mem _ hu))

lemma aux_emptyRectangle_mass {n : ℕ} (p : unitInterval) (s t : Finset (Fin n)) :
    marketLaw n p (aux_emptyRectangle s t) =
      ENNReal.ofReal (1 - (p : ℝ)) ^ (s.card * t.card) := by
  classical
  let R := s ×ˢ t
  let F : Fin n × Fin n → Set Bool := fun e => if e ∈ R then {false} else Set.univ
  have hE : aux_emptyRectangle s t = (Set.univ : Set (Profile n)) ×ˢ Set.univ.pi F := by
    ext ⟨P,A⟩
    simp only [aux_emptyRectangle, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_pi, forall_const]
    constructor
    · intro h e
      by_cases he : e ∈ R
      · have hm := Finset.mem_product.mp he
        simp [F, he, Bool.eq_false_iff.mpr (h e.1 hm.1 e.2 hm.2)]
      · simp [F, he]
    · intro h m hm w hw
      have he : (m,w) ∈ R := Finset.mem_product.mpr ⟨hm,hw⟩
      simpa [F, he] using h (m,w)
  rw [hE, marketLaw, Measure.prod_prod, measure_univ, one_mul]
  change (Measure.pi fun _ : Fin n × Fin n =>
    ProbabilityTheory.bernoulliMeasure true false p) (Set.univ.pi F) = _
  rw [Measure.pi_pi, ← Finset.card_product]
  calc
    _ = ∏ e : Fin n × Fin n, if e ∈ R then ENNReal.ofReal (1 - (p : ℝ)) else 1 := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ R
      · simp [F, he, unitInterval.toNNReal, ENNReal.ofReal,
          Real.toNNReal_of_nonneg (sub_nonneg.mpr p.2.2)]
        rfl
      · simp [F, he]
    _ = _ := by rw [Finset.prod_ite_mem_eq]; simp [R]

def aux_largeUnmatched {n : ℕ} (b : ℝ) : Set (Profile n × Admissibility n) :=
  {ω | ∃ M : PartialMatching n, IsPartialStable ω.1 ω.2 M ∧ b < ((n - M.pairs.card : ℕ) : ℝ)}

lemma aux_largeUnmatched_subset {n : ℕ} (b : ℝ) :
    aux_largeUnmatched (n := n) b ⊆ ⋃ (st : Finset (Fin n) × Finset (Fin n)),
      if b < (st.1.card : ℝ) ∧ b < (st.2.card : ℝ) then aux_emptyRectangle st.1 st.2 else ∅ := by
  intro ω hω
  obtain ⟨M, hM, hb⟩ := hω
  let s := Finset.univ \ M.pairs.image Prod.fst
  let t := Finset.univ \ M.pairs.image Prod.snd
  apply Set.mem_iUnion.mpr
  refine ⟨(s,t), ?_⟩
  have h := aux_unmatched_vertices M
  have hs : b < (s.card : ℝ) := by simpa only [s, h.1] using hb
  have ht : b < (t.card : ℝ) := by simpa only [t, h.2] using hb
  change ω ∈ (if b < (s.card : ℝ) ∧ b < (t.card : ℝ) then aux_emptyRectangle s t else ∅)
  rw [if_pos (And.intro hs ht)]
  exact aux_stable_emptyRectangle hM

lemma aux_emptyRectangle_exp {n : ℕ} (p : unitInterval) (s t : Finset (Fin n))
    {b : ℝ} (hb : 0 ≤ b) (hs : b ≤ s.card) (ht : b ≤ t.card) :
    marketLaw n p (aux_emptyRectangle s t) ≤ ENNReal.ofReal (Real.exp (-(p : ℝ)*b^2)) := by
  rw [aux_emptyRectangle_mass, ← ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (1 - (p : ℝ))^(s.card * t.card) ≤ (Real.exp (-(p : ℝ)))^(s.card * t.card) :=
      pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (by linarith [Real.add_one_le_exp (-(p : ℝ))]) _
    _ = Real.exp (-(p : ℝ)*((s.card : ℝ)*(t.card : ℝ))) := by
      rw [← Real.exp_nat_mul, Nat.cast_mul]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have h := mul_le_mul hs ht hb (by positivity : (0 : ℝ) ≤ s.card)
      rw [pow_two]
      exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr p.2.1))

lemma aux_largeUnmatched_bound {n : ℕ} (p : unitInterval) {b : ℝ} (hb : 0 ≤ b) :
    marketLaw n p (aux_largeUnmatched b) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ)*Real.log 4 - (p : ℝ)*b^2)) := by
  classical
  let E (st : Finset (Fin n) × Finset (Fin n)) :=
    if b < (st.1.card : ℝ) ∧ b < (st.2.card : ℝ) then aux_emptyRectangle st.1 st.2 else ∅
  have hcard : Fintype.card (Finset (Fin n) × Finset (Fin n)) = 4^n := by
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]
    norm_num
  calc
    _ ≤ marketLaw n p (⋃ st, E st) := measure_mono (aux_largeUnmatched_subset b)
    _ ≤ ∑ st, marketLaw n p (E st) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _st : Finset (Fin n) × Finset (Fin n),
        ENNReal.ofReal (Real.exp (-(p : ℝ)*b^2)) := by
      apply Finset.sum_le_sum
      intro st _
      dsimp [E]
      split
      · rename_i h
        exact aux_emptyRectangle_exp p _ _ hb h.1.le h.2.le
      · simp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_ofNat, Real.exp_sub,
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), neg_mul, Real.exp_neg, div_eq_mul_inv]


lemma aux_unmatched_exponent {n : ℕ} (p : unitInterval) (hc : 0 < (p : ℝ) * n) :
    (p : ℝ) * ((n : ℝ) * ((p : ℝ)*n) ^ (-(1/4 : ℝ)))^2 =
      (n : ℝ) * Real.sqrt ((p : ℝ)*n) := by
  let c : ℝ := (p : ℝ)*n
  have hc' : 0 < c := hc
  have hpow : (c ^ (-(1/4 : ℝ)))^2 = c ^ (-(1/2 : ℝ)) := by
    rw [← Real.rpow_mul_natCast hc'.le]
    norm_num
  have hs : c * c ^ (-(1/2 : ℝ)) = Real.sqrt c := by
    rw [show c * c ^ (-(1/2 : ℝ)) = c ^ (1 : ℝ) * c ^ (-(1/2 : ℝ)) by rw [Real.rpow_one], ← Real.rpow_add hc', Real.sqrt_eq_rpow]
    norm_num
  calc
    _ = (n : ℝ) * (c * c ^ (-(1/2 : ℝ))) := by
      change (p : ℝ)*((n : ℝ)*c ^ (-(1/4 : ℝ)))^2 = _
      rw [mul_pow, hpow]
      dsimp [c]
      ring
    _ = _ := by rw [hs]


lemma aux_unmatched_bound {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop atTop) :
    Tendsto (fun i => marketLaw (ns i) (p i) (aux_largeUnmatched
      ((ns i : ℝ) * ((p i : ℝ) * (ns i : ℝ)) ^ (-(1/4 : ℝ))))) atTop (𝓝 0) := by
  let c (i : ℕ) : ℝ := (p i : ℝ) * (ns i : ℝ)
  have hs : Tendsto (fun i => Real.sqrt (c i)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, c, Function.comp_def] using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hc
  have ht : Tendsto (fun i => (ns i : ℝ) * (Real.sqrt (c i) - Real.log 4)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hns).atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ _ hs)
  have he : Tendsto (fun i => ENNReal.ofReal (Real.exp (-((ns i : ℝ) *
      (Real.sqrt (c i) - Real.log 4))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (.of_forall fun _ => bot_le) ?_
  filter_upwards [hc.eventually_ge_atTop 1] with i hi
  have hcpos : 0 < c i := lt_of_lt_of_le (by norm_num) hi
  refine (aux_largeUnmatched_bound (p i) (by positivity)).trans_eq ?_
  rw [aux_unmatched_exponent (p i) hcpos]
  congr 2
  ring

lemma aux_unmatched_half_eventually {ns : ℕ → ℕ} (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop atTop) :
    ∀ᶠ i in atTop, ∀ M : PartialMatching (ns i),
      ((ns i - M.pairs.card : ℕ) : ℝ) ≤
        (ns i : ℝ) * ((p i : ℝ) * (ns i : ℝ)) ^ (-(1/4 : ℝ)) →
      ns i ≤ 2 * M.pairs.card := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hc
  filter_upwards [(tendsto_order.mp ht).2 (1/2) (by norm_num)] with i hi M hm
  have hc' : M.pairs.card ≤ ns i := by
    simpa [Finset.card_image_of_injOn M.left_inj] using Finset.card_le_univ (M.pairs.image Prod.fst)
  change ((p i : ℝ) * (ns i : ℝ)) ^ (-(1/4 : ℝ)) < 1 / 2 at hi
  have hmul := mul_le_mul_of_nonneg_left hi.le (show (0 : ℝ) ≤ ns i by positivity)
  rw [Nat.cast_sub hc'] at hm
  exact_mod_cast (show (ns i : ℝ) ≤ 2 * (M.pairs.card : ℝ) by linarith only [hm, hmul])

noncomputable def aux_bernoulliValue {Ω : Type*} (E : Set Ω) (ω : Ω) : ℝ :=
  E.indicator (fun _ => 1) ω

lemma aux_bernoulli_value_mem {Ω : Type*} (E : Set Ω) (ω : Ω) :
    aux_bernoulliValue E ω ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_cases h : ω ∈ E <;> simp [aux_bernoulliValue, h]

lemma aux_bernoulli_mgf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (l : ℝ) :
    ProbabilityTheory.mgf (aux_bernoulliValue E) μ l = 1 + μ.real E * (Real.exp l - 1) := by
  classical
  have heq : (fun ω => Real.exp (l * aux_bernoulliValue E ω)) =
      (fun ω => (1 : ℝ) + E.indicator (fun _ => Real.exp l - 1) ω) := by
    funext ω
    by_cases h : ω ∈ E <;> simp [aux_bernoulliValue, h]
  rw [ProbabilityTheory.mgf, heq, integral_add (integrable_const _)
    ((integrable_const _).indicator hE), integral_const,
    integral_indicator hE, setIntegral_const]
  simp [measureReal_def, smul_eq_mul]

lemma aux_bernoulli_signed_exp (l : ℝ) (hl : |l| ≤ 1) :
    Real.exp l - 1 ≤ l + l^2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hl)).2
  linarith

lemma aux_bernoulli_single_mgf_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (l : ℝ) (hl : |l| ≤ 1) :
    ProbabilityTheory.mgf (aux_bernoulliValue E) μ l ≤
      Real.exp (μ.real E * (l + l^2)) := by
  rw [aux_bernoulli_mgf μ hE]
  calc
    _ ≤ 1 + μ.real E * (l + l^2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (aux_bernoulli_signed_exp l hl) measureReal_nonneg) _
    _ ≤ _ := by linarith [Real.add_one_le_exp (μ.real E * (l + l^2))]

lemma aux_bernoulli_sum_mgf {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hind : ProbabilityTheory.iIndepFun (fun i ω => aux_bernoulliValue (E i) ω) μ)
    (l : ℝ) (hl : |l| ≤ 1) :
    ProbabilityTheory.mgf (fun ω => ∑ i ∈ I, aux_bernoulliValue (E i) ω) μ l ≤
      Real.exp ((∑ i ∈ I, μ.real (E i)) * (l + l^2)) := by
  have := hind.isProbabilityMeasure
  have hf (i : ι) : Measurable (aux_bernoulliValue (E i)) :=
    measurable_const.indicator (hE i)
  have heq : (fun ω => ∑ i ∈ I, aux_bernoulliValue (E i) ω) = ∑ i ∈ I, aux_bernoulliValue (E i) := by
    ext ω
    simp only [Finset.sum_apply]
  rw [heq, hind.mgf_sum hf, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => ProbabilityTheory.mgf_nonneg)
    (fun i _ => aux_bernoulli_single_mgf_bound μ (hE i) l hl)

lemma aux_bernoulli_exp_integrable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (I : Finset ι) (E : ι → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (l : ℝ) :
    Integrable (fun ω => Real.exp (l * (∑ i ∈ I, aux_bernoulliValue (E i) ω))) μ := by
  refine (integrable_const (Real.exp (|l| * I.card))).mono' ?_ ?_
  · exact ((Finset.measurable_sum I (fun i _ => measurable_const.indicator (hE i))).const_mul l).exp.aestronglyMeasurable
  · refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hS : 0 ≤ ∑ i ∈ I, aux_bernoulliValue (E i) ω :=
      Finset.sum_nonneg fun i _ => (aux_bernoulli_value_mem (E i) ω).1
    calc
      _ ≤ |l| * (∑ i ∈ I, aux_bernoulliValue (E i) ω) :=
        mul_le_mul_of_nonneg_right (le_abs_self l) hS
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa using Finset.sum_le_sum (s := I) (fun i _ => (aux_bernoulli_value_mem (E i) ω).2))
        (abs_nonneg _)

lemma aux_bernoulli_chernoff {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hind : ProbabilityTheory.iIndepFun (fun i ω => aux_bernoulliValue (E i) ω) μ)
    (v l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    let a := ∑ i ∈ I, μ.real (E i)
    let S (ω : Ω) := ∑ i ∈ I, aux_bernoulliValue (E i) ω
    μ.real {ω | a+v ≤ S ω} ≤ Real.exp (-l*v + a*l^2) ∧
      μ.real {ω | S ω ≤ a-v} ≤ Real.exp (-l*v + a*l^2) := by
  dsimp only
  have := hind.isProbabilityMeasure
  let a := ∑ i ∈ I, μ.real (E i)
  let S (ω : Ω) := ∑ i ∈ I, aux_bernoulliValue (E i) ω
  have hb₁ := aux_bernoulli_sum_mgf μ I E hE hind l (by rw [abs_of_nonneg hl]; exact hl')
  have hb₂ := aux_bernoulli_sum_mgf μ I E hE hind (-l) (by rw [abs_neg, abs_of_nonneg hl]; exact hl')
  change μ.real {ω | a+v ≤ S ω} ≤ _ ∧ μ.real {ω | S ω ≤ a-v} ≤ _
  constructor
  · calc
      _ ≤ Real.exp (-l*(a+v)) * ProbabilityTheory.mgf S μ l :=
        ProbabilityTheory.measure_ge_le_exp_mul_mgf _ hl (aux_bernoulli_exp_integrable μ I E hE l)
      _ ≤ Real.exp (-l*(a+v)) * Real.exp (a*(l+l^2)) :=
        mul_le_mul_of_nonneg_left hb₁ (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · calc
      _ ≤ Real.exp (-(-l)*(a-v)) * ProbabilityTheory.mgf S μ (-l) :=
        ProbabilityTheory.measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr hl)
          (aux_bernoulli_exp_integrable μ I E hE (-l))
      _ ≤ Real.exp (-(-l)*(a-v)) * Real.exp (a*((-l)+(-l)^2)) :=
        mul_le_mul_of_nonneg_left hb₂ (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

lemma aux_bernoulli_lambda {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    let l := v / (2*(a+v))
    0 ≤ l ∧ l ≤ 1 ∧ -l*v+a*l^2 ≤ -v^2/(4*(a+v)) := by
  let l := v / (2*(a+v))
  have hd : 0 < 2*(a+v) := by positivity
  have hl : 0 ≤ l := (div_pos hv hd).le
  have hl' : l ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have ha' : a*l ≤ v/2 := by
    dsimp [l]
    rw [← mul_div_assoc, div_le_iff₀ hd]
    nlinarith only [sq_nonneg v]
  refine ⟨hl, hl', ?_⟩
  calc
    -l*v+a*l^2 = l*(a*l-v) := by ring
    _ ≤ l*(-(v/2)) := mul_le_mul_of_nonneg_left (by linarith only [ha']) hl
    _ = _ := by dsimp [l]; field_simp; ring

lemma aux_bernoulli_tail {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hind : ProbabilityTheory.iIndepFun (fun i ω => aux_bernoulliValue (E i) ω) μ)
    {v : ℝ} (hv : 0 < v) :
    let a := ∑ i ∈ I, μ.real (E i)
    μ {ω | v ≤ |(∑ i ∈ I, aux_bernoulliValue (E i) ω)-a|} ≤
      ENNReal.ofReal (2 * Real.exp (-v^2/(4*(a+v)))) := by
  let a := ∑ i ∈ I, μ.real (E i)
  let S (ω : Ω) := ∑ i ∈ I, aux_bernoulliValue (E i) ω
  let l := v / (2*(a+v))
  have := hind.isProbabilityMeasure
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  obtain ⟨hl, hl', hlam⟩ := aux_bernoulli_lambda ha hv
  obtain ⟨hu, hd⟩ := aux_bernoulli_chernoff μ I E hE hind v l hl hl'
  have he : {ω | v ≤ |S ω-a|} = {ω | a+v ≤ S ω} ∪ {ω | S ω ≤ a-v} := by
    ext ω
    change v ≤ |S ω-a| ↔ a+v ≤ S ω ∨ S ω ≤ a-v
    rw [le_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  change μ {ω | v ≤ |S ω-a|} ≤ _
  rw [he, ← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  exact (measureReal_union_le _ _).trans
    (by linarith only [hu, hd, Real.exp_le_exp.mpr hlam])

lemma aux_bernoulli_mean {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i)) :
    (∫ ω, ∑ i ∈ I, aux_bernoulliValue (E i) ω ∂μ) = ∑ i ∈ I, μ.real (E i) := by
  unfold aux_bernoulliValue
  rw [integral_finsetSum I (fun i _ =>
    (integrable_const (1 : ℝ)).indicator (hE i))]
  apply Finset.sum_congr rfl
  intro i _
  simp [aux_bernoulliValue, integral_indicator (hE i)]

lemma aux_indicator_independent {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ι → Set Ω) (hind : ProbabilityTheory.iIndepFun (fun i ω => ω ∈ E i) μ) :
    ProbabilityTheory.iIndepFun (fun i ω => aux_bernoulliValue (E i) ω) μ := by
  classical
  let g (p : Prop) : ℝ := if p then 1 else 0
  have hg : Measurable g := Measurable.of_discrete
  convert hind.comp (fun _ => g) (fun _ => hg) using 1
  funext i ω
  by_cases h : ω ∈ E i <;> simp [aux_bernoulliValue, g, Function.comp_def, h]

lemma aux_exp_chord_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + (Real.exp 1 - 1) * t := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr ht1) ht0 (show (1-t)+t=1 by ring)
  simpa [smul_eq_mul, show 1-t+t*Real.exp 1 = 1+(Real.exp 1-1)*t by ring] using h

lemma aux_diag_subset_sum_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ)
    {s t : Finset ι} (h : s.card = t.card) :
    (∑ σ : Equiv.Perm ι, ∏ i ∈ s, y (σ i)) = ∑ σ : Equiv.Perm ι, ∏ i ∈ t, y (σ i) := by
  classical
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq s t h
  rw [← hτ]
  simp only [Finset.prod_map, Equiv.toEmbedding_apply]
  exact (Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm ι => ∏ i ∈ s, y (σ i))).symm

lemma aux_diag_subset_sum_bound {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ) (hy : ∀ i, 0 ≤ y i)
    (s : Finset (Fin m)) :
    (∑ σ : Equiv.Perm (Fin m), ∏ i ∈ s, y (σ i)) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((∑ i, y i)/m)^s.card := by
  classical
  let P := (Finset.univ : Finset (Fin m)).powersetCard s.card
  let A := ((∑ i, y i)/m)^s.card
  let C : ℝ := m.choose s.card
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (card_finset_fin_le s)
  apply (mul_le_mul_iff_right₀ hC).mp
  have hP : (P.card : ℝ) = C := by simp [P, C]
  calc
    _ = ∑ t ∈ P, ∑ σ : Equiv.Perm (Fin m), ∏ i ∈ t, y (σ i) := by
      rw [Finset.sum_congr rfl (fun t ht => (aux_diag_subset_sum_perm y ((Finset.mem_powersetCard.mp ht).2))),
        Finset.sum_const, nsmul_eq_mul, hP, mul_comm]
    _ = ∑ σ : Equiv.Perm (Fin m), aux_esymmEval s.card (y ∘ σ) := Finset.sum_comm
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), C * A := by
      apply Finset.sum_le_sum
      intro σ _
      have h := aux_esymm hm s.card (y ∘ σ) (fun i => hy (σ i))
      have he : ∑ i, (y ∘ σ) i = ∑ i, y i := Equiv.sum_comp σ y
      rwa [he] at h
    _ = _ := by simp [A, Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm]

lemma aux_diag_affine_product_sum {m : ℕ} (hm : 0 < m) (a y : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hy : ∀ i, 0 ≤ y i) :
    (∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, (1 + a i * y (σ i))) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∏ i : Fin m, (1+a i*((∑ j, y j)/m)) := by
  classical
  let A := (∑ j, y j)/(m : ℝ)
  let C : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let P := (Finset.univ : Finset (Fin m)).powerset
  calc
    _ = ∑ s ∈ P, (∏ i ∈ s, a i) * (∑ σ : Equiv.Perm (Fin m), ∏ i ∈ s, y (σ i)) := by
      simp_rw [Finset.prod_one_add, Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ s ∈ P, (∏ i ∈ s, a i) * (C * A^s.card) := by
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (aux_diag_subset_sum_bound hm y hy s) (Finset.prod_nonneg fun i _ => ha i)
    _ = C * ∏ i : Fin m, (1+a i*A) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      ring

lemma aux_diag_exp_chord {p : ℝ} {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (p*v) ≤ 1 + (Real.exp p - 1) * v := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ p)
    (sub_nonneg.mpr hv.2) hv.1 (show (1-v)+v=1 by ring)
  simpa [smul_eq_mul, mul_comm v p,
    show 1-v+v*Real.exp p = 1+(Real.exp p-1)*v by ring] using h

lemma aux_diag_exponential_sum {m : ℕ} (hm : 0 < m) (p : unitInterval) (x y : Fin m → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ σ : Equiv.Perm (Fin m), Real.exp ((p : ℝ) * ∑ i : Fin m, x i * y (σ i))) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
      Real.exp ((Real.exp 1-1) * (p : ℝ) * (∑ i, x i) * (∑ i, y i) / m) := by
  let a (i : Fin m) := (Real.exp (p : ℝ)-1)*x i
  let A := (∑ i, y i)/(m : ℝ)
  let C : ℝ := Fintype.card (Equiv.Perm (Fin m))
  have he : 0 ≤ Real.exp (p : ℝ)-1 := by
    rw [sub_nonneg, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr p.2.1
  have ha (i : Fin m) : 0 ≤ a i := mul_nonneg he (hx i).1
  have hA : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun i _ => (hy i).1) (by positivity)
  have hp : Real.exp (p : ℝ)-1 ≤ (Real.exp 1-1)*(p : ℝ) := by
    linarith only [aux_exp_chord_unit p.2.1 p.2.2]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, (1+a i*y (σ i)) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
      intro i _
      have hxy : x i*y (σ i) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (hx i).1 (hy (σ i)).1,
          (mul_le_of_le_one_right (hx i).1 (hy (σ i)).2).trans (hx i).2⟩
      simpa only [a, mul_assoc] using aux_diag_exp_chord (p := (p : ℝ)) hxy
    _ ≤ C * ∏ i : Fin m, (1+a i*A) :=
      aux_diag_affine_product_sum hm a y ha (fun i => (hy i).1)
    _ ≤ C * Real.exp (∑ i : Fin m, a i*A) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (mul_nonneg (ha i) hA))
        (fun i _ => by linarith only [Real.add_one_le_exp (a i*A)])
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      calc
        _ = (Real.exp (p : ℝ)-1) * ((∑ i, x i)*A) := by
          simp only [a, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        _ ≤ ((Real.exp 1-1)*(p : ℝ))*((∑ i, x i)*A) :=
          mul_le_mul_of_nonneg_right hp (mul_nonneg (Finset.sum_nonneg fun i _ => (hx i).1) hA)
        _ = _ := by dsimp [A]; ring

lemma aux_unitScore_vector_mem (m : ℕ) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin m => aux_unitScore),
      ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := by
  have := aux_unitScore_probability
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval (fun _ : Fin m => aux_unitScore) i).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Icc)

lemma aux_unitScore_vector_perm (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun y : Fin m → ℝ => y ∘ σ)
      (Measure.pi fun _ : Fin m => aux_unitScore) (Measure.pi fun _ : Fin m => aux_unitScore) := by
  have := aux_unitScore_probability
  have h := measurePreserving_piCongrLeft (fun _ : Fin m => aux_unitScore) σ.symm
  convert h using 1
  funext y i
  simpa [Function.comp_def] using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) σ.symm y (σ i)).symm

lemma aux_diag_unitScore_lintegral_perm (m : ℕ) (σ : Equiv.Perm (Fin m))
    (f : (Fin m → ℝ) → ENNReal) (hf : Measurable f) :
    (∫⁻ y, f (y ∘ σ) ∂Measure.pi (fun _ : Fin m => aux_unitScore)) =
      ∫⁻ y, f y ∂Measure.pi (fun _ : Fin m => aux_unitScore) :=
  (aux_unitScore_vector_perm m σ).lintegral_comp hf

lemma aux_diag_symm {m : ℕ} (hm : 0 < m) (p : unitInterval) (x : Fin m → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (W : (Fin m → ℝ) → ENNReal) (hW : Measurable W)
    (hperm : ∀ (σ : Equiv.Perm (Fin m)) y, W (y ∘ σ) = W y) :
    let μ := Measure.pi (fun _ : Fin m => aux_unitScore)
    (∫⁻ y, W y * ENNReal.ofReal (Real.exp ((p : ℝ)*∑ i, x i*y i)) ∂μ) ≤
      ∫⁻ y, W y * ENNReal.ofReal
        (Real.exp ((Real.exp 1-1)*(p : ℝ)*(∑ i, x i)*(∑ i, y i)/m)) ∂μ := by
  let μ := Measure.pi (fun _ : Fin m => aux_unitScore)
  let C : ENNReal := Fintype.card (Equiv.Perm (Fin m))
  let f (σ : Equiv.Perm (Fin m)) (y : Fin m → ℝ) : ENNReal :=
    W y * ENNReal.ofReal (Real.exp ((p : ℝ)*∑ i, x i*y (σ i)))
  let g (y : Fin m → ℝ) : ENNReal := W y * ENNReal.ofReal
    (Real.exp ((Real.exp 1-1)*(p : ℝ)*(∑ i, x i)*(∑ i, y i)/m))
  have hf (σ : Equiv.Perm (Fin m)) : Measurable (f σ) := by
    have hcoord (i : Fin m) : Measurable (fun y : Fin m → ℝ => x i*y (σ i)) :=
      measurable_const.mul (measurable_pi_apply (σ i))
    apply hW.mul
    exact ENNReal.continuous_ofReal.measurable.comp (((Finset.measurable_sum _
      (fun i _ => hcoord i)).const_mul (p : ℝ)).exp)
  have hg : Measurable g := by
    apply hW.mul
    exact ENNReal.continuous_ofReal.measurable.comp ((((Finset.measurable_sum _
      (fun i _ => measurable_pi_apply i)).const_mul _).div_const _).exp)
  have he (σ : Equiv.Perm (Fin m)) : (∫⁻ y, f σ y ∂μ) = ∫⁻ y, f 1 y ∂μ := by
    convert aux_diag_unitScore_lintegral_perm m σ (f 1) (hf 1) using 1
    congr 1 with y
    simp [f, hperm]
  change (∫⁻ y, f 1 y ∂μ) ≤ ∫⁻ y, g y ∂μ
  have hC : C ≠ 0 := by dsimp [C]; positivity
  have hCt : C ≠ ⊤ := ENNReal.natCast_ne_top _
  apply (ENNReal.mul_le_mul_iff_right hC hCt).mp
  calc
    _ = ∫⁻ y, ∑ σ : Equiv.Perm (Fin m), f σ y ∂μ := by
      rw [lintegral_finsetSum _ (fun σ _ => hf σ)]
      simp_rw [he]
      simp [C, nsmul_eq_mul]
    _ ≤ ∫⁻ y, C * g y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [aux_unitScore_vector_mem m] with y hy
      calc
        _ = W y * ENNReal.ofReal (∑ σ : Equiv.Perm (Fin m),
            Real.exp ((p : ℝ)*∑ i, x i*y (σ i))) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _), Finset.mul_sum]
        _ ≤ W y * ENNReal.ofReal ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
            Real.exp ((Real.exp 1-1)*(p : ℝ)*(∑ i, x i)*(∑ i, y i)/m)) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (aux_diag_exponential_sum hm p x y hx hy))
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          dsimp [C,g]
          ac_rfl
    _ = _ := lintegral_const_mul _ hg

noncomputable def aux_logGammaWeight {p : ℝ} (m n : ℕ) (z : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.log (p * (n : ℝ)^2 / z) *
    (Real.exp ((Real.exp 1-1)/(m : ℝ)*z) * aux_gamma_density m z))

lemma aux_log_gamma_log_bound {n : ℕ} (hn : 0 < n) {p z : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hz : 0 < z) :
    Real.log (p*(n : ℝ)^2/z) ≤ 2*Real.log n +
      (Set.Ioc (0 : ℝ) 1).indicator (fun z => -Real.log z) z := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogp := Real.log_nonpos hp.1.le hp.2
  rw [Real.log_div (mul_ne_zero hp.1.ne' (pow_ne_zero _ hn'.ne')) hz.ne',
    Real.log_mul hp.1.ne' (pow_ne_zero _ hn'.ne'), Real.log_pow, Nat.cast_ofNat]
  by_cases h : z ≤ 1
  · rw [Set.indicator_of_mem (show z ∈ Set.Ioc (0 : ℝ) 1 from ⟨hz,h⟩)]
    linarith
  · rw [Set.indicator_of_notMem (show z ∉ Set.Ioc (0 : ℝ) 1 from fun h' => h h'.2)]
    linarith [Real.log_nonneg (le_of_not_ge h)]

lemma aux_log_gamma_small_pointwise {m : ℕ} (hm : 2 ≤ m)
    {b z : ℝ} (hb : b/(m : ℝ) ≤ 1) (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    -Real.log z * (Real.exp (b / (m : ℝ)*z) * aux_gamma_density m z)
      ≤ ((m-1).factorial : ℝ)⁻¹ := by
  have hlog : -Real.log z ≤ z⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hz.1), Real.log_inv z]
  have hp : z^(m-1) ≤ z := by
    simpa using (pow_le_pow_of_le_one hz.1.le hz.2 (show 1 ≤ m-1 by omega))
  have hexp : Real.exp (b/(m : ℝ)*z + -z) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hb hz.1.le
    linarith
  have he : -Real.log z * (Real.exp (b/(m : ℝ)*z)*aux_gamma_density m z) =
      (-Real.log z * (z^(m-1)*Real.exp (b/(m : ℝ)*z + -z))) / ((m-1).factorial : ℝ) := by
    rw [aux_gamma_density, Real.exp_add]
    ring
  rw [he, ← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ z⁻¹ * (z^(m-1) * Real.exp (b/(m : ℝ)*z + -z)) :=
      mul_le_mul_of_nonneg_right hlog (mul_nonneg (pow_nonneg hz.1.le _) (Real.exp_nonneg _))
    _ ≤ z⁻¹*(z*1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hp hexp (Real.exp_nonneg _) hz.1.le) (inv_nonneg.mpr hz.1.le)
    _ = 1 := by rw [mul_one, inv_mul_cancel₀ hz.1.ne']

lemma aux_log_gamma_small_integral {m : ℕ} (hm : 2 ≤ m)
    {b : ℝ} (hb : b/(m : ℝ) ≤ 1) :
    (∫⁻ z : ℝ in Set.Ioc 0 1, ENNReal.ofReal
      (-Real.log z * (Real.exp (b/(m : ℝ)*z) * aux_gamma_density m z))) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹^(m-2)) := by
  have hfac : (2 : ℝ)^(m-2) ≤ (m-1).factorial := by
    exact_mod_cast (show 2^(m-2) ≤ (m-1).factorial by
      have h := @Nat.factorial_mul_pow_le_factorial 1 (m-2)
      simpa [show 1+(m-2) = m-1 by omega] using h)
  calc
    _ ≤ ∫⁻ _ : ℝ in Set.Ioc 0 1, ENNReal.ofReal (((m-1).factorial : ℝ)⁻¹) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact ENNReal.ofReal_le_ofReal (aux_log_gamma_small_pointwise hm hb hz)
    _ = ENNReal.ofReal (((m-1).factorial : ℝ)⁻¹) := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
      norm_num
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [inv_pow]
      exact inv_anti₀ (by positivity) hfac

lemma aux_log_gamma_integral_split {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (E : Set ℝ) :
    let b := Real.exp 1-1
    (∫⁻ z in E ∩ Set.Ioc 0 (p*(n : ℝ)^2), aux_logGammaWeight (p := p) m n z) ≤
      ENNReal.ofReal (2*Real.log n) *
        (∫⁻ z in Set.Ioi 0 ∩ E, ENNReal.ofReal (Real.exp (b/(m : ℝ)*z)*aux_gamma_density m z)) +
        ENNReal.ofReal ((2 : ℝ)⁻¹^(m-2)) := by
  let b := Real.exp 1-1
  let F (z : ℝ) := Real.exp (b/(m : ℝ)*z)*aux_gamma_density m z
  let K (z : ℝ) := ENNReal.ofReal (F z)
  let H (z : ℝ) := ENNReal.ofReal (-Real.log z * F z)
  let S := E ∩ Set.Ioc 0 (p*(n : ℝ)^2)
  let R := Set.Ioi (0 : ℝ) ∩ E
  let J := Set.Ioc (0 : ℝ) 1
  let A := ENNReal.ofReal (2*Real.log n)
  have hSR : S ⊆ R := fun _ hz => ⟨hz.2.1,hz.1⟩
  have hK : Measurable K := by unfold K F aux_gamma_density; fun_prop
  have hH : Measurable H := by unfold H F aux_gamma_density; fun_prop
  have hJ : MeasurableSet J := measurableSet_Ioc
  have hb : b/(m : ℝ) ≤ 1 := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact (div_le_one (by positivity)).mpr (by dsimp [b]; linarith [Real.exp_one_lt_three])
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : 0 ≤ 2*Real.log n := mul_nonneg (by norm_num) (Real.log_nonneg hn')
  calc
    _ ≤ ∫⁻ z in R, aux_logGammaWeight (p := p) m n z := lintegral_mono_set hSR
    _ ≤ ∫⁻ z in R, A*K z + J.indicator H z := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (s := R)
        Set.inter_subset_left (ae_restrict_mem measurableSet_Ioi)] with z hz
      have hz0 : 0 < z := hz
      have hF : 0 ≤ F z := by unfold F aux_gamma_density; positivity
      have hh := aux_log_gamma_log_bound hn hp hz0
      change ENNReal.ofReal (Real.log (p*(n : ℝ)^2/z)*F z) ≤ A*K z+J.indicator H z
      by_cases h : z ∈ J
      · rw [Set.indicator_of_mem h] at hh ⊢
        have hl := Real.log_nonpos h.1.le h.2
        rw [show A*K z = ENNReal.ofReal ((2*Real.log n)*F z) by
          dsimp [A,K]; rw [ENNReal.ofReal_mul hA], show H z = ENNReal.ofReal (-Real.log z * F z) from rfl, ← ENNReal.ofReal_add (mul_nonneg hA hF)
            (mul_nonneg (neg_nonneg.mpr hl) hF), ← add_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh hF)
      · rw [Set.indicator_of_notMem h, add_zero]
        have hz' : z ∉ Set.Ioc (0 : ℝ) 1 := h
        rw [Set.indicator_of_notMem hz'] at hh
        rw [show A*K z = ENNReal.ofReal ((2*Real.log n)*F z) by dsimp [A,K]; rw [ENNReal.ofReal_mul hA]]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by simpa only [add_zero] using hh) hF)
    _ = A*(∫⁻ z in R, K z) + ∫⁻ z in R, J.indicator H z := by
      have hm : Measurable (fun z => A*K z) := measurable_const.mul hK
      rw [lintegral_add_left hm, lintegral_const_mul _ hK]
    _ ≤ _ := by
      apply add_le_add_right
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
      rw [lintegral_indicator hJ]
      exact aux_log_gamma_small_integral hm hb

lemma aux_log_gamma_mass_bound {m n : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (∫⁻ z in Set.Ioc 0 (p*(n : ℝ)^2), aux_logGammaWeight (p := p) m n z) ≤
      ENNReal.ofReal ((2*Real.exp (2*(Real.exp 1-1)) + (Real.log 2)⁻¹) * Real.log n) := by
  let b := Real.exp 1-1
  have hb : 2*b ≤ (m : ℝ) := by
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [b]
    linarith [Real.exp_one_lt_three]
  have hlt : b/(m : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [b]
    linarith [Real.exp_one_lt_three])
  have hm' : 1 ≤ m := by omega
  have hmass :
      (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (b/(m : ℝ)*z)*aux_gamma_density m z)) ≤
        ENNReal.ofReal (Real.exp (2*b)) := by
    rw [aux_gamma_lmgf m hm' hlt]
    apply ENNReal.ofReal_le_ofReal
    have h := aux_gamma_weight_mass_bound m (by omega) hb
    rw [aux_gamma_weight_mass m (by omega)] at h
    exact h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  have hlogn : 0 ≤ Real.log n := hlog₂.le.trans hlog
  have hpow : (2 : ℝ)⁻¹ ^ (m-2) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hrem : (2 : ℝ)⁻¹ ^ (m-2) ≤ (Real.log 2)⁻¹ * Real.log n :=
    hpow.trans (by
      have h := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlog₂.le)
      rwa [inv_mul_cancel₀ hlog₂.ne'] at h)
  have h := aux_log_gamma_integral_split (m := m) (n := n) (by omega) (by omega) hp Set.univ
  simp only [Set.univ_inter, Set.inter_univ] at h
  refine h.trans ?_
  calc
    _ ≤ ENNReal.ofReal (2*Real.log n) * ENNReal.ofReal (Real.exp (2*b)) +
          ENNReal.ofReal ((Real.log 2)⁻¹ * Real.log n) :=
      add_le_add (mul_le_mul' le_rfl hmass) (ENNReal.ofReal_le_ofReal hrem)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hlogn), ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (by norm_num) hlogn) (Real.exp_nonneg _))
        (mul_nonneg (inv_nonneg.mpr hlog₂.le) hlogn)]
      congr 1
      dsimp [b]
      ring

lemma aux_log_gamma_tail_pointwise {n m : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n) (hmn : n ≤ 2*m)
    {p θ κ : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hκ : 0 < κ)
    (hhi : (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | (1+θ)*(m : ℝ) < z},
      ENNReal.ofReal (Real.exp ((Real.exp 1-1)/(m : ℝ)*z) * aux_gamma_density m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)))
    (hlo : (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | z < (1-θ)*(m : ℝ)},
      ENNReal.ofReal (Real.exp ((Real.exp 1-1)/(m : ℝ)*z) * aux_gamma_density m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m))) :
    (∫⁻ z in {z : ℝ | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)} ∩
        Set.Ioc 0 (p*(n : ℝ)^2), aux_logGammaWeight (p := p) m n z) ≤
      ENNReal.ofReal ((4*Real.log n + 4) *
        Real.exp (-(min κ (Real.log 2)) / 2 * (n : ℝ))) := by
  let D := {z : ℝ | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)}
  let F (z : ℝ) := ENNReal.ofReal (Real.exp ((Real.exp 1-1)/(m : ℝ)*z) * aux_gamma_density m z)
  let rate := min κ (Real.log 2)
  let Q := Real.exp (-rate / 2 * (n : ℝ))
  have hRate : 0 < rate := lt_min hκ (Real.log_pos (by norm_num))
  have hmn' : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hmn
  have hrate (x : ℝ) (hx : rate ≤ x) : Real.exp (-x*m) ≤ Q := by
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right hx (show 0 ≤ (m : ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hmn' hRate.le
    linarith only [h₁, h₂]
  have hD : Set.Ioi (0 : ℝ) ∩ D =
      (Set.Ioi 0 ∩ {z : ℝ | (1+θ)*(m : ℝ) < z}) ∪ (Set.Ioi 0 ∩ {z : ℝ | z < (1-θ)*(m : ℝ)}) := by
    ext z
    simp only [D, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hT : (∫⁻ z in Set.Ioi 0 ∩ D, F z) ≤ ENNReal.ofReal (2*Q) := by
    rw [hD]
    refine (lintegral_union_le F _ _).trans ((add_le_add hhi hlo).trans ?_)
    rw [two_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (hrate κ (min_le_left _ _)))
      (ENNReal.ofReal_le_ofReal (hrate κ (min_le_left _ _)))
  have hsmall : (2 : ℝ)⁻¹^(m-2) ≤ 4*Q := by
    have hme : ((m-2 : ℕ) : ℝ) = (m : ℝ)-2 := Nat.cast_sub (by omega)
    calc
      _ = Real.exp (-(Real.log 2) * ((m : ℝ)-2)) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg, ← Real.exp_nat_mul,
          hme, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      _ = 4*Real.exp (-(Real.log 2)*m) := by
        rw [show -(Real.log 2)*((m : ℝ)-2) =
          (2 : ℕ)*Real.log 2 + (-(Real.log 2)*m) by push_cast; ring, Real.exp_add, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrate (Real.log 2) (min_le_right _ _)) (by norm_num)
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  refine (aux_log_gamma_integral_split (by omega) (by omega) hp D).trans ?_
  calc
    _ ≤ ENNReal.ofReal (2*Real.log n) * ENNReal.ofReal (2*Q) + ENNReal.ofReal (4*Q) :=
      add_le_add (mul_le_mul' le_rfl hT) (ENNReal.ofReal_le_ofReal hsmall)
    _ = _ := by
      have h₂ : 0 ≤ 2*Real.log n := by positivity
      have hQ : 0 ≤ Q := Real.exp_nonneg _
      rw [← ENNReal.ofReal_mul h₂, ← ENNReal.ofReal_add (mul_nonneg h₂ (by positivity))
        (by positivity)]
      congr 1
      ring

lemma aux_log_gamma_prefactor {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (4*Real.log n + 4) * Real.exp (-a*(n : ℝ)) ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => a*(n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have h₁ : Tendsto (fun n : ℕ => (4/a)*(a*(n : ℝ) * Real.exp (-(a*(n : ℝ))))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul (4/a)
  have h₂ : Tendsto (fun n : ℕ => 4 * Real.exp (-(a*(n : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (4 : ℝ)
  have h := h₁.add h₂
  simp only [add_zero] at h
  filter_upwards [(tendsto_order.mp h).2 1 zero_lt_one, eventually_ge_atTop (1 : ℕ)] with n hn hpos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL := Real.log_le_sub_one_of_pos hn'
  have hm : (4/a)*(a*(n : ℝ)*Real.exp (-(a*(n : ℝ)))) =
      4*(n : ℝ)*Real.exp (-(a*(n : ℝ))) := by field_simp
  rw [hm, ← add_mul, ← neg_mul] at hn
  exact (mul_le_mul_of_nonneg_right (by linarith only [hL] : 4*Real.log n+4 ≤ 4*(n : ℝ)+4)
    (Real.exp_nonneg _)).trans hn.le

lemma aux_log_gamma_weight (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ a > 0, ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (p : ℝ), n ≤ 2*m →
      p ∈ Set.Ioc (0 : ℝ) 1 →
      ((∫⁻ z in Set.Ioc 0 (p*(n : ℝ)^2), aux_logGammaWeight (p := p) m n z) ≤
        ENNReal.ofReal ((2*Real.exp (2*(Real.exp 1-1)) + (Real.log 2)⁻¹) * Real.log n)) ∧
      (∫⁻ z in {z : ℝ | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)} ∩
        Set.Ioc 0 (p*(n : ℝ)^2), aux_logGammaWeight (p := p) m n z) ≤
        ENNReal.ofReal (Real.exp (-a*(n : ℝ))) := by
  obtain ⟨κ, hκ, he⟩ := aux_gamma_tail (Real.exp 1-1) θ hθ hθ'
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  let a := min κ (Real.log 2) / 4
  have ha : 0 < a := div_pos (lt_min hκ (Real.log_pos (by norm_num))) (by norm_num)
  refine ⟨a, ha, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * max M 4), aux_log_gamma_prefactor ha] with n hn hA m p hnm hp
  have hm : max M 4 ≤ m := by omega
  have hh := hM m ((le_max_left _ _).trans hm)
  have hnm' : 4 ≤ m := (le_max_right _ _).trans hm
  have hn₂ : 2 ≤ n := by
    have h := le_max_right M 4
    omega
  refine ⟨aux_log_gamma_mass_bound hnm' hn₂ hp,
    (aux_log_gamma_tail_pointwise hnm' hn₂ hnm hp hκ hh.1 hh.2).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [show -(min κ (Real.log 2))/2*(n : ℝ) = (-a*(n : ℝ)) + (-a*(n : ℝ)) by dsimp [a]; ring,
    Real.exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) hA

def aux_pickSupport {J n : ℕ} (g : Fin J ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.map g

lemma aux_pickSupport_card {J n : ℕ} (g : Fin J ↪ Fin n) :
    (aux_pickSupport g).card = J := by simp [aux_pickSupport]

lemma aux_pickSupport_mem {J n : ℕ} (g : Fin J ↪ Fin n) (i : Fin n) :
    i ∈ aux_pickSupport g ↔ ∃ j : Fin J, g j = i := by simp [aux_pickSupport]

lemma aux_pickSupport_product {J n : ℕ} (g : Fin J ↪ Fin n) (π : Fin n → ℝ) :
    (∏ i ∈ aux_pickSupport g, π i) = ∏ j : Fin J, π (g j) := by simp [aux_pickSupport]

lemma aux_pick_fiber_card {J n : ℕ} {s : Finset (Fin n)} (hs : s.card = J) :
    ((Finset.univ : Finset (Fin J ↪ Fin n)).filter (fun f => aux_pickSupport f = s)).card = J.factorial := by
  classical
  let S := (Finset.univ : Finset (Fin J ↪ Fin n)).filter (fun f => aux_pickSupport f = s)
  have hS (f : S) : aux_pickSupport f.val = s := (Finset.mem_filter.mp f.2).2
  let e (f : S) : Fin J ≃ s := by
    let φ (j : Fin J) : s := ⟨f.val j, hS f ▸ (aux_pickSupport_mem f.val _).mpr ⟨j,rfl⟩⟩
    apply Equiv.ofBijective φ
    refine ⟨fun _ _ h => f.val.injective (congrArg Subtype.val h), ?_⟩
    intro i
    obtain ⟨j,hj⟩ := (aux_pickSupport_mem f.val i).mp ((hS f).symm ▸ i.2)
    exact ⟨j, Subtype.ext hj⟩
  have hinj : Function.Injective e := by
    intro f g h
    apply Subtype.ext
    exact DFunLike.ext f.val g.val fun j => congrArg (fun Q : Fin J ≃ s => (Q j).val) h
  have hsurj : Function.Surjective e := by
    intro f
    let g : Fin J ↪ Fin n := ⟨fun j => (f j).val, Subtype.val_injective.comp f.injective⟩
    have hg : aux_pickSupport g = s := by
      ext i
      rw [aux_pickSupport_mem]
      constructor
      · rintro ⟨j,rfl⟩
        exact (f j).2
      · intro hi
        exact ⟨f.symm ⟨i,hi⟩, congrArg Subtype.val (f.apply_symm_apply ⟨i,hi⟩)⟩
    let x : S := ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
    exact ⟨x, Equiv.ext fun _ => Subtype.ext rfl⟩
  change S.card = _
  rw [← Fintype.card_coe, Fintype.card_congr (Equiv.ofBijective e ⟨hinj,hsurj⟩)]
  have h : Nonempty (Fin J ≃ s) := Fintype.card_eq.mp (by simp [hs])
  obtain ⟨f⟩ := h
  simp [Fintype.card_equiv f]

lemma aux_pick_weight_sum (J n : ℕ) (π : Fin n → ℝ) :
    (∑ g : Fin J ↪ Fin n, ∏ j : Fin J, π (g j)) =
      (J.factorial : ℝ) * aux_esymmEval J π := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard J
  have hP : ∀ g ∈ (Finset.univ : Finset (Fin J ↪ Fin n)), aux_pickSupport g ∈ P :=
    fun g _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, aux_pickSupport_card g⟩
  rw [← Finset.sum_fiberwise_of_maps_to hP (fun g => ∏ j : Fin J, π (g j))]
  unfold aux_esymmEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  let S := (Finset.univ : Finset (Fin J ↪ Fin n)).filter (fun f => aux_pickSupport f = s)
  change (∑ g ∈ S, ∏ j : Fin J, π (g j)) = _
  rw [Finset.sum_congr rfl (fun g hg => by
    rw [← aux_pickSupport_product, (Finset.mem_filter.mp hg).2])]
  rw [Finset.sum_const, nsmul_eq_mul, aux_pick_fiber_card (Finset.mem_powersetCard.mp hs).2]

lemma aux_distinct_picks_mass (J n : ℕ) [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (ν : Measure (Fin n)) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : Fin J => ν)).real {f : Fin J → Fin n | Function.Injective f} =
      (J.factorial : ℝ) * aux_esymmEval J (fun i => ν.real {i}) := by
  classical
  let E (g : Fin J ↪ Fin n) : Set (Fin J → Fin n) := {(g : Fin J → Fin n)}
  have hE : {f : Fin J → Fin n | Function.Injective f} = ⋃ g, E g := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, E, Set.mem_singleton_iff]
    constructor
    · intro hf
      exact ⟨⟨f,hf⟩,rfl⟩
    · rintro ⟨g,rfl⟩
      exact g.injective
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro f g hfg
    exact Set.disjoint_singleton.mpr (fun h => hfg (DFunLike.coe_injective h))
  rw [hE, measureReal_def, measure_iUnion hd (fun _ => measurableSet_singleton _), tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rw [← aux_pick_weight_sum]
  exact Finset.sum_congr rfl (fun f _ => by simp [E, Measure.pi_singleton, ENNReal.toReal_prod, measureReal_def])

lemma aux_descFactorial_div (n J : ℕ) (hn : 0 < n) (hJ : J ≤ n) :
    (n.descFactorial J : ℝ) * ((n : ℝ)⁻¹)^J =
      ∏ j ∈ Finset.range J, (1 - (j : ℝ)/n) := by
  have hm : ((n : ℝ)⁻¹)^J = ∏ _j ∈ Finset.range J, (n : ℝ)⁻¹ := by simp
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hm, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Nat.cast_sub (hj.le.trans hJ)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma aux_sum_uniform_picks (n J : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.range J, (j : ℝ)/n) = (J : ℝ)*((J : ℝ)-1)/(2*(n : ℝ)) := by
  by_cases hJ : J = 0
  · subst J
    simp
  have hsum : (∑ j ∈ Finset.range J, (j : ℝ))*2 = (J : ℝ)*((J : ℝ)-1) := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (Finset.sum_range_id_mul_two J)
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_sub (Nat.pos_of_ne_zero hJ), Nat.cast_ofNat, Nat.cast_one] using h
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linarith

lemma aux_distinct_picks (J n : ℕ) (hn : 0 < n) (hJ : J ≤ n)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (ν : Measure (Fin n)) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : Fin J => ν)) {f : Fin J → Fin n | Function.Injective f} ≤
      ENNReal.ofReal (Real.exp (-(J : ℝ)*((J : ℝ)-1)/(2*(n : ℝ)))) := by
  have hs : (∑ i : Fin n, ν.real {i}) = 1 := by simp [measureReal_def, ← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rw [← ofReal_measureReal (measure_ne_top _ _), aux_distinct_picks_mass]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (J.factorial : ℝ) * ((n.choose J : ℝ) * ((∑ i : Fin n, ν.real {i})/(n : ℝ))^J) :=
      mul_le_mul_of_nonneg_left (aux_esymm hn J _ (fun _ => measureReal_nonneg)) (by positivity)
    _ = ∏ j ∈ Finset.range J, (1 - (j : ℝ)/n) := by
      rw [hs, one_div, ← mul_assoc, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        aux_descFactorial_div n J hn hJ]
    _ ≤ Real.exp (-∑ j ∈ Finset.range J, (j : ℝ)/n) := by
      refine aux_prod_one_sub_le_exp_neg _ _ fun j hj => ?_
      have h : (j : ℝ) ≤ n := by
        exact_mod_cast ((Finset.mem_range.mp hj).le.trans hJ)
      exact (div_le_one (by exact_mod_cast hn)).mpr h
    _ = _ := by rw [aux_sum_uniform_picks n J hn]; congr 1; ring

lemma aux_distinct_picks_linear (J n : ℕ) (hn : 0 < n) (hJ : J ≤ n)
    {ρ : ℝ} (hρ : 0 < ρ) (h₁ : ρ*n/2 ≤ (J : ℝ)) (h₂ : ρ*n/3 ≤ (J : ℝ)-1)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (ν : Measure (Fin n)) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : Fin J => ν)) {f : Fin J → Fin n | Function.Injective f} ≤
      ENNReal.ofReal (Real.exp (-(ρ^2*(n : ℝ)/12))) := by
  refine (aux_distinct_picks J n hn hJ ν).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := mul_le_mul h₁ h₂ (by positivity : 0 ≤ ρ*(n : ℝ)/3) (by positivity : 0 ≤ (J : ℝ))
  have he : -(J : ℝ)*((J : ℝ)-1) ≤ -(ρ^2*(n : ℝ)/12) * (2*(n : ℝ)) := by
    nlinarith only [hh]
  exact (div_le_iff₀ (by positivity)).mpr he

def aux_cycleGapEvent (x y : unitInterval) (B : Set ℝ) : Set (Bool × ℝ × ℝ) :=
  {true} ×ˢ (({u | (x : ℝ) < u ∧ u-(x : ℝ) ∈ B}) ×ˢ Set.Iio (y : ℝ))

lemma aux_cycle_gap_event_measurable (x y : unitInterval) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (aux_cycleGapEvent x y B) :=
  (measurableSet_singleton _).prod ((measurableSet_Ioi.inter ((measurable_id.sub_const _) hB)).prod measurableSet_Iio)

lemma aux_cycle_gap_nonblocking (x y : unitInterval) (B : Set ℝ) :
    aux_cycleGapEvent x y B ⊆ aux_nonBlockingEdge (some x) (some y) := by
  rintro ⟨a,u,v⟩ ⟨ha, hu, hv⟩ hbad
  exact (not_lt_of_ge hu.1.le) hbad.2.1

lemma aux_cycle_gap_score_mass (x : unitInterval) {B : Set ℝ} (hB : MeasurableSet B)
    (hsub : B ⊆ Set.Ioc 0 (1-(x : ℝ))) :
    aux_unitScore {u | (x : ℝ) < u ∧ u-(x : ℝ) ∈ B} = volume B := by
  let f (u : ℝ) := u - (x : ℝ)
  have hme : Measurable f := measurable_id.sub_const _
  have he : {u | (x : ℝ) < u ∧ u-(x : ℝ) ∈ B} = f ⁻¹' B := by
    ext u
    constructor
    · exact And.right
    · intro hu
      have hu' := hsub hu
      exact ⟨by linarith only [hu'.1], hu⟩
  have hs : f ⁻¹' B ⊆ Set.Icc (0 : ℝ) 1 := by
    intro u hu
    have hu' := hsub hu
    exact ⟨by linarith only [hu'.1, x.2.1], by linarith only [hu'.2]⟩
  rw [he, aux_unitScore, Measure.restrict_apply (hme hB), Set.inter_eq_left.mpr hs]
  have hm : MeasurePreserving f volume volume := by
    simpa [f, sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ) (-(x : ℝ)))
  exact hm.measure_preimage hB.nullMeasurableSet

lemma aux_cycle_candidate_density (p : unitInterval) (x y : unitInterval)
    (hpos : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) {B : Set ℝ} (hB : MeasurableSet B)
    (hsub : B ⊆ Set.Ioc 0 (1-(x : ℝ))) :
    ProbabilityTheory.cond (aux_edgeLaw p) (aux_nonBlockingEdge (some x) (some y))
      (aux_cycleGapEvent x y B) =
      ENNReal.ofReal ((p : ℝ)*(y : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y : ℝ))) * volume B := by
  have := aux_unitScore_probability
  have hA : MeasurableSet (aux_nonBlockingEdge (some x) (some y)) :=
    ((measurableSet_singleton _).prod (measurableSet_Iio.prod measurableSet_Iio)).compl
  have hprob : ProbabilityTheory.bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
    simp [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal_of_nonneg p.2.1]
    rfl
  have hy : aux_unitScore (Set.Iio (y : ℝ)) = ENNReal.ofReal (y : ℝ) :=
    aux_score_acceptable_mass (some y)
  rw [ProbabilityTheory.cond_apply hA, Set.inter_eq_right.mpr (aux_cycle_gap_nonblocking x y B),
    aux_nonblockingEdge_mass, aux_effectiveScore, aux_effectiveScore, aux_cycleGapEvent, aux_edgeLaw,
    Measure.prod_prod, Measure.prod_prod, hprob, aux_cycle_gap_score_mass x hB hsub, hy,
    ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_mul p.2.1, div_eq_mul_inv]
  ac_rfl

noncomputable def aux_cycleConditionalEdge (p : unitInterval) (x y : unitInterval) :
    Measure (Bool × ℝ × ℝ) :=
  ProbabilityTheory.cond (aux_edgeLaw p) (aux_nonBlockingEdge (some x) (some y))

lemma aux_cycle_conditional_edge_probability (p : unitInterval) (x y : unitInterval)
    (h : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) :
    IsProbabilityMeasure (aux_cycleConditionalEdge p x y) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  apply ProbabilityTheory.cond_isProbabilityMeasure
  rw [aux_nonblockingEdge_mass]
  exact (ENNReal.ofReal_pos.mpr h).ne'

lemma aux_cycle_condition_rows {ι : Type*} {κ : ι → Type*} [Fintype ι] [∀ i, Fintype (κ i)]
    (p : unitInterval) (x : ι → unitInterval) (y : ∀ i, κ i → unitInterval) :
    let B (i : ι) (j : κ i) := aux_nonBlockingEdge (some (x i)) (some (y i j))
    ProbabilityTheory.cond
      (Measure.pi fun i : ι => Measure.pi fun _ : κ i => aux_edgeLaw p)
      (Set.univ.pi fun i => Set.univ.pi (B i)) =
        Measure.pi (fun i : ι => Measure.pi (fun j : κ i => aux_cycleConditionalEdge p (x i) (y i j))) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let B (i : ι) (j : κ i) := aux_nonBlockingEdge (some (x i)) (some (y i j))
  have hB (i : ι) (j : κ i) : MeasurableSet (B i j) :=
    ((measurableSet_singleton _).prod (measurableSet_Iio.prod measurableSet_Iio)).compl
  dsimp only
  change ProbabilityTheory.cond _ (Set.univ.pi fun i => Set.univ.pi (B i)) = _
  rw [aux_restrict_product _ _ (fun i => MeasurableSet.univ_pi (hB i))]
  congr 1
  funext i
  exact aux_restrict_product _ _ (hB i)

lemma aux_cycle_row_functions_indep {ι : Type*} {κ Z : ι → Type*} [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, MeasurableSpace (Z i)]
    (p : unitInterval) (x : ι → unitInterval) (y : ∀ i, κ i → unitInterval)
    (hpos : ∀ i j, 0 < 1-(p : ℝ)*(x i : ℝ)*(y i j : ℝ))
    (f : ∀ i, (κ i → Bool × ℝ × ℝ) → Z i) (hf : ∀ i, Measurable (f i)) :
    let B (i : ι) (j : κ i) := aux_nonBlockingEdge (some (x i)) (some (y i j))
    ProbabilityTheory.iIndepFun (fun i a => f i (a i))
      (ProbabilityTheory.cond
        (Measure.pi fun i : ι => Measure.pi fun _ : κ i => aux_edgeLaw p)
        (Set.univ.pi fun i => Set.univ.pi (B i))) := by
  dsimp only
  rw [aux_cycle_condition_rows]
  have (i : ι) (j : κ i) : IsProbabilityMeasure (aux_cycleConditionalEdge p (x i) (y i j)) :=
    aux_cycle_conditional_edge_probability p (x i) (y i j) (hpos i j)
  have (i : ι) : IsProbabilityMeasure
      (Measure.pi fun j : κ i => aux_cycleConditionalEdge p (x i) (y i j)) := inferInstance
  exact ProbabilityTheory.iIndepFun_pi (fun i => (hf i).aemeasurable)

lemma aux_cycle_candidate_cdf (p : unitInterval) (x y : unitInterval)
    (hpos : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1-(x : ℝ)) :
    aux_cycleConditionalEdge p x y (aux_cycleGapEvent x y (Set.Ioc 0 v)) =
      ENNReal.ofReal (((p : ℝ)*(y : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y : ℝ))) * v) := by
  rw [aux_cycleConditionalEdge,
    aux_cycle_candidate_density p x y hpos measurableSet_Ioc
      (Set.Ioc_subset_Ioc_right hv'), Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_mul (div_nonneg (mul_nonneg p.2.1 y.2.1) hpos.le)]

def aux_cycleRowMinimal {κ : Type*} (x : unitInterval) (y : κ → unitInterval)
    (row : κ → Bool × ℝ × ℝ) (j : κ) : Prop :=
  row j ∈ aux_cycleGapEvent x (y j) Set.univ ∧
    ∀ l, row l ∈ aux_cycleGapEvent x (y l) Set.univ → (row j).2.1 ≤ (row l).2.1

lemma aux_cycle_row_minimal_measurable {κ : Type*} [Countable κ] (x : unitInterval)
    (y : κ → unitInterval) (j : κ) :
    MeasurableSet {row | aux_cycleRowMinimal x y row j} := by
  have h (l : κ) : MeasurableSet {row : κ → Bool × ℝ × ℝ |
      row l ∈ aux_cycleGapEvent x (y l) Set.univ} :=
    measurable_pi_apply l (aux_cycle_gap_event_measurable x (y l) MeasurableSet.univ)
  have hle (l : κ) : MeasurableSet {row : κ → Bool × ℝ × ℝ | (row j).2.1 ≤ (row l).2.1} :=
    measurableSet_le (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j)))
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply l)))
  rw [show {row | aux_cycleRowMinimal x y row j} =
    {row | row j ∈ aux_cycleGapEvent x (y j) Set.univ} ∩
      ⋂ l, ({row | row l ∈ aux_cycleGapEvent x (y l) Set.univ}ᶜ ∪
        {row | (row j).2.1 ≤ (row l).2.1}) by
        ext row
        simp only [aux_cycleRowMinimal, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_union, Set.mem_compl_iff]
        congr 1
        simp [imp_iff_not_or]]
  exact (h j).inter (MeasurableSet.iInter fun l => (h l).compl.union (hle l))

lemma aux_cycle_row_minimal_unique {κ : Type*} (x : unitInterval) (y : κ → unitInterval)
    (row : κ → Bool × ℝ × ℝ) (hinj : Function.Injective fun j => (row j).2.1)
    {i j : κ} (hi : aux_cycleRowMinimal x y row i) (hj : aux_cycleRowMinimal x y row j) : i = j :=
  hinj ((hi.2 j hj.1).antisymm (hj.2 i hi.1))

lemma aux_cycle_row_outputs_indep {ι : Type*} {κ : ι → Type*}
    [Fintype ι] [∀ i, Fintype (κ i)] (p : unitInterval)
    (x : ι → unitInterval) (y : ∀ i, κ i → unitInterval)
    (hpos : ∀ i j, 0 < 1-(p : ℝ)*(x i : ℝ)*(y i j : ℝ)) :
    let B (i : ι) (j : κ i) := aux_nonBlockingEdge (some (x i)) (some (y i j))
    ProbabilityTheory.iIndepFun
      (fun i a j => (aux_cycleRowMinimal (x i) (y i) (a i) j, (a i j).2.1-(x i : ℝ)))
      (ProbabilityTheory.cond
        (Measure.pi fun i : ι => Measure.pi fun _ : κ i => aux_edgeLaw p)
        (Set.univ.pi fun i => Set.univ.pi (B i))) := by
  dsimp only
  refine aux_cycle_row_functions_indep p x y hpos
    (fun i row j => (aux_cycleRowMinimal (x i) (y i) row j, (row j).2.1-(x i : ℝ))) ?_
  intro i
  apply measurable_pi_iff.mpr
  intro j
  apply Measurable.prodMk
  · apply measurable_to_prop
    simpa only [Set.preimage_singleton_true] using aux_cycle_row_minimal_measurable (x i) (y i) j
  · exact (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j))).sub_const _

lemma aux_cycle_candidate_nohit (p : unitInterval) (x y : unitInterval)
    (hpos : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1-(x : ℝ)) :
    aux_cycleConditionalEdge p x y (aux_cycleGapEvent x y (Set.Ioc 0 v))ᶜ =
      ENNReal.ofReal (1 - ((p : ℝ)*(y : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y : ℝ)))*v) := by
  have := aux_cycle_conditional_edge_probability p x y hpos
  rw [prob_compl_eq_one_sub (aux_cycle_gap_event_measurable _ _ measurableSet_Ioc),
    aux_cycle_candidate_cdf p x y hpos hv hv', ENNReal.ofReal_sub,
    ENNReal.ofReal_one]
  exact mul_nonneg (div_nonneg (mul_nonneg p.2.1 y.2.1) hpos.le) hv

lemma aux_cycle_conditional_score_mem (p : unitInterval) (x y : unitInterval) :
    ∀ᵐ z ∂aux_cycleConditionalEdge p x y, z.2.1 ∈ Set.Icc (0 : ℝ) 1 := by
  have := aux_unitScore_probability
  have h : MeasurePreserving (fun z : Bool × ℝ × ℝ => z.2.1) (aux_edgeLaw p) aux_unitScore :=
    (measurePreserving_fst (μ := aux_unitScore) (ν := aux_unitScore)).comp
      (measurePreserving_snd (μ := ProbabilityTheory.bernoulliMeasure true false p)
        (ν := aux_unitScore.prod aux_unitScore))
  exact (ProbabilityTheory.cond_absolutelyContinuous (μ := aux_edgeLaw p)
    (s := aux_nonBlockingEdge (some x) (some y))).ae_le
    (h.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc))

lemma aux_cycle_candidate_gap_law (p : unitInterval) (x y : unitInterval)
    (hpos : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) :
    ((aux_cycleConditionalEdge p x y).restrict (aux_cycleGapEvent x y Set.univ)).map
      (fun z => z.2.1-(x : ℝ)) =
      ((volume : Measure ℝ).restrict (Set.Ioc 0 (1-(x : ℝ)))).withDensity
        (fun _ => ENNReal.ofReal ((p : ℝ)*(y : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y : ℝ)))) := by
  let F (z : Bool × ℝ × ℝ) : ℝ := z.2.1-(x : ℝ)
  let A := aux_cycleGapEvent x y Set.univ
  let μ := aux_cycleConditionalEdge p x y
  let S := Set.Ioc 0 (1-(x : ℝ))
  let a := ENNReal.ofReal ((p : ℝ)*(y : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y : ℝ)))
  have hF : Measurable F := (measurable_fst.comp measurable_snd).sub_const _
  ext B hB
  change (μ.restrict A).map F B = ((volume : Measure ℝ).restrict S).withDensity (fun _ => a) B
  rw [Measure.map_apply hF hB, Measure.restrict_apply (hF hB),
    withDensity_apply _ hB, lintegral_const, Measure.restrict_restrict hB,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]
  have hE : (F ⁻¹' B ∩ A : Set (Bool × ℝ × ℝ)) =ᵐ[μ] aux_cycleGapEvent x y (B ∩ S) := by
    filter_upwards [aux_cycle_conditional_score_mem p x y] with z hz
    change (z ∈ F ⁻¹' B ∩ A) ↔ (z ∈ aux_cycleGapEvent x y (B ∩ S))
    have hS (h : (x : ℝ) < z.2.1) : F z ∈ S :=
      ⟨sub_pos.mpr h, sub_le_sub_right hz.2 _⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, A, aux_cycleGapEvent,
      Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    change (F z ∈ B ∧ z.1 ∈ {true} ∧ ((x : ℝ) < z.2.1) ∧ z.2.2 ∈ Set.Iio (y : ℝ)) ↔ _
    constructor
    · rintro ⟨hB',ha,hu,hv⟩
      exact ⟨ha, ⟨hu,hB',hS hu⟩,hv⟩
    · rintro ⟨ha,⟨hu,hB',_⟩,hv⟩
      exact ⟨hB',ha,hu,hv⟩
  rw [measure_congr hE]
  simpa only [μ, S, a, aux_cycleConditionalEdge, mul_comm] using
    aux_cycle_candidate_density p x y hpos (hB.inter measurableSet_Ioc) Set.inter_subset_right

noncomputable def aux_cycleRowGaps {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.filter fun j => row j ∈ aux_cycleGapEvent x (y j) Set.univ).image
    (fun j => (row j).2.1-(x : ℝ))

noncomputable def aux_cycleMinGap {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) : ℝ := by
  classical
  let S := aux_cycleRowGaps x y row
  exact if h : S.Nonempty then S.min' h else 0

lemma aux_cycle_row_gaps_mem {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) (v : ℝ) :
    v ∈ aux_cycleRowGaps x y row ↔
      ∃ j, row j ∈ aux_cycleGapEvent x (y j) Set.univ ∧ (row j).2.1-(x : ℝ) = v := by
  classical
  simp [aux_cycleRowGaps, Finset.mem_image, and_assoc]

lemma aux_cycle_min_gap_nonneg {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) :
    0 ≤ aux_cycleMinGap x y row := by
  classical
  dsimp only [aux_cycleMinGap]
  split
  · rename_i h
    obtain ⟨j, hj, he⟩ := (aux_cycle_row_gaps_mem x y row _).mp (Finset.min'_mem _ h)
    rw [← he]
    exact sub_nonneg.mpr hj.2.1.1.le
  · exact le_rfl

lemma aux_cycle_min_gap_gt {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) {v : ℝ} (hv : 0 ≤ v) :
    v < aux_cycleMinGap x y row ↔
      (∃ j, row j ∈ aux_cycleGapEvent x (y j) Set.univ) ∧
        ∀ j, row j ∉ aux_cycleGapEvent x (y j) (Set.Ioc 0 v) := by
  classical
  let S := aux_cycleRowGaps x y row
  by_cases h : S.Nonempty
  · have hEx : ∃ j, row j ∈ aux_cycleGapEvent x (y j) Set.univ := by
      obtain ⟨w, hw⟩ := h
      obtain ⟨j,hj,_⟩ := (aux_cycle_row_gaps_mem x y row w).mp hw
      exact ⟨j,hj⟩
    simp only [hEx, true_and]
    rw [show aux_cycleMinGap x y row = S.min' h by simp [aux_cycleMinGap, S, h]]
    constructor
    · intro hmin j hj
      have hj' : row j ∈ aux_cycleGapEvent x (y j) Set.univ := ⟨hj.1, ⟨hj.2.1.1, trivial⟩, hj.2.2⟩
      have hg : (row j).2.1-(x : ℝ) ∈ S := (aux_cycle_row_gaps_mem x y row _).mpr ⟨j,hj',rfl⟩
      exact (hmin.trans_le (Finset.min'_le _ _ hg)).not_ge hj.2.1.2.2
    · intro hNo
      obtain ⟨j,hj,he⟩ := (aux_cycle_row_gaps_mem x y row _).mp (Finset.min'_mem S h)
      rw [← he]
      refine lt_of_not_ge fun hle => hNo j ?_
      exact ⟨hj.1, ⟨hj.2.1.1, sub_pos.mpr hj.2.1.1, hle⟩, hj.2.2⟩
  · rw [show aux_cycleMinGap x y row = 0 by simp [aux_cycleMinGap, S, h]]
    refine ⟨fun hv' => (hv.not_gt hv').elim, ?_⟩
    rintro ⟨⟨j,hj⟩,_⟩
    exact (h ⟨_,(aux_cycle_row_gaps_mem x y row _).mpr ⟨j,hj,rfl⟩⟩).elim

lemma aux_cycle_min_gap_measurable {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) : Measurable (aux_cycleMinGap x y) := by
  apply measurable_of_Ioi
  intro v
  by_cases hv : 0 ≤ v
  · have he : aux_cycleMinGap x y ⁻¹' Set.Ioi v =
      (⋃ j, (fun row : κ → Bool × ℝ × ℝ => row j) ⁻¹' aux_cycleGapEvent x (y j) Set.univ) ∩
        ⋂ j, ((fun row : κ → Bool × ℝ × ℝ => row j) ⁻¹' aux_cycleGapEvent x (y j) (Set.Ioc 0 v))ᶜ := by
        ext row
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_iUnion,
          Set.mem_iInter, Set.mem_compl_iff]
        exact aux_cycle_min_gap_gt x y row hv
    rw [he]
    refine (MeasurableSet.iUnion fun j => measurable_pi_apply j
      (aux_cycle_gap_event_measurable _ _ MeasurableSet.univ)).inter ?_
    exact MeasurableSet.iInter fun j => (measurable_pi_apply j
      (aux_cycle_gap_event_measurable _ _ measurableSet_Ioc)).compl
  · have he : aux_cycleMinGap x y ⁻¹' Set.Ioi v = Set.univ := by
      ext row
      exact iff_true_intro ((lt_of_not_ge hv).trans_le (aux_cycle_min_gap_nonneg x y row))
    rw [he]
    exact MeasurableSet.univ

lemma aux_cycle_min_gap_le {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) (h : ∀ j, (row j).2.1 ≤ 1) :
    aux_cycleMinGap x y row ≤ 1-(x : ℝ) := by
  classical
  dsimp only [aux_cycleMinGap]
  split
  · rename_i hN
    obtain ⟨j, _, he⟩ := (aux_cycle_row_gaps_mem x y row _).mp (Finset.min'_mem _ hN)
    rw [← he]
    exact sub_le_sub_right (h j) _
  · exact sub_nonneg.mpr x.2.2

noncomputable def aux_cycleRowLaw {κ : Type*} [Fintype κ] (p : unitInterval)
    (x : unitInterval) (y : κ → unitInterval) : Measure (κ → Bool × ℝ × ℝ) :=
  Measure.pi fun j => aux_cycleConditionalEdge p x (y j)

lemma aux_cycle_row_aesupport {κ : Type*} [Fintype κ] (p : unitInterval)
    (x : unitInterval) (y : κ → unitInterval) (hpos : ∀ j, 0 < 1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) :
    ∀ᵐ row ∂aux_cycleRowLaw p x y, ∀ j, (row j).2.1 ≤ 1 := by
  have (j : κ) : IsProbabilityMeasure (aux_cycleConditionalEdge p x (y j)) :=
    aux_cycle_conditional_edge_probability p x (y j) (hpos j)
  refine ae_all_iff.mpr fun j => ?_
  exact ((measurePreserving_eval (fun j => aux_cycleConditionalEdge p x (y j)) j).quasiMeasurePreserving.ae
    (aux_cycle_conditional_score_mem p x (y j))).mono fun _ h => h.2

noncomputable def aux_cycleRate (p : unitInterval) (x y : unitInterval) : ℝ :=
  (p : ℝ)*(y : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y : ℝ))

lemma aux_cycle_rate_product_le (p : unitInterval) (x y : unitInterval)
    (hpos : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) {v : ℝ} (hv : v ≤ 1-(x : ℝ)) :
    aux_cycleRate p x y * v ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right p.2.2 y.2.1
  have hxy : (p : ℝ)*(y : ℝ) ≤ 1 := by simpa using h.trans (by simpa using y.2.2)
  rw [aux_cycleRate, div_mul_eq_mul_div, div_le_one hpos]
  refine (mul_le_mul_of_nonneg_left hv (mul_nonneg p.2.1 y.2.1)).trans ?_
  nlinarith only [hxy]

lemma aux_cycle_gap_tail {κ : Type*} [Fintype κ] (p : unitInterval) (x : unitInterval)
    (y : κ → unitInterval) (hpos : ∀ j, 0 < 1-(p : ℝ)*(x : ℝ)*(y j : ℝ))
    {r v : ℝ} (hr : r ≤ ∑ j, aux_cycleRate p x (y j)) (hv : 0 ≤ v) :
    aux_cycleRowLaw p x y {row | v < aux_cycleMinGap x y row} ≤
      ENNReal.ofReal (Real.exp (-r*v)) := by
  let μ := aux_cycleRowLaw p x y
  have (j : κ) : IsProbabilityMeasure (aux_cycleConditionalEdge p x (y j)) :=
    aux_cycle_conditional_edge_probability p x (y j) (hpos j)
  by_cases hV : v ≤ 1-(x : ℝ)
  · let T := Set.univ.pi fun j : κ => (aux_cycleGapEvent x (y j) (Set.Ioc 0 v))ᶜ
    calc
      _ ≤ μ T := measure_mono fun row h => by
        exact fun j _ => ((aux_cycle_min_gap_gt x y row hv).mp h).2 j
      _ = ∏ j : κ, ENNReal.ofReal (1-aux_cycleRate p x (y j)*v) := by
        dsimp only [μ, aux_cycleRowLaw, T]
        rw [Measure.pi_pi]
        exact Finset.prod_congr rfl fun j _ => aux_cycle_candidate_nohit p x (y j) (hpos j) hv hV
      _ ≤ _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ =>
          sub_nonneg.mpr (aux_cycle_rate_product_le p x (y j) (hpos j) hV))]
        apply ENNReal.ofReal_le_ofReal
        refine (aux_prod_one_sub_le_exp_neg _ _ (fun j _ =>
          aux_cycle_rate_product_le p x (y j) (hpos j) hV)).trans ?_
        rw [← Finset.sum_mul, Real.exp_le_exp]
        simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hr hv)
  · have he : {row | v < aux_cycleMinGap x y row} =ᵐ[μ] (∅ : Set (κ → Bool × ℝ × ℝ)) := by
      filter_upwards [aux_cycle_row_aesupport p x y hpos] with row hrow
      have h := (aux_cycle_min_gap_le x y row hrow).trans (le_of_not_ge hV)
      change (v < aux_cycleMinGap x y row) ↔ False
      exact iff_false_intro (not_lt.mpr h)
    rw [measure_congr he, measure_empty]
    exact bot_le

lemma aux_exp_tail_mgf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → ℝ) (hD : Measurable D) (hD₀ : ∀ ω, 0 ≤ D ω)
    (r : ℝ) (hr : 0 < r)
    (htail : ∀ v ≥ 0, μ {ω | v < D ω} ≤ ENNReal.ofReal (Real.exp (-r*v))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (r/2*D ω)) ∂μ) ≤ 2 := by
  let l := r/2
  let g (t : ℝ) := l * Real.exp (l*t)
  have hl : 0 < l := half_pos hr
  have hc : Continuous g := by unfold g; fun_prop
  have hanti (v : ℝ) : (∫ t in (0 : ℝ)..v, g t) = Real.exp (l*v)-1 := by
    have hder (t : ℝ) : HasDerivAt (fun t => Real.exp (l*t)) (g t) t := by
      simpa [g, mul_comm] using ((hasDerivAt_id t).const_mul l).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) (hc.intervalIntegrable _ _),
      mul_zero, Real.exp_zero]
  have hnonneg (ω : Ω) : 0 ≤ Real.exp (l*D ω)-1 := by
    exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hl.le (hD₀ ω)))
  let F (ω : Ω) := ENNReal.ofReal (Real.exp (l*D ω)-1)
  have hF : Measurable F := by unfold F; fun_prop
  have hC := lintegral_comp_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hD₀)
    hD.aemeasurable (g := g) (fun t _ => hc.intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun t => mul_nonneg hl.le (Real.exp_nonneg _))
  simp_rw [hanti] at hC
  have hE : (∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (l*Real.exp (-l*t))) = 1 := by
    have hI : IntegrableOn (fun t : ℝ => l*Real.exp (-l*t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0).const_mul l
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun t => mul_nonneg hl.le (Real.exp_nonneg _)), integral_const_mul,
      integral_exp_mul_Ioi (neg_neg_of_pos hl) 0, mul_zero, Real.exp_zero]
    rw [show l * (-1 / -l) = (1 : ℝ) by field_simp, ENNReal.ofReal_one]
  calc
    _ = 1 + ∫⁻ ω, F ω ∂μ := by
      have hOne : (∫⁻ _ : Ω, (1 : ENNReal) ∂μ) = 1 := by simp
      rw [← hOne, ← lintegral_add_left (f := fun _ : Ω => (1 : ENNReal)) measurable_const F]
      apply lintegral_congr
      intro ω
      dsimp [F]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hnonneg ω)]
      congr 1
      ring
    _ ≤ 1 + ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (l*Real.exp (-l*t)) := by
      apply add_le_add_right
      change (∫⁻ ω, ENNReal.ofReal (Real.exp (l*D ω)-1) ∂μ) ≤ _
      rw [hC]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine (mul_le_mul' (htail t ht.le) le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      dsimp [g]
      rw [show Real.exp (-r*t) * (l * Real.exp (l*t)) =
        l * (Real.exp (-r*t) * Real.exp (l*t)) by ring, ← Real.exp_add]
      congr 2
      dsimp [l]
      ring
    _ = 2 := by rw [hE]; norm_num

lemma aux_cycle_rate_ge (p : unitInterval) (x y : unitInterval)
    (h : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) :
    (p : ℝ)*(y : ℝ) ≤ aux_cycleRate p x y := by
  rw [aux_cycleRate, le_div_iff₀ h]
  exact mul_le_of_le_one_right (mul_nonneg p.2.1 y.2.1)
    (by linarith only [mul_nonneg (mul_nonneg p.2.1 x.2.1) y.2.1])

lemma aux_cycle_rate_sum_ge {n : ℕ} (p : unitInterval) (x : unitInterval)
    (y : Fin n → unitInterval) (i : Fin n)
    (h : ∀ j ∈ Finset.univ.erase i, 0 < 1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) :
    (p : ℝ)*((∑ j, (y j : ℝ))-1) ≤
      ∑ j : (Finset.univ.erase i : Finset (Fin n)), aux_cycleRate p x (y j) := by
  rw [Finset.sum_coe_sort (Finset.univ.erase i) (fun j => aux_cycleRate p x (y j))]
  calc
    _ ≤ (p : ℝ) * ∑ j ∈ Finset.univ.erase i, (y j : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ p.2.1
      linarith only [Finset.sum_erase_add (s := Finset.univ) (f := fun j => (y j : ℝ))
        (Finset.mem_univ i), (y i).2.2]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => aux_cycle_rate_ge p x (y j) (h j hj)

lemma aux_cycle_gap_rate_large {n : ℕ} (hn : 144 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    {Y : ℝ} (hY : (n : ℝ)/(6*Real.sqrt ((p : ℝ)*n)) ≤ Y) :
    Real.sqrt ((p : ℝ)*n)/24 ≤ (p : ℝ)*(Y-1)/2 := by
  let c := (p : ℝ)*n
  have hn' : (144 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < c := mul_pos hp (by linarith)
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hcn : c ≤ (n : ℝ) := by
    dsimp [c]
    simpa using mul_le_mul_of_nonneg_right p.2.2 (show (0 : ℝ) ≤ n by positivity)
  have hsn : Real.sqrt c ≤ Real.sqrt n := Real.sqrt_le_sqrt hcn
  have hrn : (12 : ℝ) ≤ Real.sqrt n := by
    have he : Real.sqrt (144 : ℝ) = 12 := by
      rw [show (144 : ℝ) = (12 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← he]
    exact Real.sqrt_le_sqrt hn'
  have hny : (12 : ℝ)*Real.sqrt c ≤ n := by
    have h := mul_le_mul hrn hsn hs.le (Real.sqrt_nonneg _)
    rw [← sq, Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)] at h
    exact h
  have hy' : 2 ≤ Y := ((le_div_iff₀ (by positivity : 0 < 6*Real.sqrt c)).mpr
    (by linarith only [hny])).trans hY
  have hpy : Real.sqrt c / 6 ≤ (p : ℝ)*Y := by
    have h := mul_le_mul_of_nonneg_left hY hp.le
    change (p : ℝ)*((n : ℝ)/(6*Real.sqrt c)) ≤ (p : ℝ)*Y at h
    rw [show (p : ℝ)*((n : ℝ)/(6*Real.sqrt c)) = Real.sqrt c/6 by
      rw [← mul_div_assoc]
      change c/(6*Real.sqrt c) = _
      calc
        c/(6*Real.sqrt c) = (Real.sqrt c)^2/(6*Real.sqrt c) :=
          congrArg (fun t => t/(6*Real.sqrt c)) (Real.sq_sqrt hc.le).symm
        _ = Real.sqrt c/6 := by field_simp] at h
    exact h
  have he := mul_le_mul_of_nonneg_left (show Y/2 ≤ Y-1 by linarith) hp.le
  linarith only [hpy, he]

lemma aux_cycle_gap_mgf {n : ℕ} (hn : 144 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    (x : unitInterval) (y : Fin n → unitInterval) (i : Fin n)
    (h : ∀ j ∈ Finset.univ.erase i, 0 < 1-(p : ℝ)*(x : ℝ)*(y j : ℝ))
    (hY : (n : ℝ)/(6*Real.sqrt ((p : ℝ)*n)) ≤ ∑ j, (y j : ℝ)) :
    let z (j : (Finset.univ.erase i : Finset (Fin n))) := y j
    let r := (p : ℝ)*((∑ j, (y j : ℝ))-1)
    (∀ v ≥ 0, aux_cycleRowLaw p x z {row | v < aux_cycleMinGap x z row} ≤
      ENNReal.ofReal (Real.exp (-r*v))) ∧
      (∫⁻ row, ENNReal.ofReal (Real.exp (r/2*aux_cycleMinGap x z row)) ∂aux_cycleRowLaw p x z) ≤ 2 := by
  let z (j : (Finset.univ.erase i : Finset (Fin n))) := y j
  let r := (p : ℝ)*((∑ j, (y j : ℝ))-1)
  have hr : 0 < r := by
    have hbig := aux_cycle_gap_rate_large hn p hp hY
    have hpos : 0 < Real.sqrt ((p : ℝ)*n)/24 := by
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    dsimp [r]
    linarith only [hpos, hbig]
  have hpos (j : (Finset.univ.erase i : Finset (Fin n))) :
      0 < 1-(p : ℝ)*(x : ℝ)*(z j : ℝ) := h j j.2
  have htail (v : ℝ) (hv : 0 ≤ v) :
     aux_cycleRowLaw p x z {row | v < aux_cycleMinGap x z row} ≤
       ENNReal.ofReal (Real.exp (-r*v)) :=
    aux_cycle_gap_tail p x z hpos (aux_cycle_rate_sum_ge p x y i h) hv
  have (j : (Finset.univ.erase i : Finset (Fin n))) :
      IsProbabilityMeasure (aux_cycleConditionalEdge p x (z j)) :=
    aux_cycle_conditional_edge_probability p x (z j) (hpos j)
  have : IsProbabilityMeasure (aux_cycleRowLaw p x z) := by unfold aux_cycleRowLaw; infer_instance
  exact ⟨htail, aux_exp_tail_mgf _ _ (aux_cycle_min_gap_measurable x z)
    (aux_cycle_min_gap_nonneg x z) r hr htail⟩

lemma aux_unitScore_cube_law (d : ℕ) :
    Measure.pi (fun _ : Fin d => aux_unitScore) =
      (volume : Measure (Fin d → ℝ)).restrict (aux_unitCube d) := by
  rw [aux_unitCube, volume_pi, Measure.restrict_pi_pi]
  rfl

lemma aux_simplex_slice_mass_measurable (d : ℕ) :
    Measurable (fun T => (volume : Measure (Fin d → ℝ)) (aux_simplexSlice d T)) := by
  let A : Set (ℝ × (Fin d → ℝ)) :=
    (Set.univ ×ˢ aux_unitCube d) ∩ {z | z.1 - ∑ i, z.2 i ∈ Set.Icc (0 : ℝ) 1}
  have hm : MeasurableSet A := by
    apply MeasurableSet.inter
    · exact MeasurableSet.univ.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    · exact measurableSet_Icc.preimage
        (show Measurable (fun z : ℝ × (Fin d → ℝ) => z.1 - ∑ i, z.2 i) by fun_prop)
  have he (T : ℝ) : Prod.mk T ⁻¹' A = aux_simplexSlice d T := by ext z; simp [A, aux_simplexSlice]
  simpa only [he] using (measurable_measure_prodMk_left (ν := (volume : Measure (Fin d → ℝ))) hm)

lemma aux_unitScore_sum_lintegral (d : ℕ) (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ x : Fin (d+1) → ℝ, f (∑ i, x i) ∂Measure.pi fun _ : Fin (d+1) => aux_unitScore) =
      ∫⁻ T in Set.Ioc 0 ((d : ℝ)+1),
        f T * (ENNReal.ofReal (T^d/d.factorial)*aux_simplexCap d T) := by
  let σ (x : Fin (d+1) → ℝ) := ∑ i, x i
  have hσ : Measurable σ := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  let A := Set.Ioc (0 : ℝ) ((d : ℝ)+1)
  let g (T : ℝ) := volume (aux_simplexSlice d T)
  have hg : Measurable g := aux_simplex_slice_mass_measurable d
  have hm : ((volume : Measure (Fin (d+1) → ℝ)).restrict (aux_unitCube (d+1))).map σ =
      ((volume : Measure ℝ).restrict A).withDensity g := by
    ext B hB
    rw [withDensity_apply g hB, Measure.restrict_restrict hB, Set.inter_comm]
    rw [aux_simplex_slice d B hB]
    change _ = ∫⁻ T in A ∩ B, g T
    rw [Set.inter_comm A B]
    apply setLIntegral_congr_fun (hB.inter measurableSet_Ioc)
    intro T hT
    exact (aux_simplex_slice_volume d hT.2.1).symm
  rw [aux_unitScore_cube_law, ← lintegral_map hf hσ, hm,
    lintegral_withDensity_eq_lintegral_mul _ hg hf]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro T hT
  change g T * f T = f T * (ENNReal.ofReal (T^d / d.factorial) * aux_simplexCap d T)
  rw [mul_comm, ← aux_simplex_slice_volume d hT.1]

lemma aux_unitScore_sum_lintegral₂ (d : ℕ) (f : ℝ × ℝ → ENNReal) (hf : Measurable f) :
    let μ := Measure.pi (fun _ : Fin (d+1) => aux_unitScore)
    let A := Set.Ioc 0 ((d : ℝ)+1)
    (∫⁻ x : (Fin (d+1) → ℝ) × (Fin (d+1) → ℝ), f (∑ i, x.1 i, ∑ i, x.2 i) ∂μ.prod μ) =
      ∫⁻ a in A, ∫⁻ b in A,
        f (a,b) * (ENNReal.ofReal (a^d/d.factorial)*aux_simplexCap d a) *
          (ENNReal.ofReal (b^d/d.factorial)*aux_simplexCap d b) := by
  have := aux_unitScore_probability
  let μ := Measure.pi (fun _ : Fin (d+1) => aux_unitScore)
  let s (x : Fin (d+1) → ℝ) := ∑ i, x i
  let σ := μ.map s
  let A := Set.Ioc 0 ((d : ℝ)+1)
  let g (T : ℝ) := volume (aux_simplexSlice d T)
  have hg : Measurable g := aux_simplex_slice_mass_measurable d
  have hσ : Measurable s := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hMeas (h : ℝ → ENNReal) (hh : Measurable h) :
      (∫⁻ T, h T ∂σ) = ∫⁻ T in A, h T*g T := by
    rw [lintegral_map hh hσ]
    refine (aux_unitScore_sum_lintegral d h hh).trans ?_
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro T hT
    change h T*(ENNReal.ofReal (T^d/d.factorial)*aux_simplexCap d T) = h T*g T
    rw [← aux_simplex_slice_volume d hT.1]
  dsimp only
  change (∫⁻ x, f (Prod.map s s x) ∂μ.prod μ) = _
  rw [← lintegral_map hf (hσ.prodMap hσ), ← Measure.map_prod_map _ _ hσ hσ,
    lintegral_prod _ hf.aemeasurable]
  have hf' (a : ℝ) : Measurable (fun b => f (a,b)) := hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ a, ∫⁻ b, f (a,b) ∂σ ∂σ) = _
  rw [hMeas _ (hf.lintegral_prod_right')]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro a ha
  calc
    (∫⁻ b, f (a,b) ∂σ)*g a =
        (∫⁻ b in A, f (a,b)*g b)*g a := by rw [hMeas _ (hf' a)]
    _ = _ := by
      have hh : Measurable (fun b => f (a,b)*g b) := (hf' a).mul hg
      rw [← lintegral_mul_const (g a) hh]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro b hb
      change f (a,b)*g b*g a = f (a,b) * (ENNReal.ofReal (a^d/d.factorial)*aux_simplexCap d a) *
        (ENNReal.ofReal (b^d/d.factorial)*aux_simplexCap d b)
      rw [← aux_simplex_slice_volume d ha.1, ← aux_simplex_slice_volume d hb.1]
      ac_rfl

noncomputable def aux_unshiftedWeight (m u : ℕ) (p : unitInterval) (a b : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(p : ℝ)*a*b + (Real.exp 1-1)*(p : ℝ)*a*b/m -
    (p : ℝ)*u*(a+b) - (p : ℝ)*(u : ℝ)^2))

lemma aux_unshiftedWeight_exponent (m u : ℕ) (p : unitInterval) (a b : ℝ) :
    aux_unshiftedWeight m u p a b =
      ENNReal.ofReal (Real.exp (-(p : ℝ)*(a+u)*(b+u))) *
        ENNReal.ofReal (Real.exp ((Real.exp 1-1)*(p : ℝ)*a*b/m)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  unfold aux_unshiftedWeight
  congr 2
  ring

lemma aux_stable_exponential_integral_unshifted {m : ℕ} (hm : 0 < m) (u : ℕ) (p : unitInterval)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) :
    let μ := Measure.pi (fun _ : Fin m => aux_unitScore)
    let s (z : Fin m → ℝ) := ∑ i, z i
    (∫⁻ xy, E.indicator (fun _ => (1 : ENNReal)) (s xy.1,s xy.2) *
      ENNReal.ofReal (Real.exp (-(p : ℝ)*(s xy.1+u)*(s xy.2+u) +
        (p : ℝ)*∑ i, xy.1 i*xy.2 i)) ∂μ.prod μ) ≤
      ∫⁻ xy, E.indicator (fun _ => (1 : ENNReal)) (s xy.1,s xy.2) *
        aux_unshiftedWeight m u p (s xy.1) (s xy.2) ∂μ.prod μ := by
  have := aux_unitScore_probability
  let μ := Measure.pi (fun _ : Fin m => aux_unitScore)
  let s (z : Fin m → ℝ) := ∑ i, z i
  let f (xy : (Fin m → ℝ) × (Fin m → ℝ)) :=
    E.indicator (fun _ => (1 : ENNReal)) (s xy.1,s xy.2) *
      ENNReal.ofReal (Real.exp (-(p : ℝ)*(s xy.1+u)*(s xy.2+u) +
        (p : ℝ)*∑ i, xy.1 i*xy.2 i))
  let g (xy : (Fin m → ℝ) × (Fin m → ℝ)) :=
    E.indicator (fun _ => (1 : ENNReal)) (s xy.1,s xy.2) * aux_unshiftedWeight m u p (s xy.1) (s xy.2)
  have hs : Measurable s := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hI : Measurable (E.indicator (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator hE
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g aux_unshiftedWeight; fun_prop
  change (∫⁻ xy, f xy ∂μ.prod μ) ≤ _
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hg.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [aux_unitScore_vector_mem m] with x hx
  let W (y : Fin m → ℝ) : ENNReal := E.indicator (fun _ => (1 : ENNReal)) (s x,s y) *
    ENNReal.ofReal (Real.exp (-(p : ℝ)*(s x+u)*(s y+u)))
  have hW : Measurable W := by unfold W; fun_prop
  have hp (τ : Equiv.Perm (Fin m)) (y : Fin m → ℝ) : W (y ∘ τ) = W y := by
    have he : s (y ∘ τ) = s y := Equiv.sum_comp τ y
    dsimp [W]
    rw [he]
  convert aux_diag_symm hm p x hx W hW hp using 1
  · congr 1 with y
    dsimp [W,f]
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  · congr 1 with y
    dsimp [g,W]
    rw [aux_unshiftedWeight_exponent]
    dsimp [s]
    ac_rfl

def aux_scoreClamp (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma aux_scoreClamp_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (aux_scoreClamp x : ℝ) = x := by
  simp [aux_scoreClamp, min_eq_right hx.2, max_eq_right hx.1]

noncomputable def aux_stableSliceMass {m u : ℕ} (p : unitInterval)
    (x y : Fin m → unitInterval) : ENNReal :=
  (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))) *
  (∏ i : Fin m, ENNReal.ofReal (1-(p : ℝ)*(x i : ℝ))^u) *
  (∏ j : Fin m, ENNReal.ofReal (1-(p : ℝ)*(y j : ℝ))^u) *
  ENNReal.ofReal (1-(p : ℝ))^(u*u)

lemma aux_stableSliceMass_le {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    let X := ∑ i, (x i : ℝ)
    let Y := ∑ i, (y i : ℝ)
    aux_stableSliceMass (u := u) p x y ≤ ENNReal.ofReal
      (Real.exp (-(p : ℝ)*(X+u)*(Y+u)+(p : ℝ)*∑ i, (x i : ℝ)*(y i : ℝ))) := by
  have h₁ (z : unitInterval) : 0 ≤ 1-(p : ℝ)*(z : ℝ) :=
    sub_nonneg.mpr ((mul_le_of_le_one_right p.2.1 z.2.2).trans p.2.2)
  have h₂ (z w : unitInterval) : 0 ≤ 1-(p : ℝ)*(z : ℝ)*(w : ℝ) :=
    sub_nonneg.mpr ((mul_le_of_le_one_right (mul_nonneg p.2.1 z.2.1) w.2.2).trans
      (sub_nonneg.mp (h₁ z)))
  dsimp only [aux_stableSliceMass]
  simp_rw [← ENNReal.ofReal_pow (h₁ _), ← ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg (h₁ _) _)]
  have hinner (i : Fin m) :
      (∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))) =
        ENNReal.ofReal (∏ j ∈ Finset.univ.erase i, (1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))) :=
    (ENNReal.ofReal_prod_of_nonneg fun j _ => h₂ (x i) (y j)).symm
  simp_rw [hinner]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => Finset.prod_nonneg fun j _ => h₂ (x i) (y j)),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => h₂ (x i) (y j)),
    ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => h₂ (x i) (y j))
      (Finset.prod_nonneg fun i _ => pow_nonneg (h₁ (x i)) _)),
    ← ENNReal.ofReal_mul (mul_nonneg
      (mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => h₂ (x i) (y j))
        (Finset.prod_nonneg fun i _ => pow_nonneg (h₁ (x i)) _))
      (Finset.prod_nonneg fun j _ => pow_nonneg (h₁ (y j)) _))]
  exact ENNReal.ofReal_le_ofReal (aux_stable_exponent (u := u) p x y)

abbrev aux_scoreEdgeIndex (m u : ℕ) := (Fin m ⊕ Fin u) × (Fin m ⊕ Fin u)

def aux_scoreDiagonal {m u : ℕ} (i : Fin m) : aux_scoreEdgeIndex m u := (.inl i, .inl i)

abbrev aux_scoreOffDiagonal (m u : ℕ) :=
  {e : aux_scoreEdgeIndex m u // ¬ ∃ i : Fin m, aux_scoreDiagonal i = e}

def aux_stableSliceSet {m u : ℕ} (x y : Fin m → unitInterval) :
    aux_scoreEdgeIndex m u → Set (Bool × ℝ × ℝ)
  | (.inl i, .inl j) => if i = j then Set.univ else aux_nonBlockingEdge (some (x i)) (some (y j))
  | (.inl i, .inr _) => aux_nonBlockingEdge (some (x i)) none
  | (.inr _, .inl j) => aux_nonBlockingEdge none (some (y j))
  | (.inr _, .inr _) => aux_nonBlockingEdge none none

lemma aux_stable_off_diagonal_mass {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    (Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
      (Set.univ.pi fun e => aux_stableSliceSet x y e.val) =
        aux_stableSliceMass (u := u) p x y := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  have hD (e : {e : aux_scoreEdgeIndex m u // e ∈ Set.range aux_scoreDiagonal}) :
      aux_stableSliceSet x y e.val = Set.univ := by
    obtain ⟨i,hi⟩ := e.2
    rw [← hi]
    simp [aux_stableSliceSet, aux_scoreDiagonal]
  have hs := aux_stable_factors (m := m) (u := u) p x y
  change (Measure.pi fun _ : aux_scoreEdgeIndex m u => aux_edgeLaw p)
    (Set.univ.pi (aux_stableSliceSet x y)) = aux_stableSliceMass p x y at hs
  rw [Measure.pi_pi, ← hs, Measure.pi_pi,
    ← Fintype.prod_subtype_mul_prod_subtype (fun e : aux_scoreEdgeIndex m u => ∃ i : Fin m, aux_scoreDiagonal i = e)]
  have hd : (∏ e : {e : aux_scoreEdgeIndex m u // ∃ i : Fin m, aux_scoreDiagonal i = e},
      aux_edgeLaw p (aux_stableSliceSet x y e.val)) = 1 := by
    apply Finset.prod_eq_one
    intro e _
    rw [hD e, measure_univ]
  rw [hd, one_mul]

lemma aux_scoreClamp_measurable : Measurable (fun x : ℝ => (aux_scoreClamp x : ℝ)) := by
  change Measurable (fun x : ℝ => max 0 (min 1 x))
  fun_prop

lemma aux_nonblock_moving_threshold_measurable {Ω : Type*} [MeasurableSpace Ω]
    (a b : Option (Ω → ℝ)) (ha : ∀ f ∈ a, Measurable f) (hb : ∀ f ∈ b, Measurable f)
    (v : Ω → Bool × ℝ × ℝ) (hv : Measurable v) :
    MeasurableSet {ω | v ω ∈
      aux_nonBlockingEdge (a.map fun f => aux_scoreClamp (f ω)) (b.map fun f => aux_scoreClamp (f ω))} := by
  have hA : MeasurableSet {ω | (v ω).2.1 ∈ aux_scoreAcceptable (a.map fun f => aux_scoreClamp (f ω))} := by
    cases a with
    | none => simp [aux_scoreAcceptable]
    | some f =>
      exact measurableSet_lt (measurable_fst.comp (measurable_snd.comp hv))
        (aux_scoreClamp_measurable.comp (ha f rfl))
  have hB : MeasurableSet {ω | (v ω).2.2 ∈ aux_scoreAcceptable (b.map fun f => aux_scoreClamp (f ω))} := by
    cases b with
    | none => simp [aux_scoreAcceptable]
    | some f =>
      exact measurableSet_lt (measurable_snd.comp (measurable_snd.comp hv))
        (aux_scoreClamp_measurable.comp (hb f rfl))
  exact ((measurable_fst.comp hv) (measurableSet_singleton true)).inter (hA.inter hB) |>.compl

abbrev aux_stableReferenceSample (m u : ℕ) :=
  ((Fin m → ℝ) × (Fin m → ℝ)) × ((Fin m → Bool) × (aux_scoreOffDiagonal m u → Bool × ℝ × ℝ))

noncomputable def aux_stableReferenceLaw (m u : ℕ) (p : unitInterval) :
    Measure (aux_stableReferenceSample m u) :=
  let μ := Measure.pi (fun _ : Fin m => aux_unitScore)
  (μ.prod μ).prod ((aux_bfsLaw p : Measure (Fin m → Bool)).prod
    (Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p))

def aux_stableReferenceEvent {m u : ℕ} (B : Set (ℝ × ℝ)) :
    Set (aux_stableReferenceSample m u) :=
  {z | (∑ i, z.1.1 i, ∑ i, z.1.2 i) ∈ B ∧ (∀ i, z.2.1 i = true) ∧
    ∀ e, z.2.2 e ∈ aux_stableSliceSet (aux_scoreClamp ∘ z.1.1) (aux_scoreClamp ∘ z.1.2) e.val}

lemma aux_stable_reference_event_measurable {m u : ℕ} {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (aux_stableReferenceEvent (m := m) (u := u) B) := by
  classical
  let Z := aux_stableReferenceSample m u
  have hxy : Measurable (fun z : Z => (∑ i, z.1.1 i, ∑ i, z.1.2 i)) := by fun_prop
  have hD : MeasurableSet {z : Z | ∀ i, z.2.1 i = true} := by
    rw [show {z : Z | ∀ i, z.2.1 i = true} =
      ⋂ i : Fin m, (fun z : Z => z.2.1 i) ⁻¹' {true} by ext z; simp]
    exact MeasurableSet.iInter fun i =>
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton true)
  have hE (e : aux_scoreOffDiagonal m u) : MeasurableSet {z : Z |
      z.2.2 e ∈ aux_stableSliceSet (aux_scoreClamp ∘ z.1.1) (aux_scoreClamp ∘ z.1.2) e.val} := by
    have hv : Measurable (fun z : Z => z.2.2 e) :=
      (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
    have hx (i : Fin m) : Measurable (fun z : Z => z.1.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have hy (j : Fin m) : Measurable (fun z : Z => z.1.2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    rcases e with ⟨⟨i,j⟩,he⟩
    rcases i with i|i <;> rcases j with j|j
    · by_cases h : i=j
      · subst j
        simp [aux_stableSliceSet]
      · simpa [aux_stableSliceSet, h, Function.comp_def] using
          aux_nonblock_moving_threshold_measurable (some _) (some _) (by simp [hx]) (by simp [hy]) _ hv
    · simpa [aux_stableSliceSet, Function.comp_def] using
        aux_nonblock_moving_threshold_measurable (some _) none (by simp [hx]) (by simp) _ hv
    · simpa [aux_stableSliceSet, Function.comp_def] using
        aux_nonblock_moving_threshold_measurable none (some _) (by simp) (by simp [hy]) _ hv
    · exact aux_nonblock_moving_threshold_measurable none none (by simp) (by simp) _ hv
  have hAll : MeasurableSet {z : Z | ∀ e, z.2.2 e ∈ aux_stableSliceSet
      (aux_scoreClamp ∘ z.1.1) (aux_scoreClamp ∘ z.1.2) e.val} := by
    rw [show {z : Z | ∀ e, z.2.2 e ∈ aux_stableSliceSet
      (aux_scoreClamp ∘ z.1.1) (aux_scoreClamp ∘ z.1.2) e.val} =
      ⋂ e, {z : Z | z.2.2 e ∈ aux_stableSliceSet (aux_scoreClamp ∘ z.1.1) (aux_scoreClamp ∘ z.1.2) e.val} by
        ext z; simp]
    exact MeasurableSet.iInter hE
  exact (hxy hB).inter (hD.inter hAll)

lemma aux_measurePreserving_piSplit {ι J A : Type*} [Fintype ι] [Fintype J]
    [MeasurableSpace A] [DecidableEq ι] (μ : Measure A) [IsProbabilityMeasure μ] (e : J ↪ ι) :
    MeasurePreserving (fun x : ι → A => (fun j => x (e j), fun i : {i // ¬ ∃ j, e j = i} => x i.val))
      (Measure.pi fun _ : ι => μ)
      ((Measure.pi fun _ : J => μ).prod (Measure.infinitePi fun _ : {i // ¬ ∃ j, e j = i} => μ)) := by
  rw [Measure.infinitePi_eq_pi]
  let R := {i : ι // ∃ j, e j = i}
  let e' : J ≃ R := Equiv.ofInjective e e.injective
  have hf := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) (fun i => ∃ j, e j = i)
  let g (x : R → A) : J → A := x ∘ e'
  have hg : MeasurePreserving g (Measure.pi fun _ : R => μ) (Measure.pi fun _ : J => μ) := by
    convert measurePreserving_piCongrLeft (α := fun _ : J => A) (fun _ => μ) e'.symm using 1
    funext x j
    simp [g, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  exact (hg.prod (MeasurePreserving.id _)).comp hf

def aux_stableReferenceFromEdges {m u : ℕ} (z : aux_scoreEdgeIndex m u → Bool × ℝ × ℝ) :
    aux_stableReferenceSample m u :=
  ((fun i => (z (aux_scoreDiagonal i)).2.1, fun i => (z (aux_scoreDiagonal i)).2.2),
    (fun i => (z (aux_scoreDiagonal i)).1, fun e => z e.val))

lemma aux_stableReference_from_edges_law (m u : ℕ) (p : unitInterval) :
    MeasurePreserving (@aux_stableReferenceFromEdges m u)
      (Measure.pi fun _ : aux_scoreEdgeIndex m u => aux_edgeLaw p) (aux_stableReferenceLaw m u p) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let e : Fin m ↪ aux_scoreEdgeIndex m u :=
    ⟨aux_scoreDiagonal, fun a b h => Sum.inl.inj (congrArg Prod.fst h)⟩
  have h₂ := measurePreserving_arrowProdEquivProdArrow Bool (ℝ × ℝ) (Fin m)
    (fun _ => ProbabilityTheory.bernoulliMeasure true false p) (fun _ => aux_unitScore.prod aux_unitScore)
  have h₃ := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m) (fun _ => aux_unitScore) (fun _ => aux_unitScore)
  let A := Measure.pi fun _ : Fin m => ProbabilityTheory.bernoulliMeasure true false p
  let B := (Measure.pi fun _ : Fin m => aux_unitScore).prod (Measure.pi fun _ : Fin m => aux_unitScore)
  let C := Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p
  have h₁ : MeasurePreserving
      (fun x : aux_scoreEdgeIndex m u → Bool × ℝ × ℝ =>
        (fun i : Fin m => x (aux_scoreDiagonal i), fun i : aux_scoreOffDiagonal m u => x i.val))
      (Measure.pi fun _ : aux_scoreEdgeIndex m u => aux_edgeLaw p)
      ((Measure.pi fun _ : Fin m => aux_edgeLaw p).prod C) := by
    have heC : C = Measure.infinitePi (fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p) :=
      (Measure.infinitePi_eq_pi _).symm
    rw [heC]
    exact aux_measurePreserving_piSplit (aux_edgeLaw p) e
  have hswap : MeasurePreserving (fun z : ((Fin m → Bool) × ((Fin m → ℝ) × (Fin m → ℝ))) ×
      (aux_scoreOffDiagonal m u → Bool × ℝ × ℝ) => (z.1.2, (z.1.1, z.2)))
      ((A.prod B).prod C) (B.prod (A.prod C)) := by
    have h := (measurePreserving_prodAssoc B A C).comp
      ((Measure.measurePreserving_swap (μ := A) (ν := B)).prod (MeasurePreserving.id C))
    exact h
  exact hswap.comp (((MeasurePreserving.id _).prod h₃).prod (MeasurePreserving.id C) |>.comp
    ((h₂.prod (MeasurePreserving.id C)).comp h₁))

lemma aux_stable_reference_event_mass {m u : ℕ} (p : unitInterval) (B : Set (ℝ × ℝ))
    (hB : MeasurableSet B) :
    let μ := Measure.pi (fun _ : Fin m => aux_unitScore)
    aux_stableReferenceLaw m u p (aux_stableReferenceEvent B) =
      ENNReal.ofReal (p : ℝ)^m *
        ∫⁻ xy, B.indicator (fun _ => (1 : ENNReal)) (∑ i, xy.1 i, ∑ i, xy.2 i) *
          aux_stableSliceMass (u := u) p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2)
          ∂μ.prod μ := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let P := ENNReal.ofReal (p : ℝ)^m
  let A := aux_bfsLaw p (ι := Fin m)
  let C := Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p
  let μ := Measure.pi (fun _ : Fin m => aux_unitScore)
  let S := aux_stableReferenceEvent (m := m) (u := u) B
  let W (xy : (Fin m → ℝ) × (Fin m → ℝ)) :=
    B.indicator (fun _ => (1 : ENNReal)) (∑ i, xy.1 i, ∑ i, xy.2 i) *
      aux_stableSliceMass (u := u) p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2)
  have hslice (xy : (Fin m → ℝ) × (Fin m → ℝ)) :
      (A.prod C) (Prod.mk xy ⁻¹' S) = P * W xy := by
    by_cases h : (∑ i, xy.1 i, ∑ i, xy.2 i) ∈ B
    · have he : Prod.mk xy ⁻¹' S =
          aux_bfsEdgesPresent Finset.univ ×ˢ
            Set.univ.pi (fun e => aux_stableSliceSet (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) e.val) := by
        ext z
        simp [S, aux_stableReferenceEvent, h, aux_bfsEdgesPresent]
      dsimp only [A,C]
      rw [he, Measure.prod_prod, aux_bfs_edges_present_mass, Finset.card_univ, Fintype.card_fin,
        aux_stable_off_diagonal_mass]
      simp [P, W, h]
    · have he : Prod.mk xy ⁻¹' S = ∅ := by ext z; simp [S, aux_stableReferenceEvent, h]
      simp [he, W, h]
  change (μ.prod μ).prod (A.prod C) S = P * ∫⁻ z, W z ∂μ.prod μ
  rw [Measure.prod_apply (aux_stable_reference_event_measurable hB)]
  change (∫⁻ xy, (A.prod C) (Prod.mk xy ⁻¹' S) ∂μ.prod μ) = _
  simp_rw [hslice]
  exact lintegral_const_mul' P W (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

lemma aux_stable_reference_exp_bound {m u : ℕ} (p : unitInterval) (B : Set (ℝ × ℝ))
    (hB : MeasurableSet B) :
    let μ := Measure.pi (fun _ : Fin m => aux_unitScore)
    aux_stableReferenceLaw m u p (aux_stableReferenceEvent B) ≤ ENNReal.ofReal (p : ℝ)^m *
      ∫⁻ xy, B.indicator (fun _ => (1 : ENNReal)) (∑ i, xy.1 i, ∑ i, xy.2 i) *
        ENNReal.ofReal (Real.exp (-(p : ℝ)*((∑ i, xy.1 i)+u)*((∑ i, xy.2 i)+u) +
          (p : ℝ)*∑ i, xy.1 i*xy.2 i)) ∂μ.prod μ := by
  have := aux_unitScore_probability
  rw [aux_stable_reference_event_mass p B hB]
  refine mul_le_mul' le_rfl ?_
  apply lintegral_mono_ae
  let μ := Measure.pi (fun _ : Fin m => aux_unitScore)
  filter_upwards [(measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (aux_unitScore_vector_mem m), (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (aux_unitScore_vector_mem m)] with xy h₁ h₂
  refine mul_le_mul' le_rfl ?_
  have h := aux_stableSliceMass_le (u := u) p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2)
  simpa only [Function.comp_apply, aux_scoreClamp_eq (h₁ _), aux_scoreClamp_eq (h₂ _)] using h

noncomputable def aux_marketFromEdgeScores {n : ℕ} (z : (Fin n × Fin n) → Bool × ℝ × ℝ) :
    Profile n × Admissibility n :=
  (aux_scoreProfile (fun i j => (z (i,j)).2.1, fun j i => (z (i,j)).2.2), fun e => (z e).1)

lemma aux_score_edge_curry_law (n : ℕ) :
    MeasurePreserving (fun x : Fin n × Fin n → ℝ => fun i j => x (i,j))
      (Measure.pi fun _ : Fin n × Fin n => aux_unitScore) (aux_scoreRows n) := by
  have := aux_unitScore_probability
  refine ⟨(MeasurableEquiv.curry (Fin n) (Fin n) ℝ).measurable, ?_⟩
  have h := Measure.infinitePi_map_curry (fun (_ _ : Fin n) => aux_unitScore)
  rw [Measure.infinitePi_eq_pi (ι := Fin n × Fin n)] at h
  simp_rw [Measure.infinitePi_eq_pi (ι := Fin n)] at h
  exact h

lemma aux_score_edge_swap_law (n : ℕ) :
    MeasurePreserving (fun x : Fin n × Fin n → ℝ => fun i => x i.swap)
      (Measure.pi fun _ : Fin n × Fin n => aux_unitScore)
      (Measure.pi fun _ : Fin n × Fin n => aux_unitScore) := by
  have := aux_unitScore_probability
  refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _, ?_⟩
  have h := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Fin n × Fin n => aux_unitScore) Prod.swap_injective
  simpa only [Measure.infinitePi_eq_pi] using h

lemma aux_edge_score_array_law (n : ℕ) (p : unitInterval) :
    MeasurePreserving
      (fun z : (Fin n × Fin n → Bool × ℝ × ℝ) =>
        ((fun i j => (z (i,j)).2.1, fun j i => (z (i,j)).2.2), fun e => (z e).1))
      (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p)
      (((aux_scoreRows n).prod (aux_scoreRows n)).prod (Admissibility.law n p)) := by
  have := aux_unitScore_probability
  let I := Fin n × Fin n
  let A := Admissibility.law n p
  let R := aux_scoreRows n
  have : IsProbabilityMeasure R := by unfold R aux_scoreRows; infer_instance
  have h₁ := measurePreserving_arrowProdEquivProdArrow Bool (ℝ × ℝ) I
    (fun _ => ProbabilityTheory.bernoulliMeasure true false p) (fun _ => aux_unitScore.prod aux_unitScore)
  have h₂ := measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => aux_unitScore) (fun _ => aux_unitScore)
  have h₃ := (aux_score_edge_curry_law n).prod ((aux_score_edge_curry_law n).comp (aux_score_edge_swap_law n))
  have h₄ := (Measure.measurePreserving_swap (μ := A) (ν := R.prod R))
  exact h₄.comp (((MeasurePreserving.id A).prod (h₃.comp h₂)).comp h₁)

set_option maxHeartbeats 800000 in
lemma aux_market_from_edge_scores_law (n : ℕ) (p : unitInterval) :
    MeasurePreserving (@aux_marketFromEdgeScores n)
      (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p) (marketLaw n p) := by
  let R := aux_scoreRows n
  let A := Admissibility.law n p
  have := aux_unitScore_probability
  have : IsProbabilityMeasure R := by unfold R aux_scoreRows; infer_instance
  have h : MeasurePreserving (fun z : ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) × Admissibility n =>
      (aux_scoreProfile z.1,z.2)) ((R.prod R).prod A) (marketLaw n p) :=
    ⟨((aux_score_profile_measurable n).comp measurable_fst).prodMk measurable_snd, aux_score_market n p⟩
  change MeasurePreserving
    ((fun z : ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) × Admissibility n =>
        (aux_scoreProfile z.1,z.2)) ∘
      (fun z : (Fin n × Fin n → Bool × ℝ × ℝ) =>
        ((fun i j => (z (i,j)).2.1, fun j i => (z (i,j)).2.2), fun e => (z e).1))) _ _
  exact h.comp (aux_edge_score_array_law n p)

lemma aux_matching_sum_labels {n : ℕ} (M : PartialMatching n) :
    let m := M.pairs.card
    let u := n-m
    ∃ f g : Fin n ≃ Fin m ⊕ Fin u, ∀ a b,
      (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i := by
  let m := M.pairs.card
  have hmn : m ≤ n := by
    simpa [m, Finset.card_image_of_injOn M.left_inj] using Finset.card_le_univ (M.pairs.image Prod.fst)
  let e : Fin m ⊕ Fin (n-m) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  obtain ⟨f,g,i,h⟩ := aux_matching_reindex M
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair i (fun j => e (.inl j))
    i.injective (e.injective.comp Sum.inl_injective)
  refine ⟨(f.trans τ).trans e.symm,(g.trans τ).trans e.symm,fun a b => ?_⟩
  rw [h]
  refine exists_congr fun j => ?_
  simp only [Equiv.trans_apply, Equiv.symm_apply_eq, ← hτ j, τ.apply_eq_iff_eq]

lemma aux_score_array_coords_ae (n : ℕ) :
    ∀ᵐ z ∂aux_scoreRows n, (∀ i, Function.Injective (z i)) ∧
      ∀ i j, z i j ∈ Set.Icc (0 : ℝ) 1 := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n => aux_unitScore) := inferInstance
  have h (i : Fin n) : ∀ᵐ z ∂aux_scoreRows n, ∀ j, z i j ∈ Set.Icc (0 : ℝ) 1 :=
    (measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : Fin n => aux_unitScore)
      i).quasiMeasurePreserving.ae (aux_unitScore_vector_mem n)
  filter_upwards [aux_bfs_score_rows_no_ties n, ae_all_iff.mpr h] with z ht hb
  exact ⟨ht,hb⟩

lemma aux_market_edge_scores_ae (n : ℕ) (p : unitInterval) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n × Fin n => aux_edgeLaw p),
      ((∀ i, Function.Injective fun j => (z (i,j)).2.1) ∧
        ∀ i j, (z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1) ∧
      ((∀ j, Function.Injective fun i => (z (i,j)).2.2) ∧
        ∀ j i, (z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1) := by
  have := aux_unitScore_probability
  let R := aux_scoreRows n
  let A := Admissibility.law n p
  have : IsProbabilityMeasure R := by unfold R aux_scoreRows; infer_instance
  have h₁ := (measurePreserving_fst (μ := R) (ν := R)).comp
    (measurePreserving_fst (μ := R.prod R) (ν := A))
  have h₂ := (measurePreserving_snd (μ := R) (ν := R)).comp
    (measurePreserving_fst (μ := R.prod R) (ν := A))
  let h := aux_edge_score_array_law n p
  exact Filter.Eventually.and ((h₁.comp h).quasiMeasurePreserving.ae (aux_score_array_coords_ae n))
    ((h₂.comp h).quasiMeasurePreserving.ae (aux_score_array_coords_ae n))

def aux_rawStableEvent {n : ℕ} (M : PartialMatching n) (B : Set (ℝ × ℝ)) :
    Set ((Fin n × Fin n) → Bool × ℝ × ℝ) :=
  {z | IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
    (∑ e ∈ M.pairs, (z e).2.1, ∑ e ∈ M.pairs, (z e).2.2) ∈ B}

lemma aux_raw_stable_event_measurable {n : ℕ} (p : unitInterval)
    (M : PartialMatching n) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (aux_rawStableEvent M B) := by
  have h := (aux_market_from_edge_scores_law n p).measurable
  have he : MeasurableSet {ω : Profile n × Admissibility n | IsPartialStable ω.1 ω.2 M} :=
    MeasurableSet.of_discrete
  have h₁ (e : Fin n × Fin n) : Measurable (fun z : (Fin n × Fin n → Bool × ℝ × ℝ) => (z e).2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply e))
  have h₂ (e : Fin n × Fin n) : Measurable (fun z : (Fin n × Fin n → Bool × ℝ × ℝ) => (z e).2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_pi_apply e))
  have hs := (Finset.measurable_sum M.pairs (fun e _ => h₁ e)).prodMk
    (Finset.measurable_sum M.pairs (fun e _ => h₂ e))
  exact (h he).inter (hs hB)

lemma aux_stable_reference_contains {n m u : ℕ} (M : PartialMatching n)
    (f g : Fin n ≃ Fin m ⊕ Fin u) (hlabel : ∀ a b,
      (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i)
    (B : Set (ℝ × ℝ)) (z : Fin n × Fin n → Bool × ℝ × ℝ)
    (hX : ∀ i, Function.Injective fun j => (z (i,j)).2.1)
    (hY : ∀ j, Function.Injective fun i => (z (i,j)).2.2)
    (hx : ∀ i j, (z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j i, (z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ aux_rawStableEvent M B) :
    aux_stableReferenceFromEdges (fun e => z (f.symm e.1, g.symm e.2)) ∈
      aux_stableReferenceEvent B := by
  classical
  let a (i : Fin m) := f.symm (.inl i)
  let b (i : Fin m) := g.symm (.inl i)
  let X (i : Fin m) := (z (a i,b i)).2.1
  let Y (i : Fin m) := (z (a i,b i)).2.2
  let P := (aux_marketFromEdgeScores z).1
  let A := (aux_marketFromEdgeScores z).2
  have hM : IsPartialStable P A M := hz.1
  have hm (i : Fin m) : (a i, b i) ∈ M.pairs :=
    (hlabel _ _).mpr ⟨i, f.apply_symm_apply _, g.apply_symm_apply _⟩
  let em : Fin m ↪ Fin n × Fin n :=
    ⟨fun i => (a i,b i), fun i j he => Sum.inl_injective (f.symm.injective (congrArg Prod.fst he))⟩
  have he : M.pairs = Finset.univ.map em := by
    ext ⟨a',b'⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨i,hf,hg⟩ := (hlabel a' b').mp h
      exact ⟨i, Prod.ext (f.symm_apply_eq.mpr hf.symm) (g.symm_apply_eq.mpr hg.symm)⟩
    · rintro ⟨i,hi⟩
      exact hi ▸ hm i
  have hXs : (∑ e ∈ M.pairs, (z e).2.1) = ∑ i, X i := by
    rw [he, Finset.sum_map]
    rfl
  have hYs : (∑ e ∈ M.pairs, (z e).2.2) = ∑ i, Y i := by
    rw [he, Finset.sum_map]
    rfl
  have htotal : (∑ i, X i, ∑ i, Y i) ∈ B := by
    rw [← hXs, ← hYs]
    exact hz.2
  have hxcmp (i : Fin n) (v w : Fin n) :
      P.manRank i v < P.manRank i w ↔ (z (i,v)).2.1 < (z (i,w)).2.1 :=
    aux_bfs_sort_rank_lt _ (hX i) v w
  have hycmp (j : Fin n) (v w : Fin n) :
      P.womanRank j v < P.womanRank j w ↔ (z (v,j)).2.2 < (z (w,j)).2.2 :=
    aux_bfs_sort_rank_lt _ (hY j) v w
  have hleft {c : Fin m ⊕ Fin u} {j : Fin n} :
      (z (f.symm c,j)).2.1 ∈ aux_scoreAcceptable (c.elim (fun i => some (aux_scoreClamp (X i))) (fun _ => none)) →
      ∀ v, (f.symm c,v) ∈ M.pairs → P.manRank (f.symm c) j < P.manRank (f.symm c) v := by
    intro hs v hv
    obtain ⟨i,hi,hv'⟩ := (hlabel _ _).mp hv
    rw [f.apply_symm_apply] at hi
    subst c
    change (z (a i,j)).2.1 < (aux_scoreClamp (X i) : ℝ) at hs
    rw [aux_scoreClamp_eq (hx (a i) (b i))] at hs
    have heq : v = b i := by symm; exact g.symm_apply_eq.mpr hv'.symm
    rw [heq]
    exact (hxcmp _ j _).mpr hs
  have hright {c : Fin m ⊕ Fin u} {i : Fin n} :
      (z (i,g.symm c)).2.2 ∈ aux_scoreAcceptable (c.elim (fun j => some (aux_scoreClamp (Y j))) (fun _ => none)) →
      ∀ v, (v,g.symm c) ∈ M.pairs → P.womanRank (g.symm c) i < P.womanRank (g.symm c) v := by
    intro hs v hv
    obtain ⟨j,hv',hj⟩ := (hlabel _ _).mp hv
    rw [g.apply_symm_apply] at hj
    subst c
    change (z (i,b j)).2.2 < (aux_scoreClamp (Y j) : ℝ) at hs
    rw [aux_scoreClamp_eq (hy (b j) (a j))] at hs
    have heq : v = a j := by symm; exact f.symm_apply_eq.mpr hv'.symm
    rw [heq]
    exact (hycmp _ i _).mpr hs
  refine ⟨htotal, fun i => hM.1 _ (hm i), ?_⟩
  rintro ⟨⟨c,d⟩,hnd⟩
  have hset : aux_stableSliceSet (aux_scoreClamp ∘ X) (aux_scoreClamp ∘ Y) (c,d) =
      aux_nonBlockingEdge (c.elim (fun i => some (aux_scoreClamp (X i))) (fun _ => none))
        (d.elim (fun j => some (aux_scoreClamp (Y j))) (fun _ => none)) := by
    rcases c with i|i <;> rcases d with j|j <;> simp [aux_stableSliceSet, Function.comp_def]
    intro h
    subst j
    exact (hnd ⟨i,rfl⟩).elim
  change z (f.symm c,g.symm d) ∈ aux_stableSliceSet (aux_scoreClamp ∘ X) (aux_scoreClamp ∘ Y) (c,d)
  rw [hset]
  rintro ⟨ha,hx',hy'⟩
  exact hM.2 _ _ ⟨ha, hleft hx', hright hy'⟩

lemma aux_raw_stable_event_le_reference {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p) (aux_rawStableEvent M B) ≤
      aux_stableReferenceLaw M.pairs.card (n-M.pairs.card) p (aux_stableReferenceEvent B) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let m := M.pairs.card
  let u := n-m
  obtain ⟨f,g,hlabels⟩ := aux_matching_sum_labels M
  let e : (Fin n × Fin n) ≃ aux_scoreEdgeIndex m u := f.prodCongr g
  let G (z : (Fin n × Fin n) → Bool × ℝ × ℝ) (i : aux_scoreEdgeIndex m u) :=
    z (f.symm i.1, g.symm i.2)
  have hG : MeasurePreserving G
      (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p)
      (Measure.pi fun _ : aux_scoreEdgeIndex m u => aux_edgeLaw p) := by
    convert measurePreserving_piCongrLeft (α := fun _ : aux_scoreEdgeIndex m u => Bool × ℝ × ℝ)
      (fun _ => aux_edgeLaw p) e using 1
    funext z i
    have hh := (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ => Bool × ℝ × ℝ) e z (e.symm i)).symm
    rw [e.apply_symm_apply] at hh
    rcases i with ⟨i,j⟩
    simpa [G, e] using hh
  let F := @aux_stableReferenceFromEdges m u ∘ G
  have hF := (aux_stableReference_from_edges_law m u p).comp hG
  have h := aux_stable_reference_event_measurable (m := m) (u := u) hB
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [aux_market_edge_scores_ae n p] with z hZ hz
  exact aux_stable_reference_contains M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz

noncomputable def aux_unshiftedIntegral (d u : ℕ) (p : unitInterval) (B : Set (ℝ × ℝ)) : ENNReal :=
  ∫⁻ a in Set.Ioc 0 ((d : ℝ)+1), ∫⁻ b in Set.Ioc 0 ((d : ℝ)+1),
    B.indicator (fun _ => (1 : ENNReal)) (a,b) * aux_unshiftedWeight (d+1) u p a b *
      (ENNReal.ofReal (a^d/(d.factorial : ℝ))*aux_simplexCap d a) *
      (ENNReal.ofReal (b^d/(d.factorial : ℝ))*aux_simplexCap d b)

lemma aux_stable_reference_integral_bound (p : unitInterval) (d u : ℕ)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    aux_stableReferenceLaw (d+1) u p (aux_stableReferenceEvent B) ≤
      ENNReal.ofReal (p : ℝ)^(d+1) * aux_unshiftedIntegral d u p B := by
  refine (aux_stable_reference_exp_bound p B hB).trans ?_
  refine (mul_le_mul' le_rfl (aux_stable_exponential_integral_unshifted (by omega) u p B hB)).trans_eq ?_
  congr 1
  let f (z : ℝ × ℝ) := B.indicator (fun _ => (1 : ENNReal)) z * aux_unshiftedWeight (d+1) u p z.1 z.2
  have hf : Measurable f := by
    refine (measurable_const.indicator hB).mul ?_
    unfold aux_unshiftedWeight
    fun_prop
  exact aux_unitScore_sum_lintegral₂ d f hf

lemma aux_integral_unshifted (p : unitInterval) (n d : ℕ) (hn : d+1 ≤ n)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p) (aux_rawStableEvent M B)) ≤
      ((n.choose (n-(d+1)) : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal (p : ℝ)^(d+1) * aux_unshiftedIntegral d (n-(d+1)) p B) := by
  classical
  let C := ENNReal.ofReal (p : ℝ)^(d+1) * aux_unshiftedIntegral d (n-(d+1)) p B
  calc
    _ ≤ ∑ _M : {M : PartialMatching n // M.pairs.card = d+1}, C := by
      apply Finset.sum_le_sum
      intro M _
      have h := aux_raw_stable_event_le_reference p M.val B hB
      rw [M.2] at h
      exact h.trans (aux_stable_reference_integral_bound p d (n-(d+1)) B hB)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, aux_matching_count,
        Nat.choose_symm hn, pow_two, Nat.cast_mul, Nat.cast_mul]

lemma aux_simplex_cap_le_one (d : ℕ) (T : ℝ) : aux_simplexCap d T ≤ 1 := by
  by_cases hT : T = 0
  · simp [aux_simplexCap, hT]
  · rw [aux_simplexCap, if_neg hT]
    exact (ENNReal.div_le_div_right (measure_mono (aux_simplex_slice_subset d T)) _).trans ENNReal.div_self_le_one

lemma aux_shift_power {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (d : ℕ) :
    x^d ≤ (x+u)^d * Real.exp (-(d : ℝ)*u/(x+u)) := by
  let A := x+u
  have hA : 0 < A := add_pos_of_pos_of_nonneg hx hu
  have he : x = A*(1-u/A) := by dsimp [A] at *; field_simp; ring
  have hsub : 0 ≤ 1-u/A := sub_nonneg.mpr ((div_le_one hA).mpr (by dsimp [A]; linarith))
  have hexp : 1-u/A ≤ Real.exp (-(u/A)) := by linarith [Real.add_one_le_exp (-(u/A))]
  calc
    _ = A^d * (1-u/A)^d := by rw [← mul_pow, ← he]
    _ ≤ A^d * (Real.exp (-(u/A)))^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsub hexp _) (pow_nonneg hA.le _)
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 2
      ring

lemma aux_reciprocal_sqrt_amgm {A B p : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) :
    2*Real.sqrt (p/(p*A*B)) ≤ (1/A)+(1/B) := by
  have hAB : 0 < A*B := mul_pos hA hB
  have he : p/(p*A*B) = (A*B)⁻¹ := by field_simp
  have hs : 0 < Real.sqrt (A*B) := Real.sqrt_pos.mpr hAB
  have hA' := Real.sq_sqrt hA.le
  have hB' := Real.sq_sqrt hB.le
  have hamb : 2*Real.sqrt (A*B) ≤ A+B := by
    rw [Real.sqrt_mul hA.le B]
    nlinarith only [sq_nonneg (Real.sqrt A - Real.sqrt B), hA', hB']
  rw [he, Real.sqrt_inv]
  have he₂ : (1/A)+(1/B) = (A+B)/(A*B) := by field_simp; ring
  rw [he₂]
  apply (le_div_iff₀ hAB).2
  rw [show 2*(Real.sqrt (A*B))⁻¹*(A*B) = 2*Real.sqrt (A*B) by
    have h := Real.sq_sqrt hAB.le
    field_simp
    nlinarith only [h]]
  exact hamb

lemma aux_shift_product_power {x y u p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hp : 0 < p) (d : ℕ) :
    x^d*y^d ≤ ((x+u)*(y+u))^d *
      Real.exp (-2*(d : ℝ)*u*Real.sqrt (p/(p*(x+u)*(y+u)))) := by
  let A := x+u
  let B := y+u
  have hA : 0 < A := add_pos_of_pos_of_nonneg hx hu
  have hB : 0 < B := add_pos_of_pos_of_nonneg hy hu
  have he := aux_reciprocal_sqrt_amgm hA hB hp
  calc
    _ ≤ (A^d * Real.exp (-(d : ℝ)*u/A)) * (B^d * Real.exp (-(d : ℝ)*u/B)) :=
      mul_le_mul (aux_shift_power hx hu d) (aux_shift_power hy hu d) (pow_nonneg hy.le _)
        (mul_nonneg (pow_nonneg hA.le _) (Real.exp_nonneg _))
    _ = (A*B)^d * Real.exp (-(d : ℝ)*u/A + -(d : ℝ)*u/B) := by
      rw [mul_pow, Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h := mul_le_mul_of_nonpos_left he (show -(d : ℝ)*u ≤ 0 by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hu)
      change -(d : ℝ)*u/A+ -(d : ℝ)*u/B ≤ -2*(d : ℝ)*u*Real.sqrt (p/(p*A*B))
      exact (show _ ≤ _ from (by simpa only [mul_add, mul_one_div] using h)).trans_eq (by ring)

lemma aux_shift_exp_weight {x y u p : ℝ} {m : ℕ} (hm : 0 < m) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hp : 0 ≤ p) :
    -(p*x*y)+(Real.exp 1-1)*p*x*y/m-p*u*(x+y)-p*u^2 ≤
      -(p*(x+u)*(y+u)) + (Real.exp 1-1)*(p*(x+u)*(y+u))/m := by
  have hxy := mul_le_mul (show x ≤ x+u by linarith) (show y ≤ y+u by linarith)
    hy.le (by positivity : 0 ≤ x+u)
  have he : 0 ≤ (Real.exp 1-1) := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hxy (mul_nonneg he hp)) (by positivity : (0 : ℝ) ≤ m)
  calc
    _ = -(p*(x+u)*(y+u)) + (Real.exp 1-1)*p*(x*y)/m := by ring
    _ ≤ -(p*(x+u)*(y+u)) + (Real.exp 1-1)*p*((x+u)*(y+u))/m := add_le_add_right h _
    _ = _ := by ring

lemma aux_translate_Ioc_lintegral (t u : ℝ) (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ x in Set.Ioc 0 t, f (x+u)) = ∫⁻ x in Set.Ioc u (t+u), f x := by
  have he : (fun x : ℝ => x+u) ⁻¹' Set.Ioc u (t+u) = Set.Ioc 0 t := by
    ext x
    simp
  rw [← he]
  exact (measurePreserving_add_right (volume : Measure ℝ) u).setLIntegral_comp_preimage measurableSet_Ioc hf

lemma aux_translate_Ioc_lintegral₂ (t u : ℝ) (f : ℝ × ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ a in Set.Ioc 0 t, ∫⁻ b in Set.Ioc 0 t, f (a+u,b+u)) =
      ∫⁻ a in Set.Ioc u (t+u), ∫⁻ b in Set.Ioc u (t+u), f (a,b) := by
  have hh (a : ℝ) : Measurable (fun b => f (a,b)) := hf.comp (measurable_const.prodMk measurable_id)
  simp_rw [aux_translate_Ioc_lintegral t u _ (hh _)]
  exact aux_translate_Ioc_lintegral t u _ hf.lintegral_prod_right'

noncomputable def aux_shiftKernel (d u : ℕ) (p : unitInterval) (E : Set ℝ) (z : ℝ) : ENNReal :=
  E.indicator (fun _ => (1 : ENNReal)) z *
    ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
    ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z)))

lemma aux_shiftKernel_measurable (d u : ℕ) (p : unitInterval) (E : Set ℝ) (hE : MeasurableSet E) :
    Measurable (aux_shiftKernel d u p E) := by
  unfold aux_shiftKernel
  exact ((measurable_const.indicator hE).mul (by fun_prop)).mul (by fun_prop)

lemma aux_shift_integrand_bound (d u : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ))
    (E : Set ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    {z : ℝ × ℝ | (p : ℝ)*(z.1+u)*(z.2+u) ∈ E}.indicator (fun _ => (1 : ENNReal)) (x,y) *
      aux_unshiftedWeight (d+1) u p x y *
        (ENNReal.ofReal (x^d/(d.factorial : ℝ))*aux_simplexCap d x) *
        (ENNReal.ofReal (y^d/(d.factorial : ℝ))*aux_simplexCap d y) ≤
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (ENNReal.ofReal (((x+u)*(y+u))^d) * aux_shiftKernel d u p E ((p : ℝ)*(x+u)*(y+u))) := by
  let A := x+(u : ℝ)
  let B := y+(u : ℝ)
  let z := (p : ℝ)*A*B
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < B := by dsimp [B]; positivity
  by_cases hE : z ∈ E
  · have he : (x,y) ∈ {z : ℝ × ℝ | (p : ℝ)*(z.1+u)*(z.2+u) ∈ E} := hE
    rw [Set.indicator_of_mem he, one_mul]
    unfold aux_shiftKernel
    rw [Set.indicator_of_mem hE, one_mul]
    have hxcap := mul_le_of_le_one_right' (aux_simplex_cap_le_one d x)
      (a := ENNReal.ofReal (x^d/(d.factorial : ℝ)))
    have hycap := mul_le_of_le_one_right' (aux_simplex_cap_le_one d y)
      (a := ENNReal.ofReal (y^d/(d.factorial : ℝ)))
    have hW : aux_unshiftedWeight (d+1) u p x y ≤
        ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) := by
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      simpa only [Nat.cast_add, Nat.cast_one, z, A, B, neg_mul] using
        (aux_shift_exp_weight (m := d+1) (u := (u : ℝ)) (p := (p : ℝ)) (by omega) hx hy (by positivity) hp.le)
    refine (mul_le_mul' (mul_le_mul' hW hxcap) hycap).trans ?_
    have hpow : x^d/(d.factorial : ℝ) * (y^d/(d.factorial : ℝ)) ≤
        (d.factorial : ℝ)⁻¹^2 * ((A*B)^d * Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))) := by
      calc
        _ = (d.factorial : ℝ)⁻¹^2 * (x^d*y^d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (aux_shift_product_power hx hy (by positivity) hp d) (by positivity)
    have h := ENNReal.ofReal_le_ofReal hpow
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ x^d/(d.factorial : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (d.factorial : ℝ)⁻¹^2),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (A*B)^d)] at h
    calc
      _ = ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          (ENNReal.ofReal (x^d/(d.factorial : ℝ))*ENNReal.ofReal (y^d/(d.factorial : ℝ))) := by
        ac_rfl
      _ ≤ ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
            (ENNReal.ofReal ((A*B)^d) * ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))))) :=
        mul_le_mul' le_rfl h
      _ = _ := by dsimp only [A, B, z]; ac_rfl
  · have he : (x,y) ∉ {z : ℝ × ℝ | (p : ℝ)*(z.1+u)*(z.2+u) ∈ E} := hE
    rw [Set.indicator_of_notMem he, zero_mul, zero_mul, zero_mul]
    exact bot_le

lemma aux_shift_integral_expand (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (hn : d+1+u = n) (E : Set ℝ) (hE : MeasurableSet E) :
    aux_unshiftedIntegral d u p {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E} ≤
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * aux_shiftKernel d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z))) := by
  let t := (d : ℝ)+1
  let C := ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
  let F (a b : ℝ) := ENNReal.ofReal ((a*b)^d) * aux_shiftKernel d u p E ((p : ℝ)*a*b)
  have hF : Measurable (Function.uncurry F) := by
    apply Measurable.mul
    · exact ((measurable_fst.mul measurable_snd).pow_const _).ennreal_ofReal
    · exact (aux_shiftKernel_measurable d u p E hE).comp ((measurable_fst.const_mul _).mul measurable_snd)
  have ht : t+(u : ℝ) = n := by
    dsimp [t]
    exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsub : Set.Ioc (u : ℝ) (t+u) ⊆ Set.Ioc (0 : ℝ) n := by
    rw [ht]
    exact Set.Ioc_subset_Ioc_left (by positivity)
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ a in Set.Ioc 0 t, ∫⁻ b in Set.Ioc 0 t, C * F (a+u) (b+u) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
      exact aux_shift_integrand_bound d u p hp E ha.1 hb.1
    _ = C * (∫⁻ a in Set.Ioc 0 t, ∫⁻ b in Set.Ioc 0 t, F (a+u) (b+u)) := by
      simp_rw [lintegral_const_mul' C _ hCt]
    _ = C * (∫⁻ a in Set.Ioc (u : ℝ) (t+u), ∫⁻ b in Set.Ioc (u : ℝ) (t+u), F a b) := by
      exact congrArg (C * ·) (aux_translate_Ioc_lintegral₂ t u (Function.uncurry F) hF)
    _ ≤ C * (∫⁻ a in Set.Ioc 0 (n : ℝ), ∫⁻ b in Set.Ioc 0 (n : ℝ), F a b) :=
      mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans (lintegral_mono fun _ => lintegral_mono_set hsub))
    _ = _ := by exact congrArg (C * ·) (aux_product_jacobian d hp hn' _
      (aux_shiftKernel_measurable d u p E hE))

noncomputable def aux_shiftedIntegral (d u n : ℕ) (p : unitInterval) (E : Set ℝ) : ENNReal :=
  ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
    aux_logGammaWeight (p := (p : ℝ)) (d+1) n z *
      ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z)))

lemma aux_shifted_weight_identity (p : unitInterval) (hp : 0 < (p : ℝ)) (d u n : ℕ)
    (E : Set ℝ) {z : ℝ} (hz : z ∈ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2)) :
    (ENNReal.ofReal (p : ℝ)^(d+1) * ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)) *
      (ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * aux_shiftKernel d u p E z *
        ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z))) =
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
        E.indicator (fun t => aux_logGammaWeight (p := (p : ℝ)) (d+1) n t *
          ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/t)))) z := by
  let s : ℝ := d.factorial
  let R := (p : ℝ)*(n : ℝ)^2/z
  have hR : 0 ≤ Real.log R := Real.log_nonneg ((le_div_iff₀ hz.1).mpr
    (by simpa using hz.2))
  have h₁ : ENNReal.ofReal (p : ℝ)^(d+1) * ENNReal.ofReal (s⁻¹^2) *
      ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) =
      ENNReal.ofReal s⁻¹ * ENNReal.ofReal (z^d/s) := by
    rw [← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (pow_nonneg hp.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hp.le _) (sq_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ s⁻¹)]
    congr 1
    have h : (p : ℝ)^(d+1)*(p : ℝ)⁻¹^(d+1)=1 := by rw [← mul_pow, mul_inv_cancel₀ hp.ne', one_pow]
    calc
      _ = ((p : ℝ)^(d+1)*(p : ℝ)⁻¹^(d+1))*(s⁻¹^2*z^d) := by ring
      _ = _ := by rw [h]; ring
  have h₂ : ENNReal.ofReal (z^d/s) * ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
      ENNReal.ofReal (Real.log R) = aux_logGammaWeight (p := (p : ℝ)) (d+1) n z := by
    have hz₀ : 0 ≤ z^d/s := div_nonneg (pow_nonneg hz.1.le _) (by positivity)
    rw [← ENNReal.ofReal_mul hz₀, ← ENNReal.ofReal_mul (mul_nonneg hz₀ (Real.exp_nonneg _))]
    unfold aux_logGammaWeight aux_gamma_density
    rw [Nat.add_sub_cancel, Real.exp_add]
    congr 1
    dsimp [R,s]
    push_cast
    ring
  by_cases hE : z ∈ E
  · unfold aux_shiftKernel
    rw [Set.indicator_of_mem hE, Set.indicator_of_mem hE, one_mul]
    calc
      _ = (ENNReal.ofReal (p : ℝ)^(d+1) * ENNReal.ofReal (s⁻¹^2) *
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d)) *
        (ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          ENNReal.ofReal (Real.log R)) *
        ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))) := by dsimp [s,R]; ac_rfl
      _ = _ := by rw [h₁]; rw [← h₂]; dsimp [s]; ac_rfl
  · simp [aux_shiftKernel, Set.indicator_of_notMem hE]

lemma aux_integral_shifted_per_matching (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (hn : d+1+u = n) (E : Set ℝ) (hE : MeasurableSet E) :
    ENNReal.ofReal (p : ℝ)^(d+1) *
      aux_unshiftedIntegral d u p {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E} ≤
        ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * aux_shiftedIntegral d u n p E := by
  refine (mul_le_mul' le_rfl (aux_shift_integral_expand p hp d u n hn E hE)).trans_eq ?_
  let C := ENNReal.ofReal (p : ℝ)^(d+1) * ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [← mul_assoc, ← lintegral_const_mul' C _ hC]
  unfold aux_shiftedIntegral
  rw [← Measure.restrict_restrict hE, ← lintegral_indicator hE,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioc fun z hz =>
    aux_shifted_weight_identity p hp d u n E hz

lemma aux_integral_shifted (p : unitInterval) (hp : 0 < (p : ℝ)) (n d : ℕ) (hn : d+1 ≤ n)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    (E : Set ℝ) (hE : MeasurableSet E) :
    let u := n-(d+1)
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p)
        (aux_rawStableEvent M {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E})) ≤
      ((n.choose u : ENNReal)^2 * ((d+1 : ℕ) : ENNReal)) * aux_shiftedIntegral d u n p E := by
  let u := n-(d+1)
  let B : Set (ℝ × ℝ) := {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E}
  have hB : MeasurableSet B :=
    (show Measurable (fun xy : ℝ × ℝ => (p : ℝ)*(xy.1+u)*(xy.2+u)) by fun_prop) hE
  have hu : d+1+u = n := Nat.add_sub_of_le hn
  refine (aux_integral_unshifted p n d hn B hB).trans ?_
  refine (mul_le_mul' le_rfl (aux_integral_shifted_per_matching p hp d u n hu E hE)).trans_eq ?_
  have h : ((d+1).factorial : ENNReal)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹) =
      ((d+1 : ℕ) : ENNReal) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  change ((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
      (ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * aux_shiftedIntegral d u n p E) = _
  rw [mul_assoc, ← mul_assoc (((d+1).factorial : ENNReal)), h, ← mul_assoc]

lemma aux_shiftedIntegral_le_logGamma (d u n : ℕ) (p : unitInterval) (E : Set ℝ) :
    aux_shiftedIntegral d u n p E ≤
      ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        aux_logGammaWeight (p := (p : ℝ)) (d+1) n z := by
  apply lintegral_mono
  intro z
  apply mul_le_of_le_one_right'
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ (2 : ℝ) * d * u * Real.sqrt ((p : ℝ)/z) := by positivity
  linarith

lemma aux_matching_size_le {n : ℕ} (M : PartialMatching n) : M.pairs.card ≤ n := by
  simpa [Finset.card_image_of_injOn M.left_inj] using Finset.card_le_univ (M.pairs.image Prod.fst)

lemma aux_choose_square_small_ratio (a : ℝ) (ha : 0 < a) :
    ∃ ρ > 0, ∀ (n u : ℕ), 0 < n → u ≤ n → (u : ℝ)/n ≤ ρ →
      (n.choose u : ℝ)^2 ≤ Real.exp (a*n) := by
  let g := fun v : ℝ => 2 * (v - v * Real.log v)
  have hg : Continuous g :=
    continuous_const.mul (continuous_id.sub Real.continuous_mul_log)
  have hg0 : g 0 = 0 := by simp [g]
  obtain ⟨ε, hε, hεg⟩ := Metric.continuousAt_iff.mp hg.continuousAt a ha
  refine ⟨ε/2, by positivity, ?_⟩
  intro n u hn hu hsmall
  by_cases h0 : u = 0
  · subst u
    simp [Real.one_le_exp (show 0 ≤ a*(n : ℝ) by positivity)]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu' : 0 < (u : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
  let v := (u : ℝ) / n
  have hv : 0 < v := div_pos hu' hn'
  have hvsmall : dist v 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hv]
    exact hsmall.trans_lt (by linarith)
  have hgsmall := hεg hvsmall
  rw [Real.dist_eq, hg0, sub_zero] at hgsmall
  have hglt := (abs_lt.mp hgsmall).2
  have hlog : Real.log (Real.exp 1 * (n : ℝ) / u) = 1 - Real.log v := by
    rw [show Real.exp 1 * (n : ℝ) / u = Real.exp 1 / v by dsimp [v]; field_simp,
      Real.log_div (Real.exp_ne_zero _) hv.ne', Real.log_exp]
  have hb' : 0 < Real.exp 1 * (n : ℝ) / u := by positivity
  calc
    (n.choose u : ℝ)^2 ≤ ((Real.exp 1 * (n : ℝ) / u)^u)^2 :=
      pow_le_pow_left₀ (by positivity) (aux_choose_small_bound n u (Nat.pos_of_ne_zero h0) hu) _
    _ = Real.exp (g v * n) := by
      rw [← Real.exp_log hb', ← Real.exp_nat_mul, ← Real.exp_nat_mul, hlog]
      congr 1
      dsimp [g, v]
      field_simp
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hglt.le hn'.le)

noncomputable def aux_stable_size_mass (p : unitInterval) (n m : ℕ) (E : Set ℝ) : ENNReal := by
  classical
  have : Finite (PartialMatching n) := (aux_model_finite n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  exact ∑ M : {M : PartialMatching n // M.pairs.card = m},
    (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p)
      (aux_rawStableEvent M {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ E})

lemma aux_stable_size_mass_bound (p : unitInterval) (hp : 0 < (p : ℝ)) {n m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (E : Set ℝ) (hE : MeasurableSet E) :
    aux_stable_size_mass p n m E ≤ ((n.choose (n-m) : ENNReal)^2 * (m : ENNReal)) *
      (∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        aux_logGammaWeight (p := (p : ℝ)) m n z) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  classical
  have : Finite (PartialMatching n) := (aux_model_finite n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  exact (aux_integral_shifted p hp n d hmn E hE).trans
    (mul_le_mul' le_rfl (aux_shiftedIntegral_le_logGamma d (n-(d+1)) n p E))

lemma aux_stable_size_tail_bound (θ κ : ℝ) (p : unitInterval) (hp : 0 < (p : ℝ)) {n m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n)
    (h : (∫⁻ z in {z : ℝ | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)} ∩
        Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2), aux_logGammaWeight (p := (p : ℝ)) m n z) ≤
      ENNReal.ofReal (Real.exp (-κ*(n : ℝ)))) :
    aux_stable_size_mass p n m {z | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)} ≤
      ((n.choose (n-m) : ENNReal)^2 * (m : ENNReal)) * ENNReal.ofReal (Real.exp (-κ*(n : ℝ))) :=
  (aux_stable_size_mass_bound p hp hm hmn _ ((measurableSet_lt measurable_const measurable_id).union
    (measurableSet_lt measurable_id measurable_const))).trans (mul_le_mul' le_rfl h)

lemma aux_nat_pow_mul_exp_neg_tendsto (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k*Real.exp (-a*(n : ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => a*(n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul ((a⁻¹)^k)
  simp only [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, mul_pow, ← neg_mul]
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]

abbrev aux_rawMarketSample (n : ℕ) := (Fin n × Fin n) → Bool × ℝ × ℝ

noncomputable def aux_rawMarketLaw (n : ℕ) (p : unitInterval) : Measure (aux_rawMarketSample n) :=
  Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p

noncomputable def aux_largeRawUnmatched (n : ℕ) (p : unitInterval) : Set (aux_rawMarketSample n) :=
  aux_marketFromEdgeScores ⁻¹' aux_largeUnmatched
    ((n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)))

lemma aux_raw_unmatched_limit {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop) :
    Tendsto (fun i => aux_rawMarketLaw (ns i) (p i) (aux_largeRawUnmatched (ns i) (p i))) atTop (𝓝 0) := by
  refine (aux_unmatched_bound hns p hc).congr fun i => ?_
  symm
  exact (aux_market_from_edge_scores_law (ns i) (p i)).measure_preimage
    MeasurableSet.of_discrete.nullMeasurableSet

noncomputable def aux_deficitWindow (n : ℕ) (p : unitInterval) : Finset ℕ :=
  (Finset.range (n+1)).filter fun m => 0 < m ∧ n ≤ 2*m ∧
    ((n-m : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ))

def aux_shiftedScoreTail (m : ℕ) (θ : ℝ) : Set ℝ :=
  {z | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)}

def aux_stableScoreTailEvent (n : ℕ) (p : unitInterval) (θ : ℝ) : Set (aux_rawMarketSample n) :=
  ⋃ m : ℕ, ⋃ M : {M : PartialMatching n // M.pairs.card = m},
    aux_rawStableEvent M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ aux_shiftedScoreTail m θ}

lemma aux_stable_size_union (n m : ℕ) (p : unitInterval) (E : Set ℝ) :
    aux_rawMarketLaw n p (⋃ M : {M : PartialMatching n // M.pairs.card = m},
      aux_rawStableEvent M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ E}) ≤
      aux_stable_size_mass p n m E := by
  classical
  have : Finite (PartialMatching n) := (aux_model_finite n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  exact measure_iUnion_fintype_le _ _

lemma aux_stable_score_tail_subset {n : ℕ} (hn : 0 < n) (p : unitInterval) (θ : ℝ)
    (hh : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) →
        n ≤ 2*M.pairs.card) :
    aux_stableScoreTailEvent n p θ ⊆
      aux_largeRawUnmatched n p ∪ ⋃ m ∈ aux_deficitWindow n p,
        ⋃ M : {M : PartialMatching n // M.pairs.card = m},
          aux_rawStableEvent M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ aux_shiftedScoreTail m θ} := by
  intro z hz
  obtain ⟨m, hz'⟩ := Set.mem_iUnion.mp hz
  obtain ⟨M,hM⟩ := Set.mem_iUnion.mp hz'
  by_cases h : z ∈ aux_largeRawUnmatched n p
  · exact Or.inl h
  · have hu : ((n-M.val.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) := by
      by_contra! ha
      exact h ⟨M.val,hM.1,ha⟩
    have hm := hh M.val hu
    have hm_le := aux_matching_size_le M.val
    rw [M.2] at hu hm hm_le
    have hwin : m ∈ aux_deficitWindow n p := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, hm, hu⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr
      ⟨hwin, Set.mem_iUnion.mpr ⟨M,hM⟩⟩⟩)

lemma aux_stable_score_tail_bound {n : ℕ} (hn : 0 < n) (p : unitInterval) (θ : ℝ)
    (hh : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) →
        n ≤ 2*M.pairs.card) :
    aux_rawMarketLaw n p (aux_stableScoreTailEvent n p θ) ≤
      aux_rawMarketLaw n p (aux_largeRawUnmatched n p) +
        ∑ m ∈ aux_deficitWindow n p, aux_stable_size_mass p n m (aux_shiftedScoreTail m θ) := by
  let V (m : ℕ) := ⋃ M : {M : PartialMatching n // M.pairs.card = m},
    aux_rawStableEvent M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ aux_shiftedScoreTail m θ}
  let μ := aux_rawMarketLaw n p
  calc
    _ ≤ μ (aux_largeRawUnmatched n p ∪ ⋃ m ∈ aux_deficitWindow n p, V m) :=
      measure_mono (aux_stable_score_tail_subset hn p θ hh)
    _ ≤ μ (aux_largeRawUnmatched n p) + μ (⋃ m ∈ aux_deficitWindow n p, V m) := measure_union_le _ _
    _ ≤ _ := add_le_add_right
      ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m _ => aux_stable_size_union n m p _)) _

lemma aux_deficitWindow_envelope {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (a b : ℝ) (hb : 0 ≤ b) (E : ℕ → Set ℝ)
    (hE : ∀ m, MeasurableSet (E m))
    (hchoose : ∀ m ∈ aux_deficitWindow n p, (n.choose (n-m) : ℝ)^2 ≤ Real.exp (a*n))
    (hweight : ∀ m ∈ aux_deficitWindow n p,
      (∫⁻ z in E m ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        aux_logGammaWeight (p := (p : ℝ)) m n z) ≤ ENNReal.ofReal b) :
    (∑ m ∈ aux_deficitWindow n p, aux_stable_size_mass p n m (E m)) ≤
      ENNReal.ofReal (((n : ℝ)+1)*((n : ℝ)*Real.exp (a*n)*b)) := by
  let F := ENNReal.ofReal ((n : ℝ)*Real.exp (a*n)*b)
  have hF (m : ℕ) (hm : m ∈ aux_deficitWindow n p) :
      aux_stable_size_mass p n m (E m) ≤ F := by
    obtain ⟨hmem, hm₀, _, _⟩ := Finset.mem_filter.mp hm
    have hmn : m ≤ n := by have hi := Finset.mem_range.mp hmem; omega
    refine (aux_stable_size_mass_bound p hp hm₀ hmn (E m) (hE m)).trans ?_
    have hm' : (m : ENNReal) ≤ n := by exact_mod_cast hmn
    have hc : (n.choose (n-m) : ENNReal)^2 ≤ ENNReal.ofReal (Real.exp (a*n)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hchoose m hm)
    refine (mul_le_mul' (mul_le_mul' hc hm') (hweight m hm)).trans_eq ?_
    rw [show ENNReal.ofReal (Real.exp (a*n))*(n : ENNReal) =
      ENNReal.ofReal ((n : ℝ)*Real.exp (a*n)) by
        rw [mul_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]]
    exact (ENNReal.ofReal_mul (by positivity)).symm
  calc
    _ ≤ ∑ _m ∈ aux_deficitWindow n p, F := Finset.sum_le_sum hF
    _ = ((aux_deficitWindow n p).card : ENNReal)*F := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n+1 : ℕ) : ENNReal)*F := by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast (show (aux_deficitWindow n p).card ≤ n+1 by
        unfold aux_deficitWindow
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one]

lemma aux_deficitWindow_choose_eventually {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i, unitInterval) (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop)
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ i in atTop, ∀ m ∈ aux_deficitWindow (ns i) (p i),
      ((ns i).choose (ns i-m) : ℝ)^2 ≤ Real.exp (a*(ns i : ℝ)) := by
  obtain ⟨ρ,hρ,hρ₁⟩ := aux_choose_square_small_ratio a ha
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hc
  filter_upwards [hns.eventually_ge_atTop 1, (tendsto_order.mp ht).2 ρ hρ] with i hni hi m hm
  obtain ⟨_, _, _, hU⟩ := Finset.mem_filter.mp hm
  have hns' : (0 : ℝ) < ns i := by exact_mod_cast (show 0 < ns i by omega)
  have hU' : (((ns i-m : ℕ) : ℝ)/(ns i : ℝ)) ≤ ((p i : ℝ)*(ns i : ℝ)) ^ (-(1/4 : ℝ)) :=
    (div_le_iff₀ hns').mpr (by simpa only [mul_comm] using hU)
  exact hρ₁ _ _ (by omega) (Nat.sub_le _ _) (hU'.trans hi.le)

lemma aux_shifted_concentration {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i, unitInterval) (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    Tendsto (fun i => aux_rawMarketLaw (ns i) (p i) (aux_stableScoreTailEvent (ns i) (p i) θ))
      atTop (𝓝 0) := by
  obtain ⟨κ,hκ,hγ⟩ := aux_log_gamma_weight θ hθ hθ'
  have h₀ := aux_raw_unmatched_limit hns p hc
  have hPoly := ((aux_nat_pow_mul_exp_neg_tendsto (κ/2) (half_pos hκ) 2).comp hns).const_mul (2 : ℝ)
  have hPoly' : Tendsto (fun i => ENNReal.ofReal (2*(ns i : ℝ)^2*Real.exp (-(κ/2)*(ns i : ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, mul_assoc, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hPoly
  have hsum := h₀.add hPoly'
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (.of_forall fun _ => bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 1, hc.eventually_ge_atTop (1 : ℝ),
    aux_unmatched_half_eventually p hc, hns.eventually hγ,
    aux_deficitWindow_choose_eventually hns p hc (κ/2) (half_pos hκ)] with i hni hi hhalf hγi hCi
  let n := ns i
  have hn : 0 < n := by omega
  have hcpos : 0 < (p i : ℝ)*(ns i : ℝ) := zero_lt_one.trans_le hi
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left hcpos (Nat.cast_nonneg _)
  let E (m : ℕ) := aux_shiftedScoreTail m θ
  have hE (m : ℕ) : MeasurableSet (E m) :=
    (measurableSet_lt measurable_const measurable_id).union (measurableSet_lt measurable_id measurable_const)
  have hw (m : ℕ) (hm : m ∈ aux_deficitWindow n (p i)) :
      (∫⁻ z in E m ∩ Set.Ioc 0 ((p i : ℝ)*(n : ℝ)^2),
        aux_logGammaWeight (p := (p i : ℝ)) m n z) ≤ ENNReal.ofReal (Real.exp (-κ*(n : ℝ))) :=
    (hγi m (p i : ℝ) (Finset.mem_filter.mp hm).2.2.1 ⟨hp,(p i).2.2⟩).2
  have h := aux_deficitWindow_envelope hn (p i) hp (κ/2) (Real.exp (-κ*(n : ℝ)))
    (Real.exp_nonneg _) E hE hCi hw
  refine (aux_stable_score_tail_bound hn (p i) θ hhalf).trans (add_le_add_right (h.trans ?_) _)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (n : ℝ), ← Real.exp_add,
    show κ/2*(n : ℝ) + -κ*(n : ℝ) = -(κ/2)*(n : ℝ) by ring]
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpref : ((n : ℝ)+1)*(n : ℝ) ≤ 2*(n : ℝ)^2 := by nlinarith only [hnn, mul_nonneg (sub_nonneg.mpr hnn) (show (0 : ℝ) ≤ n by positivity)]
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right hpref (Real.exp_nonneg (-(κ/2)*(n : ℝ))))

noncomputable def aux_logGammaMassConstant : ℝ :=
  2*Real.exp (2*(Real.exp 1-1)) + (Real.log 2)⁻¹

lemma aux_stable_perfect_mean {n : ℕ} (hn : 4 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ)) :
    aux_stable_size_mass p n n Set.univ ≤ ENNReal.ofReal ((n : ℝ)*aux_logGammaMassConstant*Real.log n) := by
  refine (aux_stable_size_mass_bound p hp (by omega) le_rfl Set.univ MeasurableSet.univ).trans ?_
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul, Set.univ_inter]
  refine (mul_le_mul' le_rfl (aux_log_gamma_mass_bound hn (by omega) ⟨hp,p.2.2⟩)).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold aux_logGammaMassConstant
  ring

lemma aux_stable_deficit_mean {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i, unitInterval) (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop)
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ i in atTop,
      (∑ m ∈ aux_deficitWindow (ns i) (p i), aux_stable_size_mass (p i) (ns i) m Set.univ) ≤
        ENNReal.ofReal (Real.exp (a*(ns i : ℝ))) := by
  let A := aux_logGammaMassConstant
  have hA : 0 ≤ A := by unfold A aux_logGammaMassConstant; positivity
  have hPoly := ((aux_nat_pow_mul_exp_neg_tendsto (a/2) (half_pos ha) 3).comp hns).const_mul (2*A)
  have hPoly' : Tendsto (fun i => 2*A*(ns i : ℝ)^3*Real.exp (-(a/2)*(ns i : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, mul_assoc] using hPoly
  filter_upwards [hns.eventually_ge_atTop 8, hc.eventually_ge_atTop (1 : ℝ),
    aux_deficitWindow_choose_eventually hns p hc (a/2) (half_pos ha),
    hPoly'.eventually_lt_const (show (0 : ℝ) < 1 from zero_lt_one)] with i hni hi hCi hpoly
  let n := ns i
  have hn : 0 < n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcpos : 0 < (p i : ℝ)*(ns i : ℝ) := zero_lt_one.trans_le hi
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left hcpos (Nat.cast_nonneg _)
  have hw (m : ℕ) (hm : m ∈ aux_deficitWindow n (p i)) :
      (∫⁻ z in Set.univ ∩ Set.Ioc 0 ((p i : ℝ)*(n : ℝ)^2),
        aux_logGammaWeight (p := (p i : ℝ)) m n z) ≤ ENNReal.ofReal (A*Real.log n) := by
    rw [Set.univ_inter]
    have hm' := (Finset.mem_filter.mp hm).2.2.1
    exact aux_log_gamma_mass_bound (by omega) (by omega) ⟨hp,(p i).2.2⟩
  refine (aux_deficitWindow_envelope hn (p i) hp (a/2) (A*Real.log n)
    (mul_nonneg hA (Real.log_nonneg hn')) (fun _ => Set.univ) (fun _ => MeasurableSet.univ) hCi hw).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hlog : Real.log n ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hP : (((n : ℝ)+1)*(n : ℝ))*(A*Real.log n) ≤ 2*A*(n : ℝ)^3 := by
    have h₁ : (n : ℝ)+1 ≤ 2*(n : ℝ) := by linarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ n by positivity)
    have h₃ := mul_le_mul h₂ (mul_le_mul_of_nonneg_left hlog hA) (by positivity : 0 ≤ A*Real.log n)
      (show 0 ≤ 2*(n : ℝ)*(n : ℝ) by positivity)
    exact h₃.trans_eq (by ring)
  calc
    _ = ((((n : ℝ)+1)*(n : ℝ))*(A*Real.log n))*Real.exp (a/2*(n : ℝ)) := by ring
    _ ≤ (2*A*(n : ℝ)^3) * Real.exp (a/2*(n : ℝ)) :=
      mul_le_mul_of_nonneg_right hP (Real.exp_nonneg _)
    _ ≤ _ := by
      change 2*A*(n : ℝ)^3*Real.exp (-(a/2)*(n : ℝ)) < 1 at hpoly
      have h := mul_le_mul_of_nonneg_right hpoly.le (Real.exp_nonneg (a*(n : ℝ)))
      rw [one_mul, mul_assoc (2*A*(n : ℝ)^3), ← Real.exp_add] at h
      rwa [show -(a/2)*(n : ℝ)+a*(n : ℝ) = a/2*(n : ℝ) by ring] at h

lemma aux_above_rate_constants {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ η > 0, ∃ e ∈ Set.Ioo (0 : ℝ) 1,
      3*(1-e)^2*Real.sqrt ((1+ξ)/(1+θ)) ≥ 3+η := by
  let θ := min (ξ/2) (1/2)
  have hθ : 0 < θ := lt_min (half_pos hξ) (by norm_num)
  have hθ' : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hθξ : θ < ξ := (min_le_left _ _).trans_lt (by linarith)
  let r := Real.sqrt ((1+ξ)/(1+θ))
  have hr : 1 < r := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) ((lt_div_iff₀ (by positivity : 0 < 1+θ)).mpr (by linarith))
  let e := min (1/2) ((r-1)/(8*r))
  have he : 0 < e := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have he' : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨θ,⟨hθ,hθ'⟩, r-1, sub_pos.mpr hr,e,⟨he,he'⟩,?_⟩
  change 3*(1-e)^2*r ≥ _
  have h := (le_div_iff₀ (show 0 < 8*r by positivity)).mp (min_le_right (1/2 : ℝ) ((r-1)/(8*r)))
  nlinarith only [h, hr, mul_nonneg (sq_nonneg e) (show 0 ≤ r by linarith)]

lemma aux_above_rate_scale {p n m z ξ θ : ℝ} (hp : 0 < p) (hn : 0 < n) (hm : 0 < m)
    (hz : 0 < z) (hξ : 0 < ξ) (hθ : 0 < θ) (hLog : 0 ≤ Real.log n)
    (hz' : z ≤ (1+θ)*m) (hc : (9/4)*(1+ξ)*(Real.log n)^2 ≤ p*n) :
    (3/2)*Real.log n*Real.sqrt ((1+ξ)/(1+θ))*Real.sqrt (m/n) ≤ m*Real.sqrt (p/z) := by
  have hθ₀ : 0 < 1+θ := by linarith
  have hh₁ : 0 ≤ (1+ξ)/(1+θ) := by positivity
  have hh₂ : 0 ≤ m/n := by positivity
  have hh₃ : 0 ≤ p/z := by positivity
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hh₁, Real.sq_sqrt hh₂, mul_pow, Real.sq_sqrt hh₃]
  calc
    _ = ((9/4)*(1+ξ)*(Real.log n)^2)/n*(m/(1+θ)) := by ring
    _ ≤ (p*n)/n*(m/(1+θ)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hn.le) (by positivity)
    _ = m^2 * (p/((1+θ)*m)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp.le hz hz') (sq_nonneg _)

lemma aux_above_rate_lower {p n m z ξ θ η e : ℝ} (hp : 0 < p) (hn : 0 < n) (hm : 0 < m)
    (hz : 0 < z) (hξ : 0 < ξ) (hθ : 0 < θ) (he : e < 1) (hLog : 0 ≤ Real.log n)
    (hz' : z ≤ (1+θ)*m) (hc : (9/4)*(1+ξ)*(Real.log n)^2 ≤ p*n)
    (hfrac : 1-e ≤ m/n) (hr : 1-e ≤ 1-1/m)
    (hmn : m ≤ n) (hconst : 3+η ≤ 3*(1-e)^2*Real.sqrt ((1+ξ)/(1+θ))) :
    (3+η)*Real.log n ≤ 2*(m-1)*Real.sqrt (p/z) := by
  let r := Real.sqrt ((1+ξ)/(1+θ))
  have he' : 0 ≤ 1-e := sub_nonneg.mpr he.le
  have hms : 1-e ≤ Real.sqrt (m/n) := hfrac.trans
    (Real.le_sqrt (by positivity) (div_nonneg hm.le hn.le) |>.mpr
      (by have h := (div_le_one hn).mpr hmn; nlinarith [mul_nonneg (div_nonneg hm.le hn.le) (sub_nonneg.mpr h)]))
  calc
    _ ≤ (3*(1-e)^2*r)*Real.log n := mul_le_mul_of_nonneg_right hconst hLog
    _ = 2*(1-e)*((3/2)*Real.log n*r*(1-e)) := by ring
    _ ≤ 2*(1-1/m)*((3/2)*Real.log n*r*Real.sqrt (m/n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
        (mul_le_mul_of_nonneg_left hms (by positivity)) (by positivity) (mul_nonneg (by norm_num) (he'.trans hr))
    _ ≤ 2*(1-1/m)*(m*Real.sqrt (p/z)) :=
      mul_le_mul_of_nonneg_left (aux_above_rate_scale hp hn hm hz hξ hθ hLog hz' hc)
        (mul_nonneg (by norm_num) (he'.trans hr))
    _ = _ := by field_simp

lemma aux_shiftedIntegral_factor (d u n : ℕ) (p : unitInterval) (E : Set ℝ) (hE : MeasurableSet E)
    (φ : ℝ)
    (hφ : ∀ z ∈ E, 0 < z → Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z)) ≤ φ) :
    aux_shiftedIntegral d u n p E ≤ ENNReal.ofReal φ *
      ∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2), aux_logGammaWeight (p := (p : ℝ)) (d+1) n z := by
  unfold aux_shiftedIntegral
  calc
    _ ≤ ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        aux_logGammaWeight (p := (p : ℝ)) (d+1) n z * ENNReal.ofReal φ :=
      setLIntegral_mono' (hE.inter measurableSet_Ioc) fun z hz =>
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hφ z hz.1 hz.2.1))
    _ = (∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        aux_logGammaWeight (p := (p : ℝ)) (d+1) n z) * ENNReal.ofReal φ :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        aux_logGammaWeight (p := (p : ℝ)) (d+1) n z) * ENNReal.ofReal φ :=
      mul_le_mul' (lintegral_mono_set Set.inter_subset_right) le_rfl
    _ = _ := mul_comm _ _

lemma aux_stable_size_mass_factor (p : unitInterval) (hp : 0 < (p : ℝ)) {n m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (E : Set ℝ) (hE : MeasurableSet E) (φ : ℝ)
    (hφ : ∀ z ∈ E, 0 < z →
      Real.exp (-2*((m : ℝ)-1)*((n-m : ℕ) : ℝ)*Real.sqrt ((p : ℝ)/z)) ≤ φ) :
    aux_stable_size_mass p n m E ≤ ((n.choose (n-m) : ENNReal)^2 * (m : ENNReal)) *
      (ENNReal.ofReal φ *
        ∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2), aux_logGammaWeight (p := (p : ℝ)) m n z) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  classical
  have : Finite (PartialMatching n) := (aux_model_finite n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  refine (aux_integral_shifted p hp n d hmn E hE).trans (mul_le_mul' le_rfl
    (aux_shiftedIntegral_factor d (n-(d+1)) n p E hE φ fun z hz hz0 => ?_))
  have := hφ z hz hz0
  simpa [Nat.succ_eq_add_one] using this

lemma aux_incomplete_subset {n : ℕ} (hn : 0 < n) (p : unitInterval) (θ : ℝ)
    (hh : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) →
        n ≤ 2*M.pairs.card) :
    {z : aux_rawMarketSample n | ∃ M : PartialMatching n,
        IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
          M.pairs.card ≠ n} ⊆
      (aux_largeRawUnmatched n p ∪ aux_stableScoreTailEvent n p θ) ∪
        ⋃ m ∈ (aux_deficitWindow n p).filter (· < n),
          ⋃ M : {M : PartialMatching n // M.pairs.card = m},
            aux_rawStableEvent M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈
              Set.Iic ((1+θ)*(m : ℝ))} := by
  intro z ⟨M, hM, hne⟩
  by_cases h : z ∈ aux_largeRawUnmatched n p
  · exact Or.inl (Or.inl h)
  have hu : ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) := by
    by_contra! ha
    exact h ⟨M, hM, ha⟩
  have hm := hh M hu
  have hm_le := aux_matching_size_le M
  have hmlt : M.pairs.card < n := lt_of_le_of_ne hm_le hne
  have hwin : M.pairs.card ∈ aux_deficitWindow n p := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, hm, hu⟩
  by_cases hz : (p : ℝ)*(∑ e ∈ M.pairs, (z e).2.1+(n-M.pairs.card : ℕ))*
      (∑ e ∈ M.pairs, (z e).2.2+(n-M.pairs.card : ℕ)) ≤ (1+θ)*(M.pairs.card : ℝ)
  · refine Or.inr (Set.mem_iUnion.mpr ⟨M.pairs.card, Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨hwin, hmlt⟩, Set.mem_iUnion.mpr ⟨⟨M, rfl⟩, ?_⟩⟩⟩)
    exact ⟨hM, hz⟩
  · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨M.pairs.card, Set.mem_iUnion.mpr ⟨⟨M, rfl⟩, ?_⟩⟩))
    exact ⟨hM, Or.inl (not_le.mp hz)⟩

end Arxiv.«2406.10319»
