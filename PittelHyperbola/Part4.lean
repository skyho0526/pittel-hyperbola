module

public import PittelHyperbola.Part3

@[expose] public section

open Filter MeasureTheory StableMarriage

open scoped Topology

namespace Arxiv.«2406.10319»

noncomputable def aux_cycleReferenceIndices (n : ℕ) :
    (Σ i : Fin n, {j : Fin n // j ≠ i}) ≃ aux_scoreOffDiagonal n 0 :=
  Equiv.ofBijective (fun e => aux_mmEdge e.1 e.2 e.2.2.symm) (by
    constructor
    · rintro ⟨i,j,hj⟩ ⟨u,v,hv⟩ he
      have hr := congrArg Subtype.val he
      simp only [aux_mmEdge, Prod.mk.injEq, Sum.inl.injEq] at hr
      obtain ⟨rfl,rfl⟩ := hr
      rfl
    · rintro ⟨⟨i | i,j | j⟩,he⟩
      · have hn : j ≠ i := by
          rintro rfl
          exact he ⟨_,rfl⟩
        exact ⟨⟨i,j,hn⟩,rfl⟩
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0)

noncomputable def aux_cycleReferenceRows {n : ℕ} (off : aux_scoreOffDiagonal n 0 → Bool × ℝ × ℝ)
    (i : Fin n) (j : {j : Fin n // j ≠ i}) : Bool × ℝ × ℝ :=
  off (aux_cycleReferenceIndices n ⟨i,j⟩)

lemma aux_cycle_reference_row_law {n : ℕ} (p : unitInterval) (x y : Fin n → unitInterval)
    (hpos : ∀ (i : Fin n) (j : {j : Fin n // j ≠ i}), 0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) :
    MeasurePreserving (@aux_cycleReferenceRows n)
      (ProbabilityTheory.cond (Measure.pi fun _ : aux_scoreOffDiagonal n 0 => aux_edgeLaw p)
        (Set.univ.pi fun e => aux_stableSliceSet x y e.val))
      (aux_cycleOffdiagJointLaw p x y) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  rw [aux_restrict_product (fun _ : aux_scoreOffDiagonal n 0 => aux_edgeLaw p)
    (fun e => aux_stableSliceSet x y e.val) (fun e => aux_stableSliceSet_measurable x y e.val)]
  let P (i : Fin n) (j : {j : Fin n // j ≠ i}) := aux_cycleConditionalEdge p (x i) (y j)
  have hP (i : Fin n) (j : {j : Fin n // j ≠ i}) : IsProbabilityMeasure (P i j) :=
    aux_cycle_conditional_edge_probability p (x i) (y j) (hpos i j)
  let e := aux_cycleReferenceIndices n
  have h₁ := measurePreserving_piCongrLeft (α := fun _ : (Σ i : Fin n, {j : Fin n // j ≠ i}) =>
    Bool × ℝ × ℝ) (fun q => P q.1 q.2) e.symm
  have h₂ : MeasurePreserving (MeasurableEquiv.piCurry
      (fun (i : Fin n) (_ : {j : Fin n // j ≠ i}) => Bool × ℝ × ℝ))
      (Measure.pi fun q : Σ i : Fin n, {j : Fin n // j ≠ i} => P q.1 q.2)
      (aux_cycleOffdiagJointLaw p x y) := by
    refine ⟨(MeasurableEquiv.piCurry _).measurable,?_⟩
    change _ = Measure.pi (fun i : Fin n => Measure.pi (fun j : {j : Fin n // j ≠ i} => P i j))
    simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_piCurry P
  have hEq (q : Σ i : Fin n, {j : Fin n // j ≠ i}) :
      ProbabilityTheory.cond (aux_edgeLaw p) (aux_stableSliceSet x y (e q).val) = P q.1 q.2 := by
    rcases q with ⟨i,j,hj⟩
    simp [e, aux_cycleReferenceIndices, Equiv.ofBijective, aux_mmEdge, aux_stableSliceSet,
      hj.symm, P, aux_cycleConditionalEdge]
  convert h₂.comp h₁ using 1
  · funext z i j
    change z (e ⟨i,j⟩) = _
    have h := (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool × ℝ × ℝ)
      e.symm z (e ⟨i,j⟩)).symm
    change z (e ⟨i,j⟩) = (MeasurableEquiv.piCongrLeft
      (fun _ => Bool × ℝ × ℝ) e.symm) z ⟨i,j⟩
    simpa using h
  · congr 1
    funext q
    simpa using hEq (e.symm q)

lemma aux_rotation_score_row_event_measurable {n : ℕ} (x y : Fin n → unitInterval) (t : ℝ) :
    MeasurableSet (aux_rotationScoreRowEvent x y t) := by
  let : MeasurableSpace (Option (Fin n)) := ⊤
  let K (i : Fin n) := {j : Fin n // j ≠ i}
  let E (σ : Equiv.Perm (Fin n)) :=
    {z : (i : Fin n) → K i → Bool × ℝ × ℝ |
      ∀ i ∈ σ.support, aux_cycleOffdiagDestination i (x i) y (z i) = some (σ i)}
  let G (σ : Equiv.Perm (Fin n)) :=
    {z : (i : Fin n) → K i → Bool × ℝ × ℝ |
      t ≤ ∑ i ∈ σ.support, aux_cycleMinGap (x i) (fun j : K i => y j) (z i)}
  have hE (σ : Equiv.Perm (Fin n)) : MeasurableSet (E σ) := by
    rw [show E σ = ⋂ i : Fin n, ⋂ (_ : i ∈ σ.support),
        {z | aux_cycleOffdiagDestination i (x i) y (z i) = some (σ i)} by ext z; simp [E]]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      ((aux_cycle_offdiag_dest_measurable i (x i) y).comp (measurable_pi_apply i))
        (measurableSet_singleton _)
  have hG (σ : Equiv.Perm (Fin n)) : MeasurableSet (G σ) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ =>
      (aux_cycle_min_gap_measurable (x i) (fun j : K i => y j)).comp (measurable_pi_apply i)))
  rw [show aux_rotationScoreRowEvent x y t =
      ⋃ σ : {σ : Equiv.Perm (Fin n) // σ.IsCycle}, E σ ∩ G σ by
    ext z
    simp only [aux_rotationScoreRowEvent, E, G, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Subtype.exists]
    exact ⟨fun ⟨σ,hσ,hE,hG⟩ => ⟨σ,hσ,hE,hG⟩, fun ⟨σ,hσ,hE,hG⟩ => ⟨σ,hσ,hE,hG⟩⟩]
  exact MeasurableSet.iUnion fun σ => (hE σ).inter (hG σ)

lemma aux_rotation_reference_slice_tail {n : ℕ} (p : unitInterval) (x y : Fin n → unitInterval)
    (hpos : ∀ (i : Fin n) (j : {j : Fin n // j ≠ i}), 0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))
    (t : ℝ) (δ : ENNReal)
    (hδ : aux_cycleOffdiagJointLaw p x y (aux_rotationScoreRowEvent x y t) ≤ δ) :
    let μ := Measure.pi fun _ : aux_scoreOffDiagonal n 0 => aux_edgeLaw p
    let E := Set.univ.pi fun e => aux_stableSliceSet x y e.val
    μ (E ∩ aux_cycleReferenceRows ⁻¹' aux_rotationScoreRowEvent x y t) ≤ δ * μ E := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let μ := Measure.pi fun _ : aux_scoreOffDiagonal n 0 => aux_edgeLaw p
  let E := Set.univ.pi fun e : aux_scoreOffDiagonal n 0 => aux_stableSliceSet x y e.val
  have hE : MeasurableSet E := .univ_pi fun e => aux_stableSliceSet_measurable x y e.val
  change μ (E ∩ aux_cycleReferenceRows ⁻¹' aux_rotationScoreRowEvent x y t) ≤ δ * μ E
  rw [← ProbabilityTheory.cond_mul_eq_inter hE _ μ,
    (aux_cycle_reference_row_law p x y hpos).measure_preimage
      (aux_rotation_score_row_event_measurable x y t).nullMeasurableSet]
  exact mul_le_mul' hδ le_rfl

lemma aux_rotation_exponential_moment_n {n : ℕ} (hn : 4 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (F : {M : PartialMatching n // M.pairs.card = n} → Set (aux_rawMarketSample n))
    (δ : ENNReal)
    (hF : ∀ M, aux_rawMarketLaw n p (F M) ≤
      δ * aux_stableReferenceLaw n 0 p (aux_stableReferenceEvent B)) :
    aux_rawMarketLaw n p (⋃ M, F M) ≤
      δ * ENNReal.ofReal (aux_logGammaMassConstant * (n : ℝ)^2) := by
  classical
  obtain ⟨d,rfl⟩ : ∃ d, n = d+1 := ⟨n-1,by omega⟩
  have : Finite (PartialMatching (d+1)) := (aux_model_finite (d+1) p 0).2.1
  let : Fintype (PartialMatching (d+1)) := Fintype.ofFinite _
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (aux_dev_moment p hp (d+1) d le_rfl Set.univ MeasurableSet.univ
    B hB (fun _ _ => trivial) F δ ?_).trans ?_
  · intro M
    rw [M.2, Nat.sub_self]
    exact hF M
  · rw [Set.univ_inter, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul]
    have hlg := aux_log_gamma_mass_bound (m := d+1) (n := d+1) (by omega) (by omega)
      (p := (p : ℝ)) ⟨hp, p.2.2⟩
    refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl hlg).trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hN : 0 < ((d+1 : ℕ) : ℝ) := by positivity
    have hlog : Real.log ((d+1 : ℕ) : ℝ) ≤ ((d+1 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos hN).trans (by linarith)
    have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
    change ((d+1 : ℕ) : ℝ) *
      (aux_logGammaMassConstant * Real.log ((d+1 : ℕ) : ℝ)) ≤ _
    calc
      _ ≤ ((d+1 : ℕ) : ℝ) * (aux_logGammaMassConstant * ((d+1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hA) hN.le
      _ = _ := by ring

lemma aux_rotation_exponential_first_moment {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) {c : ℝ} (hc : 0 < c)
    (hp : ∀ᶠ i in atTop, 0 < (p i : ℝ))
    (B : ∀ i, Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (F : ∀ i, {M : PartialMatching (ns i) // M.pairs.card = ns i} → Set (aux_rawMarketSample (ns i)))
    (hF : ∀ᶠ i in atTop, ∀ M : {M : PartialMatching (ns i) // M.pairs.card = ns i},
      aux_rawMarketLaw (ns i) (p i) (F i M) ≤
        ENNReal.ofReal (Real.exp (-c*ns i)) *
          aux_stableReferenceLaw (ns i) 0 (p i) (aux_stableReferenceEvent (B i))) :
    Tendsto (fun i => aux_rawMarketLaw (ns i) (p i) (⋃ M, F i M)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i => ENNReal.ofReal (aux_logGammaMassConstant *
      ((ns i : ℝ)^2 * Real.exp (-c*ns i)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (((aux_nat_pow_mul_exp_neg_tendsto c hc 2).comp hns).const_mul
      aux_logGammaMassConstant)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hp,hF,(tendsto_atTop.mp hns) 4] with i hpi hFi hni
  refine (aux_rotation_exponential_moment_n hni (p i) hpi (B i) (hB i) (F i) _ hFi).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  ring


noncomputable def aux_wifeQ {n : ℕ} (p : unitInterval) (ω : Profile n × Admissibility n)
    (M : PartialMatching n) : ℝ :=
  (totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p : ℝ)*(n : ℝ)^3)


lemma aux_dense_c_tendsto {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ i in atTop, (9/4 : ℝ)*(1+δ)*(Real.log (ns i))^2 ≤ (p i : ℝ)*(ns i : ℝ)) :
    Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hns)
  refine tendsto_atTop_mono' _ h ?_
  exact (((tendsto_pow_atTop (two_ne_zero)).comp hl).const_mul_atTop
    (by positivity : (0 : ℝ) < (9/4)*(1+δ))).congr fun i => by simp [mul_assoc]


lemma aux_matching_complete_of_card {n : ℕ} (M : PartialMatching n) (hM : M.pairs.card = n) :
    ∃ N : Matching n, N.toPartialMatching = M := by
  classical
  have hmen : M.pairs.image Prod.fst = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn M.left_inj, hM, Fintype.card_fin]
  have hW (m : Fin n) : ∃ w, (m,w) ∈ M.pairs := by
    have hm : m ∈ M.pairs.image Prod.fst := hmen ▸ Finset.mem_univ m
    obtain ⟨⟨u,w⟩,hw,he⟩ := Finset.mem_image.mp hm
    exact ⟨w,he ▸ hw⟩
  choose f hf using hW
  have hfi : Function.Injective f := fun u v huv => congrArg Prod.fst (M.right_inj (hf u) (hf v) huv)
  let N : Matching n := Equiv.ofBijective f ⟨hfi,Finite.surjective_of_injective hfi⟩
  refine ⟨N,?_⟩
  apply PartialMatching.ext
  ext ⟨m,w⟩
  rw [mem_toPartialMatching_pairs]
  exact ⟨fun h => h ▸ hf m, fun h => congrArg Prod.snd (M.left_inj (hf m) h rfl)⟩


def aux_rotationJumpBad {n : ℕ} (p : unitInterval) (a : ℝ) : Set (Profile n × Admissibility n) :=
  {ω | ∃ M N : Matching n, IsPartialStable ω.1 ω.2 M.toPartialMatching ∧
    aux_wifeQ p ω M.toPartialMatching ≤ 2 ∧ aux_rotationStep ω.1 ω.2 M N ∧
    a < aux_wifeQ p ω N.toPartialMatching - aux_wifeQ p ω M.toPartialMatching}

def aux_rotationJumpLimit : Prop :=
  ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ (p : ℕ → unitInterval) (δ : ℝ), 0 < δ →
    (∀ᶠ i in atTop, (9/4 : ℝ)*(1+δ)*(Real.log (ns i))^2 ≤ (p i : ℝ)*(ns i : ℝ)) →
    ∀ a > 0, Tendsto (fun i => marketLaw (ns i) (p i) (aux_rotationJumpBad (p i) a)) atTop (𝓝 0)


/- L_rotation_jump: joint measurability of the score event. -/

lemma aux_cycle_gap_joint_measurable {Ω : Type*} [MeasurableSpace Ω]
    (x y : Ω → ℝ) (z : Ω → Bool × ℝ × ℝ) (hx : Measurable x) (hy : Measurable y)
    (hz : Measurable z) :
    MeasurableSet {w | z w ∈ aux_cycleGapEvent (aux_scoreClamp (x w))
      (aux_scoreClamp (y w)) Set.univ} := by
  have h₁ : MeasurableSet {w | (z w).1 = true} := hz.fst (measurableSet_singleton true)
  have h₂ := measurableSet_lt (aux_scoreClamp_measurable.comp hx) hz.snd.fst
  have h₃ := measurableSet_lt hz.snd.snd (aux_scoreClamp_measurable.comp hy)
  convert h₁.inter (h₂.inter h₃) using 1
  ext w
  simp [aux_cycleGapEvent]

lemma aux_cycle_minimal_joint_measurable {Ω κ : Type*} [MeasurableSpace Ω] [Countable κ]
    (x : Ω → ℝ) (y : κ → Ω → ℝ) (z : κ → Ω → Bool × ℝ × ℝ)
    (hx : Measurable x) (hy : ∀ l, Measurable (y l)) (hz : ∀ l, Measurable (z l)) (j : κ) :
    MeasurableSet {w | aux_cycleRowMinimal (aux_scoreClamp (x w))
      (fun l => aux_scoreClamp (y l w)) (fun l => z l w) j} := by
  let A (l : κ) := {w | z l w ∈ aux_cycleGapEvent (aux_scoreClamp (x w))
    (aux_scoreClamp (y l w)) Set.univ}
  let B (l : κ) := {w | (z j w).2.1 ≤ (z l w).2.1}
  have hA (l : κ) : MeasurableSet (A l) := aux_cycle_gap_joint_measurable _ _ _ hx (hy l) (hz l)
  have hB (l : κ) : MeasurableSet (B l) := measurableSet_le (hz j).snd.fst (hz l).snd.fst
  convert (hA j).inter (MeasurableSet.iInter fun l => (hA l).compl.union (hB l)) using 1
  ext w
  simp [aux_cycleRowMinimal, A, B, imp_iff_not_or]

lemma aux_cycle_row_injective_measurable {Ω κ : Type*} [MeasurableSpace Ω] [Countable κ]
    (z : κ → Ω → ℝ) (hz : ∀ l, Measurable (z l)) :
    MeasurableSet {w | Function.Injective (fun l => z l w)} := by
  classical
  convert MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun l =>
    (measurableSet_eq_fun (hz j) (hz l)).compl.union
      (show MeasurableSet {_w : Ω | j = l} by exact MeasurableSet.const _))) using 1
  ext w
  simp [Function.Injective, imp_iff_not_or]

def aux_cycleIndex {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : σ.support) :
    {j : Fin n // j ≠ i.val} :=
  ⟨σ i.val, Equiv.Perm.mem_support.mp i.property⟩

def aux_refRotationEvent {n : ℕ} (t : ℝ) : Set (aux_stableReferenceSample n 0) :=
  {z | (∀ i, z.1.1 i ∈ Set.Icc 0 1 ∧ z.1.2 i ∈ Set.Icc 0 1) ∧
    ∃ σ : Equiv.Perm (Fin n), σ.IsCycle ∧
      (∀ i : σ.support, Function.Injective (fun j => (aux_cycleReferenceRows z.2.2 i j).2.1) ∧
        aux_cycleRowMinimal (aux_scoreClamp (z.1.1 i)) (fun j : {j : Fin n // j ≠ i.val} => aux_scoreClamp (z.1.2 j))
          (aux_cycleReferenceRows z.2.2 i) (aux_cycleIndex σ i)) ∧
      t ≤ ∑ i ∈ σ.support.attach, ((aux_cycleReferenceRows z.2.2 i (aux_cycleIndex σ i)).2.1 -
        (aux_scoreClamp (z.1.1 i) : ℝ))}

lemma aux_ref_rotation_event_measurable {n : ℕ} (t : ℝ) :
    MeasurableSet (aux_refRotationEvent (n := n) t) := by
  classical
  let Z := aux_stableReferenceSample n 0
  have hx (i : Fin n) : Measurable (fun z : Z => z.1.1 i) := by fun_prop
  have hy (i : Fin n) : Measurable (fun z : Z => z.1.2 i) := by fun_prop
  have hr (i : Fin n) (j : {j : Fin n // j ≠ i}) :
      Measurable (fun z : Z => aux_cycleReferenceRows z.2.2 i j) := by
    unfold aux_cycleReferenceRows
    fun_prop
  let U := ⋂ i : Fin n, (fun z : Z => z.1.1 i) ⁻¹' Set.Icc 0 1 ∩
    (fun z : Z => z.1.2 i) ⁻¹' Set.Icc 0 1
  let V (σ : Equiv.Perm (Fin n)) (i : σ.support) :=
    {z : Z | Function.Injective (fun j => (aux_cycleReferenceRows z.2.2 i j).2.1) ∧
      aux_cycleRowMinimal (aux_scoreClamp (z.1.1 i)) (fun j : {j : Fin n // j ≠ i.val} => aux_scoreClamp (z.1.2 j))
        (aux_cycleReferenceRows z.2.2 i) (aux_cycleIndex σ i)}
  let W (σ : Equiv.Perm (Fin n)) :=
    {z : Z | t ≤ ∑ i ∈ σ.support.attach, ((aux_cycleReferenceRows z.2.2 i (aux_cycleIndex σ i)).2.1 -
      (aux_scoreClamp (z.1.1 i) : ℝ))}
  have hU : MeasurableSet U := .iInter fun i => ((hx i) measurableSet_Icc).inter ((hy i) measurableSet_Icc)
  have hV (σ : Equiv.Perm (Fin n)) (i : σ.support) : MeasurableSet (V σ i) :=
    (aux_cycle_row_injective_measurable _ (fun j => (hr i j).snd.fst)).inter
      (aux_cycle_minimal_joint_measurable _ _ _ (hx i) (fun j : {j : Fin n // j ≠ i.val} => hy j) (hr i) (aux_cycleIndex σ i))
  have hW (σ : Equiv.Perm (Fin n)) : MeasurableSet (W σ) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ =>
      (hr i (aux_cycleIndex σ i)).snd.fst.sub (aux_scoreClamp_measurable.comp (hx i))))
  rw [show aux_refRotationEvent (n := n) t =
      U ∩ ⋃ σ : {σ : Equiv.Perm (Fin n) // σ.IsCycle}, (⋂ i, V σ.val i) ∩ W σ.val by
    ext z
    simp only [aux_refRotationEvent, U, V, W, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_iUnion, Subtype.exists]
    exact and_congr_right fun _ =>
      ⟨fun ⟨σ, hσ, hm, hsum⟩ => ⟨σ,hσ,hm,hsum⟩,
        fun ⟨σ,hσ,hm,hsum⟩ => ⟨σ,hσ,hm,hsum⟩⟩]
  exact hU.inter (MeasurableSet.iUnion fun σ =>
    (MeasurableSet.iInter (hV σ.val)).inter (hW σ.val))

lemma aux_ref_rotation_slice_le_row {n : ℕ} (xy : (Fin n → ℝ) × (Fin n → ℝ))
    (t : ℝ) (a : Fin n → Bool) :
    {off | (xy,(a,off)) ∈ aux_refRotationEvent t} ⊆
      aux_cycleReferenceRows ⁻¹' aux_rotationScoreRowEvent (aux_scoreClamp ∘ xy.1)
        (aux_scoreClamp ∘ xy.2) t := by
  rintro off ⟨_,σ,hσ,hmin,ht⟩
  let x := aux_scoreClamp ∘ xy.1
  let y := aux_scoreClamp ∘ xy.2
  let row := aux_cycleReferenceRows off
  refine ⟨σ,hσ,fun i hi => ?_,?_⟩
  · exact aux_cycle_offdiag_dest_of_minimal i (x i) y (row i) (hmin ⟨i,hi⟩).1
      (aux_cycleIndex σ ⟨i,hi⟩) (hmin ⟨i,hi⟩).2
  · change t ≤ ∑ i ∈ σ.support, aux_cycleMinGap (x i) (fun j : {j : Fin n // j ≠ i} => y j) (row i)
    rw [← Finset.sum_attach]
    refine ht.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    exact (aux_cycle_row_min_gap_of_minimal _ _ _ _ (hmin i).2).symm

def aux_rotationScoreRegion (n : ℕ) (p : unitInterval) : Set (ℝ × ℝ) :=
  {xy | xy.1 ≤ 3*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ∧
    (n : ℝ)/(6*Real.sqrt ((p : ℝ)*n)) ≤ xy.2}

lemma aux_rotation_score_region_measurable (n : ℕ) (p : unitInterval) :
    MeasurableSet (aux_rotationScoreRegion n p) :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_const measurable_snd)

lemma aux_rotation_reference_slice_bound {n : ℕ} (p : unitInterval)
    (xy : (Fin n → ℝ) × (Fin n → ℝ)) (hxy : (∑ i, xy.1 i, ∑ i, xy.2 i) ∈ aux_rotationScoreRegion n p)
    (t : ℝ) (δ : ENNReal)
    (hδ : ∀ x y : Fin n → unitInterval,
      (∑ i, (x i : ℝ), ∑ i, (y i : ℝ)) ∈ aux_rotationScoreRegion n p →
      (∀ i (j : {j : Fin n // j ≠ i}), 0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) →
      aux_cycleOffdiagJointLaw p x y (aux_rotationScoreRowEvent x y t) ≤ δ) :
    let μ := Measure.pi fun _ : aux_scoreOffDiagonal n 0 => aux_edgeLaw p
    let E := Set.univ.pi fun e : aux_scoreOffDiagonal n 0 =>
      aux_stableSliceSet (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) e.val
    μ ({off | (xy,((fun _ => true),off)) ∈ aux_refRotationEvent t} ∩ E) ≤ δ * μ E := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let x := aux_scoreClamp ∘ xy.1
  let y := aux_scoreClamp ∘ xy.2
  let μ := Measure.pi fun _ : aux_scoreOffDiagonal n 0 => aux_edgeLaw p
  let E := Set.univ.pi fun e : aux_scoreOffDiagonal n 0 => aux_stableSliceSet x y e.val
  let D := {off | (xy,((fun _ => true),off)) ∈ aux_refRotationEvent t}
  change μ (D ∩ E) ≤ δ * μ E
  by_cases hU : ∀ i, xy.1 i ∈ Set.Icc 0 1 ∧ xy.2 i ∈ Set.Icc 0 1
  · by_cases hpos : ∀ i (j : {j : Fin n // j ≠ i}), 0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)
    · have hX : ∑ i, (x i : ℝ) = ∑ i, xy.1 i :=
        Finset.sum_congr rfl fun i _ => aux_scoreClamp_eq (hU i).1
      have hY : ∑ i, (y i : ℝ) = ∑ i, xy.2 i :=
        Finset.sum_congr rfl fun i _ => aux_scoreClamp_eq (hU i).2
      have hreg : (∑ i, (x i : ℝ), ∑ i, (y i : ℝ)) ∈ aux_rotationScoreRegion n p := by
        rwa [hX,hY]
      rw [Set.inter_comm D E]
      exact (measure_mono (Set.inter_subset_inter_right E
        (aux_ref_rotation_slice_le_row xy t (fun _ => true)))).trans
          (aux_rotation_reference_slice_tail p x y hpos t δ (hδ x y hreg hpos))
    · push Not at hpos
      obtain ⟨i,j,hj⟩ := hpos
      let e : aux_scoreOffDiagonal n 0 := aux_mmEdge i j j.property.symm
      have he : aux_edgeLaw p (aux_stableSliceSet x y e.val) = 0 := by
        simp only [e, aux_mmEdge, aux_stableSliceSet, j.property.symm, if_false,
          aux_nonblockingEdge_mass, aux_effectiveScore]
        exact ENNReal.ofReal_eq_zero.mpr hj
      have hE : μ E = 0 := by
        dsimp [μ, E]
        rw [Measure.pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ e) he
      rw [measure_mono_null Set.inter_subset_right hE]
      exact bot_le
  · have hD : D = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hU h.1)
    simp [hD]

def aux_rotationRefMap {n : ℕ} (M : Matching n) (z : aux_rawMarketSample n) :
    aux_stableReferenceSample n 0 :=
  let f := (Equiv.sumEmpty (Fin n) (Fin 0))
  aux_stableReferenceFromEdges (fun e => z (f e.1, M (f e.2)))

lemma aux_rotation_ref_map_law {n : ℕ} (p : unitInterval) (M : Matching n) :
    MeasurePreserving (aux_rotationRefMap M) (aux_rawMarketLaw n p) (aux_stableReferenceLaw n 0 p) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let f := Equiv.sumEmpty (Fin n) (Fin 0)
  let e := f.prodCongr (f.trans M)
  have hG : MeasurePreserving (fun (z : aux_rawMarketSample n) (i : aux_scoreEdgeIndex n 0) =>
      z (f i.1, M (f i.2)))
      (aux_rawMarketLaw n p) (Measure.pi fun _ : aux_scoreEdgeIndex n 0 => aux_edgeLaw p) := by
    unfold aux_rawMarketLaw
    convert measurePreserving_piCongrLeft (α := fun _ : aux_scoreEdgeIndex n 0 => Bool × ℝ × ℝ)
      (fun _ => aux_edgeLaw p) e.symm using 1
    funext z i
    have he := (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ => Bool × ℝ × ℝ) e.symm z (e i)).symm
    rw [Equiv.symm_apply_apply] at he
    exact he
  exact (aux_stableReference_from_edges_law n 0 p).comp hG

lemma aux_rotation_ref_map_stable {n : ℕ} (M : Matching n) (B : Set (ℝ × ℝ))
    (z : aux_rawMarketSample n)
    (hX : ∀ m, Function.Injective fun w => (z (m,w)).2.1)
    (hY : ∀ w, Function.Injective fun m => (z (m,w)).2.2)
    (hx : ∀ m w, (z (m,w)).2.1 ∈ Set.Icc 0 1)
    (hy : ∀ w m, (z (m,w)).2.2 ∈ Set.Icc 0 1)
    (h : z ∈ aux_rawStableEvent M.toPartialMatching B) :
    aux_rotationRefMap M z ∈ aux_stableReferenceEvent B := by
  let f := (Equiv.sumEmpty (Fin n) (Fin 0)).symm
  let g := M.symm.trans f
  have hl (a b : Fin n) : (a,b) ∈ M.toPartialMatching.pairs ↔
      ∃ i, f a = .inl i ∧ g b = .inl i := by
    change (a,b) ∈ M.toPartialMatching.pairs ↔
      ∃ i, Sum.inl a = Sum.inl i ∧ Sum.inl (M.symm b) = Sum.inl i
    rw [mem_toPartialMatching_pairs]
    simp only [Sum.inl.injEq, exists_eq_left']
    exact ⟨fun he => M.symm_apply_eq.mpr he.symm, fun he => M.symm_apply_eq.mp he |>.symm⟩
  exact aux_stable_reference_contains M.toPartialMatching f g hl B z hX hY hx hy h

lemma aux_rotation_ref_map_rows {n : ℕ} (M : Matching n) (z : aux_rawMarketSample n) :
    aux_cycleReferenceRows (aux_rotationRefMap M z).2.2 = aux_cycleMarketRows z M := by
  funext i j
  rfl

lemma aux_rotation_ref_map_contains {n : ℕ} (M N : Matching n) (z : aux_rawMarketSample n)
    (hX : ∀ m, Function.Injective fun w => (z (m,w)).2.1)
    (hY : ∀ w, Function.Injective fun m => (z (m,w)).2.2)
    (hx : ∀ m w, (z (m,w)).2.1 ∈ Set.Icc 0 1)
    (hy : ∀ w m, (z (m,w)).2.2 ∈ Set.Icc 0 1)
    (hrot : aux_rotationStep (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M N)
    {t : ℝ} (ht : t ≤ (∑ e ∈ N.toPartialMatching.pairs, (z e).2.1) -
      (∑ e ∈ M.toPartialMatching.pairs, (z e).2.1)) :
    aux_rotationRefMap M z ∈ aux_refRotationEvent t := by
  obtain ⟨σ,hσ,_,hn,rfl⟩ := hrot
  let x := fun i => aux_scoreClamp (z (i,M i)).2.1
  let y := fun i => aux_scoreClamp (z (i,M i)).2.2
  have hσnext (i : Fin n) (hi : i ∈ σ.support) :
      aux_rotationSuccessor (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M i =
        some (σ i) := hn i (Equiv.Perm.mem_support.mp hi)
  have hm (i : σ.support) : aux_cycleRowMinimal (x i)
      (fun j : {j : Fin n // j ≠ i.val} => y j) (aux_cycleMarketRows z M i) (aux_cycleIndex σ i) := by
    obtain ⟨hne,hi⟩ := aux_rotation_successor_score z M hX hY (fun m => hx m (M m))
      (fun m => hy (M m) m) (hσnext i i.property)
    exact hi
  have hgap := (aux_rotation_score_increment z M σ hX hY
    (fun m => hx m (M m)) (fun m => hy (M m) m) hσnext).2
  rw [hgap, ← Finset.sum_attach] at ht
  simp only [Set.mem_ofPred_eq, aux_refRotationEvent, aux_rotation_ref_map_rows]
  refine ⟨fun i => ⟨hx i (M i), hy (M i) i⟩, σ, hσ, fun i => ⟨
    (hX i).comp (M.injective.comp Subtype.val_injective), hm i⟩, ?_⟩
  exact ht.trans_eq (Finset.sum_congr rfl fun i _ => aux_cycle_row_min_gap_of_minimal _ _ _ _ (hm i))

lemma aux_matching_to_partial_injective {n : ℕ} :
    Function.Injective (@Matching.toPartialMatching n) := by
  intro M N h
  ext i
  have hi : (i,M i) ∈ N.toPartialMatching.pairs := h ▸
    (mem_toPartialMatching_pairs M i (M i)).mpr rfl
  exact congrArg Fin.val ((mem_toPartialMatching_pairs N i (M i)).mp hi).symm

def aux_rotationRawBad {n : ℕ} (p : unitInterval) (d : ℝ) (U : PartialMatching n) :
    Set (aux_rawMarketSample n) :=
  {z | z ∈ aux_rawStableEvent U (aux_rotationScoreRegion n p) ∧
    ∃ M N : Matching n, M.toPartialMatching = U ∧
      aux_rotationStep (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M N ∧
      d*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤
        (∑ e ∈ N.toPartialMatching.pairs, (z e).2.1) - ∑ e ∈ U.pairs, (z e).2.1}

lemma aux_rotation_raw_bad_le_reference {n : ℕ} (p : unitInterval) (d : ℝ)
    (U : PartialMatching n) (hU : U.pairs.card = n) (Δ : ENNReal) (hΔ : Δ ≠ ⊤)
    (hδ : ∀ x y : Fin n → unitInterval,
      (∑ i, (x i : ℝ), ∑ i, (y i : ℝ)) ∈ aux_rotationScoreRegion n p →
      (∀ i (j : {j : Fin n // j ≠ i}), 0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) →
      aux_cycleOffdiagJointLaw p x y
        (aux_rotationScoreRowEvent x y (d*n/Real.sqrt ((p : ℝ)*n))) ≤ Δ) :
    aux_rawMarketLaw n p (aux_rotationRawBad p d U) ≤
      Δ * aux_stableReferenceLaw n 0 p (aux_stableReferenceEvent (aux_rotationScoreRegion n p)) := by
  obtain ⟨M,hM⟩ := aux_matching_complete_of_card U hU
  let B := aux_rotationScoreRegion n p
  let t := d*(n : ℝ)/Real.sqrt ((p : ℝ)*n)
  have hB := aux_rotation_score_region_measurable n p
  have hS := (aux_stable_reference_event_measurable (m := n) (u := 0) hB).inter
    (aux_ref_rotation_event_measurable t)
  refine le_trans ?_ (aux_stable_reference_dev p B hB (aux_refRotationEvent t)
    (aux_ref_rotation_event_measurable t) Δ hΔ
    (fun xy hxy => aux_rotation_reference_slice_bound p xy hxy t Δ hδ))
  rw [← (aux_rotation_ref_map_law p M).measure_preimage hS.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [aux_market_edge_scores_ae n p] with z hz hbad
  rcases hbad with ⟨hst,M',N,hM',hrot,ht⟩
  have he : M' = M := aux_matching_to_partial_injective (hM'.trans hM.symm)
  subst M'
  rw [← hM] at hst ht
  exact ⟨aux_rotation_ref_map_stable M B z hz.1.1 hz.2.1 hz.1.2 hz.2.2 hst,
    aux_rotation_ref_map_contains M N z hz.1.1 hz.2.1 hz.1.2 hz.2.2 hrot ht⟩

lemma aux_rotation_row_tail_exp {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop)
    (d : ℝ) (hd : 0 < d) :
    ∃ γ > 0, ∀ᶠ i in atTop, ∀ x y : Fin (ns i) → unitInterval,
      (∑ j, (x j : ℝ), ∑ j, (y j : ℝ)) ∈ aux_rotationScoreRegion (ns i) (p i) →
      (∀ m (j : {j : Fin (ns i) // j ≠ m}), 0 < 1-(p i : ℝ)*(x m : ℝ)*(y j : ℝ)) →
      aux_cycleOffdiagJointLaw (p i) x y
        (aux_rotationScoreRowEvent x y (d*ns i/Real.sqrt ((p i : ℝ)*ns i))) ≤
          ENNReal.ofReal (Real.exp (-γ*(ns i : ℝ))) := by
  obtain ⟨ρ,hρ,h⟩ := aux_rotation_offdiag_score_tail hns p hc d hd
  let α : ℝ := ρ^2/24
  let β : ℝ := d/96
  let γ := min α β / 2
  have hγ : 0 < γ := half_pos (lt_min (by dsimp [α]; positivity) (by dsimp [β]; positivity))
  have hγeq : 2*γ = min α β := by dsimp [γ]; ring
  have hα : 0 < α-γ := by linarith [min_le_left α β]
  have hβ : 0 < β-γ := by linarith [min_le_right α β]
  have h1 : Tendsto (fun i => (ns i : ℝ)*Real.exp (-(α-γ)*(ns i : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (aux_nat_pow_mul_exp_neg_tendsto (α-γ) hα 1).comp hns
  have h2 : Tendsto (fun i => ((ns i : ℝ)+1)*Real.exp (-(β-γ)*(ns i : ℝ))) atTop (𝓝 0) := by
    have h' := ((aux_nat_pow_mul_exp_neg_tendsto (β-γ) hβ 1).comp hns).add
      ((aux_nat_pow_mul_exp_neg_tendsto (β-γ) hβ 0).comp hns)
    simpa [add_mul, Function.comp_def] using h'
  have h3 : ∀ᶠ i in atTop, (ns i : ℝ)*Real.exp (-(α-γ)*(ns i : ℝ)) +
      ((ns i : ℝ)+1)*Real.exp (-(β-γ)*(ns i : ℝ)) ≤ 1 := by
    exact ((tendsto_order.mp (h1.add h2)).2 1 (by norm_num)).mono fun i hi => hi.le
  refine ⟨γ,hγ,?_⟩
  filter_upwards [h,h3] with i hi hsum x y hxy hpos
  refine (hi x y hxy.1 hxy.2 hpos).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show -(ρ^2*(ns i : ℝ)/24) = -α*(ns i : ℝ) by dsimp [α]; ring,
    show -(d*(ns i : ℝ)/96) = -β*(ns i : ℝ) by dsimp [β]; ring]
  calc
    _ = ((ns i : ℝ)*Real.exp (-(α-γ)*(ns i : ℝ)) +
        ((ns i : ℝ)+1)*Real.exp (-(β-γ)*(ns i : ℝ))) * Real.exp (-γ*(ns i : ℝ)) := by
      have he (b : ℝ) : Real.exp (-b*(ns i : ℝ)) =
          Real.exp (-(b-γ)*(ns i : ℝ))*Real.exp (-γ*(ns i : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he α, he β]
      ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le

lemma aux_rotation_raw_bad_tendsto {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop)
    (d : ℝ) (hd : 0 < d) :
    Tendsto (fun i => aux_rawMarketLaw (ns i) (p i)
      (⋃ U : {U : PartialMatching (ns i) // U.pairs.card = ns i}, aux_rotationRawBad (p i) d U.val))
      atTop (𝓝 0) := by
  obtain ⟨γ,hγ,hrow⟩ := aux_rotation_row_tail_exp hns p hc d hd
  have hp : ∀ᶠ i in atTop, 0 < (p i : ℝ) := by
    filter_upwards [hc.eventually_ge_atTop (1 : ℝ)] with i hi
    exact pos_of_mul_pos_left (zero_lt_one.trans_le hi) (Nat.cast_nonneg _)
  apply aux_rotation_exponential_first_moment hns p hγ hp
    (fun i => aux_rotationScoreRegion (ns i) (p i)) (fun i => aux_rotation_score_region_measurable _ _)
  filter_upwards [hrow] with i hi U
  exact aux_rotation_raw_bad_le_reference (p i) d U.val U.property _ ENNReal.ofReal_ne_top hi

def aux_rotationAbsoluteBad {n : ℕ} (p : unitInterval) (a : ℝ) : Set (aux_rawMarketSample n) :=
  {z | ∃ M : PartialMatching n, IsPartialStable (aux_marketFromEdgeScores z).1
    (aux_marketFromEdgeScores z).2 M ∧
    (a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) ≤
      |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
        (p : ℝ)*M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1| ∨
    a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) ≤
      |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
        (p : ℝ)*M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|)}

def aux_rotationRelativeBad {n : ℕ} (p : unitInterval) (a : ℝ) : Set (aux_rawMarketSample n) :=
  {z | ∃ M : PartialMatching n, IsPartialStable (aux_marketFromEdgeScores z).1
    (aux_marketFromEdgeScores z).2 M ∧ M.pairs.card = n ∧
    ¬ (0 < ∑ e ∈ M.pairs, (z e).2.1 ∧ 0 < ∑ e ∈ M.pairs, (z e).2.2 ∧
      |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
        ((p : ℝ)*n*∑ e ∈ M.pairs, (z e).2.1) - 1| ≤ a ∧
      |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
        ((p : ℝ)*n*∑ e ∈ M.pairs, (z e).2.2) - 1| ≤ a ∧
      |(p : ℝ)*(∑ e ∈ M.pairs, (z e).2.1)*(∑ e ∈ M.pairs, (z e).2.2)/n - 1| ≤ a)}

lemma aux_complete_market_card {n : ℕ} (M : Matching n) : M.toPartialMatching.pairs.card = n := by
  simp [Matching.toPartialMatching]

lemma aux_rotation_good_score_region {n : ℕ} (hn : 0 < n) (p : unitInterval) (hp : 0 < (p : ℝ))
    (z : aux_rawMarketSample n) (M : Matching n)
    (hM : IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.toPartialMatching)
    (hq : aux_wifeQ p (aux_marketFromEdgeScores z) M.toPartialMatching ≤ 2)
    (hbad : z ∉ aux_rotationRelativeBad p (1/3)) :
    z ∈ aux_rawStableEvent M.toPartialMatching (aux_rotationScoreRegion n p) := by
  let U := M.toPartialMatching
  let X := ∑ e ∈ U.pairs, (z e).2.1
  let Y := ∑ e ∈ U.pairs, (z e).2.2
  let W : ℝ := totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 U
  let c := (p : ℝ)*(n : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc : 0 < c := mul_pos hp hn'
  have h : 0 < X ∧ 0 < Y ∧ |W/(c*X)-1| ≤ (1/3 : ℝ) ∧
      |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 U : ℝ) /
        (c*Y)-1| ≤ (1/3 : ℝ) ∧ |(p : ℝ)*X*Y/n-1| ≤ (1/3 : ℝ) := by
    by_contra ht
    exact hbad ⟨U,hM,aux_complete_market_card M,ht⟩
  have hq' : W/(n*Real.sqrt c) ≤ 2 := by
    simpa only [aux_wifeQ, aux_market_rank_scale_eq] using hq
  have hW : 2/3 ≤ W/(c*X) := by linarith [neg_le_of_abs_le h.2.2.1]
  have hXY : (n : ℝ)/2 ≤ (c/n)*X*Y := by
    have h0 : (1/2 : ℝ) ≤ (p : ℝ)*X*Y/n := by linarith [neg_le_of_abs_le h.2.2.2.2]
    have h1 := (le_div_iff₀ hn').mp h0
    rw [show c/n = (p : ℝ) by dsimp [c]; field_simp]
    linarith
  exact ⟨hM,aux_cycle_score_region hc hn' h.1 hq' hW hXY⟩

lemma aux_rotation_good_absolute {n : ℕ} (p : unitInterval) (a : ℝ) (z : aux_rawMarketSample n)
    (hgood : z ∉ aux_rotationAbsoluteBad p (a/4)) (M : Matching n)
    (hM : IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.toPartialMatching) :
    |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.toPartialMatching : ℝ) -
      ((p : ℝ)*n)*(∑ e ∈ M.toPartialMatching.pairs, (z e).2.1)| ≤
      (a/4)*(n : ℝ)*Real.sqrt ((p : ℝ)*n) := by
  apply le_of_not_ge
  intro he
  apply hgood
  refine ⟨M.toPartialMatching,hM,Or.inl ?_⟩
  rw [aux_complete_market_card]
  simpa only [mul_assoc] using he

lemma aux_rotation_jump_cover {n : ℕ} (hn : 0 < n) (p : unitInterval) (hp : 0 < (p : ℝ)) (a : ℝ) :
    aux_marketFromEdgeScores ⁻¹' aux_rotationJumpBad p a ⊆
      (aux_rotationAbsoluteBad p (a/4) ∪ aux_rotationRelativeBad p (1/3)) ∪
      (⋃ U : {U : PartialMatching n // U.pairs.card = n}, aux_rotationRawBad p (a/2) U.val) := by
  rintro z ⟨M,N,hM,hq,hrot,hjump⟩
  by_contra hbad
  have ha : z ∉ aux_rotationAbsoluteBad p (a/4) := fun h => hbad (Or.inl (Or.inl h))
  have hb : z ∉ aux_rotationRelativeBad p (1/3) := fun h => hbad (Or.inl (Or.inr h))
  have hN : IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 N.toPartialMatching := by
    obtain ⟨σ,_,hne,hnext,rfl⟩ := hrot
    exact (aux_rotation_stable hM σ hnext hne).1
  have hscore := aux_rotation_good_score_region hn p hp z M hM hq hb
  have hW := aux_rotation_good_absolute p a z ha M hM
  have hW' := aux_rotation_good_absolute p a z ha N hN
  have hlarge : a/2*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤
      (∑ e ∈ N.toPartialMatching.pairs, (z e).2.1) -
      (∑ e ∈ M.toPartialMatching.pairs, (z e).2.1) := by
    apply le_of_not_ge
    intro hs
    have ht := aux_rotation_normalized_transfer (mul_pos hp (Nat.cast_pos.mpr hn))
      (Nat.cast_pos.mpr hn) hW hW' hs
    exact (not_lt_of_ge ht) (by simpa only [aux_wifeQ, aux_market_rank_scale_eq] using hjump)
  exact hbad (Or.inr (Set.mem_iUnion.mpr
    ⟨⟨M.toPartialMatching,aux_complete_market_card M⟩,hscore,M,N,rfl,hrot,hlarge⟩))

lemma aux_rotation_jump : aux_rotationJumpLimit := by
  intro ns hns p δ hδ h a ha
  have hc := aux_dense_c_tendsto hns p hδ h
  have hA : Tendsto (fun i => aux_rawMarketLaw (ns i) (p i)
      (aux_rotationAbsoluteBad (p i) (a/4))) atTop (𝓝 0) :=
    aux_rank_absolute hns p hc (by positivity)
  have hB : Tendsto (fun i => aux_rawMarketLaw (ns i) (p i)
      (aux_rotationRelativeBad (p i) (1/3))) atTop (𝓝 0) :=
    aux_above_rank_relative hns p hc (by norm_num)
  have hC := aux_rotation_raw_bad_tendsto hns p hc (a/2) (by positivity)
  have ht := (hA.add hB).add hC
  simp only [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 1, hc.eventually_ge_atTop (1 : ℝ)] with i hn hi
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hi) (Nat.cast_nonneg _)
  rw [← (aux_market_from_edge_scores_law (ns i) (p i)).measure_preimage
    (MeasurableSet.of_discrete : MeasurableSet (aux_rotationJumpBad (p i) a)).nullMeasurableSet]
  exact (measure_mono (aux_rotation_jump_cover (by omega) (p i) hp a)).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))

lemma aux_da_held_proposal_rank {n : ℕ} {P : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : aux_daReachable P A s) (m w v : Fin n)
    (hw : aux_daHeld P s m w) (hv : (m,v) ∈ s) :
    P.manRank m v ≤ P.manRank m w := by
  induction hs with
  | refl => simp [aux_daHeld] at hw
  | @tail s t hs ht ih =>
    obtain ⟨i,j,he,rfl⟩ := ht
    have hsub : s ⊆ insert (i,j) s := Finset.subset_insert _ _
    by_cases hwold : (m,w) ∈ s
    · have hw' := aux_da_held_backward hsub hw hwold
      rcases Finset.mem_insert.mp hv with hvnew | hvold
      · have : m = i := congrArg Prod.fst hvnew
        subst i
        exact (he.1 w hw').elim
      · exact ih hw' hvold
    · have hwnew := (Finset.mem_insert.mp hw.1).resolve_right hwold
      have : m = i := congrArg Prod.fst hwnew
      subst i
      rcases Finset.mem_insert.mp hv with hvnew | hvold
      · have h : v = w := congrArg Prod.snd (hvnew.trans hwnew.symm)
        rw [h]
      · by_contra! hlt
        exact hwold ((aux_da_invariants hs).2.2 m v w hvold
          (by
            have h : w = j := congrArg Prod.snd hwnew
            rw [h]
            exact he.2.1) hlt)

lemma aux_da_held_rank_count {n : ℕ} {P : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : aux_daReachable P A s) {m w : Fin n}
    (hw : aux_daHeld P s m w) :
    wifeRank P A m w = (s.filter (fun e => e.1 = m)).card := by
  classical
  let V := Finset.univ.filter fun v : Fin n => A (m,v) ∧ P.manRank m v < P.manRank m w
  have hn : w ∉ V := by simp [V]
  have h := aux_da_invariants hs
  have he : s.filter (fun e => e.1 = m) =
      (insert w V).map ⟨fun v => (m,v), fun u v huv => congrArg Prod.snd huv⟩ := by
    ext ⟨i,v⟩
    constructor
    · intro he
      obtain ⟨hv, hi⟩ := Finset.mem_filter.mp he
      change i = m at hi
      subst i
      refine Finset.mem_map.mpr ⟨v, Finset.mem_insert.mpr ?_, rfl⟩
      rcases (aux_da_held_proposal_rank hs m w v hw hv).lt_or_eq with hlt | he
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 _ hv,hlt⟩)
      · exact Or.inl ((P.manRank m).injective he)
    · intro he
      obtain ⟨j,hj,heq⟩ := Finset.mem_map.mp he
      change (m,j) = (i,v) at heq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      apply Finset.mem_filter.mpr
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨hw.1,rfl⟩
      · have hv := (Finset.mem_filter.mp hj).2
        exact ⟨h.2.2 m w j hw.1 hv.1 hv.2, rfl⟩
  rw [he, Finset.card_map, Finset.card_insert_of_notMem hn]
  simp [wifeRank, V, Nat.add_comm]

lemma aux_da_proposal_count {n : ℕ} {P : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : aux_daReachable P A s) (M : Matching n)
    (hM : M.toPartialMatching = aux_daMatching P A s hs) :
    totalWifeRank P A M.toPartialMatching = s.card := by
  classical
  simp only [totalWifeRank, Matching.toPartialMatching, Finset.sum_map]
  rw [Finset.card_eq_sum_card_fiberwise (s := s) (t := Finset.univ) (f := Prod.fst)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ => aux_da_held_rank_count hs ?_
  apply (aux_da_mem_matching hs m (M m)).mp
  rw [← hM]
  exact (mem_toPartialMatching_pairs M _ _).mpr rfl

lemma aux_da_all_recipients_terminal {n : ℕ} {P : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : aux_daReachable P A s)
    (hseen : s.image Prod.snd = Finset.univ) :
    ∀ t, ¬aux_daStep P A s t := by
  classical
  have h (w : Fin n) : ∃ m, aux_daHeld P s m w := by
    have hw : w ∈ s.image Prod.snd := hseen ▸ Finset.mem_univ _
    obtain ⟨⟨m,v⟩,hm,rfl⟩ := Finset.mem_image.mp hw
    exact aux_da_held_exists hm
  choose f hf using h
  have hinj : Function.Injective f := fun u v huv =>
    (aux_da_invariants hs).2.1 (f u) u v (hf u) (huv ▸ hf v)
  have hsurj := Finite.surjective_of_injective hinj
  rintro t ⟨m,w,hem,_⟩
  obtain ⟨u,rfl⟩ := hsurj m
  exact hem.1 u (hf u)


lemma aux_coupon_floor_limit {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun i => ENNReal.ofReal ((ns i : ℝ) *
      Real.exp (-(⌊(1 + ζ) * (ns i : ℝ) * Real.log (ns i : ℝ)⌋₊ : ℝ) / (ns i : ℝ))))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun i => (ns i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hns
  have hl : Tendsto (fun i => Real.log (ns i : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hn
  have hpos : ∀ᶠ i in atTop, (1 : ℝ) ≤ ns i := (tendsto_atTop.mp hn) 1
  have hl' : ∀ᶠ i in atTop, 2 / ζ ≤ Real.log (ns i : ℝ) := (tendsto_atTop.mp hl) _
  have hdom : ∀ᶠ i in atTop, (ns i : ℝ) *
      Real.exp (-(⌊(1 + ζ) * (ns i : ℝ) * Real.log (ns i : ℝ)⌋₊ : ℝ) / (ns i : ℝ)) ≤
        Real.exp (-(ζ/2 * Real.log (ns i : ℝ))) := by
    filter_upwards [hpos, hl'] with i hi hj
    let N : ℝ := ns i
    let L := ⌊(1 + ζ) * N * Real.log N⌋₊
    have hN : 0 < N := zero_lt_one.trans_le hi
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hi
    have hfloor : (1 + ζ) * N * Real.log N < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hscale : 2 ≤ ζ * Real.log N := by
      rw [mul_comm]
      exact (div_le_iff₀ hζ).mp hj
    have hscale' : 1 ≤ (ζ / 2 * Real.log N) * N := by
      have : 1 ≤ ζ / 2 * Real.log N := by linarith
      exact one_le_mul_of_one_le_of_one_le this hi
    have hL : (1 + ζ/2) * N * Real.log N ≤ (L : ℝ) := by nlinarith
    change N * Real.exp (-(L : ℝ) / N) ≤ _
    rw [show N * Real.exp (-(L : ℝ) / N) = Real.exp (Real.log N + -(L : ℝ) / N) by
      rw [Real.exp_add, Real.exp_log hN], Real.exp_le_exp]
    have hL' : (1 + ζ/2) * Real.log N ≤ (L : ℝ) / N := by
      apply (le_div_iff₀ hN).2
      simpa only [mul_right_comm] using hL
    rw [neg_div]
    linarith
  have hlim := ENNReal.tendsto_ofReal
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hl.const_mul_atTop (by positivity : 0 < ζ/2))))
  simp only [ENNReal.ofReal_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ => bot_le) (hdom.mono fun _ h => ENNReal.ofReal_le_ofReal h)


lemma aux_da_next_name_mass_eq {n : ℕ} (p : unitInterval) (past : List (Fin n))
    (ℓ : ℕ) {a b : Fin n} (ha : a ∉ past) (hb : b ∉ past) :
    let μ := Measure.pi fun _ : Fin n => aux_edgeLaw p
    μ {r | let l := aux_rowAllowed r
      l.length = ℓ ∧ l.take past.length = past ∧ l[past.length]? = some a} =
    μ {r | let l := aux_rowAllowed r
      l.length = ℓ ∧ l.take past.length = past ∧ l[past.length]? = some b} := by
  classical
  let : MeasurableSpace (List (Fin n)) := ⊤
  let π := Equiv.swap a b
  let E (j : Fin n) := {r : Fin n → Bool × ℝ × ℝ | let l := aux_rowAllowed r
    l.length = ℓ ∧ l.take past.length = past ∧ l[past.length]? = some j}
  have hE : MeasurableSet (E a) := aux_row_allowed_measurable
    (t := {l | l.length = ℓ ∧ l.take past.length = past ∧ l[past.length]? = some a}) (by trivial)
  have hfix : past.map π = past := by
    calc
      _ = past.map id := by
        apply List.map_congr_left
        intro j hj
        change Equiv.swap a b j = j
        exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hj)) (fun h => hb (h ▸ hj))
      _ = _ := List.map_id _
  change (Measure.pi fun _ : Fin n => aux_edgeLaw p) (E a) =
    (Measure.pi fun _ : Fin n => aux_edgeLaw p) (E b)
  rw [← aux_row_relabel_event n p π (E a) hE]
  apply measure_congr
  filter_upwards [aux_row_score_no_ties n p] with r hr
  change (let l := aux_rowAllowed (fun w => r (π w))
    l.length = ℓ ∧ l.take past.length = past ∧ l[past.length]? = some a) ↔
    (let l := aux_rowAllowed r
    l.length = ℓ ∧ l.take past.length = past ∧ l[past.length]? = some b)
  rw [aux_row_allowed_relabel r π hr]
  dsimp only
  rw [Equiv.symm_swap, List.length_map, ← List.map_take, List.getElem?_map]
  have hmap : ∀ l : List (Fin n), l.map π = past ↔ l = past := by
    intro l
    constructor
    · intro hl
      have h := congrArg (List.map π) hl
      rw [hfix, List.map_map] at h
      simpa [π, Function.comp_def] using h
    · rintro rfl
      exact hfix
  rw [hmap]
  have hopt : ∀ o : Option (Fin n), o.map π = some a ↔ o = some b := by
    intro o
    cases o with
    | none => simp
    | some v =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => π.injective (h.trans (Equiv.swap_apply_right a b).symm),
        fun h => h.symm ▸ Equiv.swap_apply_right a b⟩
  rw [hopt]


def aux_upperEndpointsAvailable {n : ℕ} (ω : Profile n × Admissibility n) (ζ : ℝ) : Prop :=
  ∃ M N : Matching n, IsPartialStable ω.1 ω.2 M.toPartialMatching ∧
    IsPartialStable ω.1 ω.2 N.toPartialMatching ∧
    (totalWifeRank ω.1 ω.2 M.toPartialMatching : ℝ) ≤ (1+ζ)*(n : ℝ)*Real.log n ∧
    (totalHusbandRank ω.1 ω.2 N.toPartialMatching : ℝ) ≤ (1+ζ)*(n : ℝ)*Real.log n ∧
    ∀ K : Matching n, IsPartialStable ω.1 ω.2 K.toPartialMatching → ∀ w,
      ω.1.womanRank w (N.symm w) ≤ ω.1.womanRank w (K.symm w)

def aux_couponEndpointLimit : Prop :=
  ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop →
    ∀ (p : ℕ → unitInterval) (ζ : ℝ), 0 < ζ →
      Tendsto (fun i => marketLaw (ns i) (p i) {ω |
        (∀ M : PartialMatching (ns i), IsPartialStable ω.1 ω.2 M → M.pairs.card = ns i) ∧
        ¬ aux_upperEndpointsAvailable ω ζ}) atTop (𝓝 0)


lemma aux_flip_total_rank {n : ℕ} (P : Profile n) (A : Admissibility n) (M : PartialMatching n) :
    totalHusbandRank P A (aux_flipMatching M) =
      totalWifeRank (aux_flipProfile P) (aux_flipAdmissibility A) M := by
  simp only [totalWifeRank, totalHusbandRank, aux_flipMatching, Finset.sum_map]
  rfl

lemma aux_upper_endpoints_from_da {n : ℕ} (ω : Profile n × Admissibility n) (ζ : ℝ)
    (hcomp : ∀ M : PartialMatching n, IsPartialStable ω.1 ω.2 M → M.pairs.card = n)
    {s t : Finset (Fin n × Fin n)}
    (hs : aux_daReachable ω.1 ω.2 s) (hs' : ∀ u, ¬aux_daStep ω.1 ω.2 s u)
    (ht : aux_daReachable (aux_flipProfile ω.1) (aux_flipAdmissibility ω.2) t)
    (ht' : ∀ u, ¬aux_daStep (aux_flipProfile ω.1) (aux_flipAdmissibility ω.2) t u)
    (hbS : (s.card : ℝ) ≤ (1+ζ)*n*Real.log n)
    (hbT : (t.card : ℝ) ≤ (1+ζ)*n*Real.log n) :
    aux_upperEndpointsAvailable ω ζ := by
  let Q := aux_flipProfile ω.1
  let A := aux_flipAdmissibility ω.2
  let U := aux_daMatching ω.1 ω.2 s hs
  let V := aux_daMatching Q A t ht
  have hU : IsPartialStable ω.1 ω.2 U := aux_da_stable hs hs'
  have hV : IsPartialStable Q A V := aux_da_stable ht ht'
  have hV' : IsPartialStable ω.1 ω.2 (aux_flipMatching V) := by
    rcases ω with ⟨⟨_,_⟩,_⟩
    exact aux_flip_stable hV
  obtain ⟨M,hM⟩ := aux_matching_complete_of_card U (hcomp _ hU)
  obtain ⟨N,hN⟩ := aux_matching_complete_of_card (aux_flipMatching V) (hcomp _ hV')
  obtain ⟨N',hN'⟩ := aux_matching_complete_of_card V
    (show V.pairs.card = n by simpa only [aux_flipMatching, Finset.card_map] using hcomp _ hV')
  refine ⟨M,N,hM.symm ▸ hU,hN.symm ▸ hV',?_,?_,?_⟩
  · exact_mod_cast (aux_da_proposal_count hs M hM) ▸ hbS
  · rw [hN, aux_flip_total_rank, ← hN', aux_da_proposal_count ht N' hN']
    exact hbT
  · intro K hK w
    have he : (w,K.symm w) ∈ (aux_flipMatching K.toPartialMatching).pairs :=
      (aux_flip_mem _ _ _).2 ((mem_toPartialMatching_pairs K _ _).2 (K.apply_symm_apply w))
    obtain ⟨v,hv,hr⟩ := aux_da_optimal ht ht' (aux_flip_stable hK) w (K.symm w) he
    have hv' : (v,w) ∈ N.toPartialMatching.pairs := hN.symm ▸ (aux_flip_mem _ _ _).2 hv
    have heq : v = N.symm w := N.eq_symm_apply.mpr ((mem_toPartialMatching_pairs N v w).mp hv')
    exact heq ▸ hr



/- L_da_coupon: condition on lengths, receiver ranks, and per-row prefixes. -/

def aux_couponExtend {n : ℕ} (q : Fin n → List (Fin n)) (m w : Fin n) :
    Fin n → List (Fin n) :=
  Function.update q m (q m ++ [w])

lemma aux_coupon_take_append_iff {α : Type*} (l q : List α) (w : α) :
    l.take (q.length+1) = q ++ [w] ↔ l.take q.length = q ∧ l[q.length]? = some w := by
  constructor
  · intro he
    have h₁ := congrArg (List.take q.length) he
    have h₂ := congrArg (fun v : List α => v[q.length]?) he
    exact ⟨by simpa [List.take_take] using h₁,
      by simpa [List.getElem?_take_of_succ] using h₂⟩
  · rintro ⟨h₁,h₂⟩
    simp [List.take_add_one,h₁,h₂]

noncomputable def aux_couponRows {n : ℕ} (z : aux_rawMarketSample n) (m : Fin n) :=
  aux_rowAllowed (fun j => z (m,j))

def aux_couponCylinder {n : ℕ} (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (H : Set (Fin n → Fin n → ℝ)) : Set (aux_rawMarketSample n) :=
  {z | (∀ i, (aux_couponRows z i).length = ℓ i ∧
    (aux_couponRows z i).take (q i).length = q i) ∧ (fun j i => (z (i,j)).2.2) ∈ H}

lemma aux_coupon_cylinder_measurable {n : ℕ} (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    {H : Set (Fin n → Fin n → ℝ)} (hH : MeasurableSet H) :
    MeasurableSet (aux_couponCylinder ℓ q H) := by
  letI : MeasurableSpace (List (Fin n)) := ⊤
  have hR (i : Fin n) : Measurable (fun z : aux_rawMarketSample n => aux_couponRows z i) :=
    aux_row_allowed_measurable.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j))
  have hW : Measurable (fun (z : aux_rawMarketSample n) j i => (z (i,j)).2.2) := by fun_prop
  rw [show aux_couponCylinder ℓ q H = (⋂ i : Fin n, (fun z => aux_couponRows z i) ⁻¹'
      {l | l.length = ℓ i ∧ l.take (q i).length = q i}) ∩
      (fun (z : aux_rawMarketSample n) j i => (z (i,j)).2.2) ⁻¹' H by
    ext z
    simp [aux_couponCylinder]]
  exact (MeasurableSet.iInter fun i => (hR i) (by trivial)).inter (hW hH)

lemma aux_coupon_cylinder_extend {n : ℕ} (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (H : Set (Fin n → Fin n → ℝ)) (m w : Fin n) :
    aux_couponCylinder ℓ (aux_couponExtend q m w) H =
      aux_couponCylinder ℓ q H ∩ {z | (aux_couponRows z m)[(q m).length]? = some w} := by
  ext z
  simp only [aux_couponCylinder, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h,hH⟩
    have h₁ := h m
    rw [aux_couponExtend, Function.update_self, List.length_append, List.length_singleton,
      aux_coupon_take_append_iff] at h₁
    refine ⟨⟨fun i => ?_,hH⟩,h₁.2.2⟩
    by_cases hi : i = m
    · subst i
      exact ⟨h₁.1,h₁.2.1⟩
    · simpa [aux_couponExtend, Function.update_of_ne hi] using h i
  · rintro ⟨⟨h,hH⟩,hn⟩
    refine ⟨fun i => ?_,hH⟩
    by_cases hi : i = m
    · subst i
      simp only [aux_couponExtend, Function.update_self, List.length_append,
        List.length_singleton, aux_coupon_take_append_iff]
      exact ⟨(h m).1,(h m).2,hn⟩
    · simpa [aux_couponExtend, Function.update_of_ne hi] using h i

lemma aux_coupon_cylinder_extend_mass_eq {n : ℕ} (p : unitInterval)
    (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    {H : Set (Fin n → Fin n → ℝ)} (hH : MeasurableSet H) (m : Fin n)
    {a b : Fin n} (ha : a ∉ q m) (hb : b ∉ q m) :
    aux_rawMarketLaw n p (aux_couponCylinder ℓ (aux_couponExtend q m a) H) =
      aux_rawMarketLaw n p (aux_couponCylinder ℓ (aux_couponExtend q m b) H) := by
  letI : MeasurableSpace (List (Fin n)) := ⊤
  let T (w i : Fin n) := {l : List (Fin n) | l.length = ℓ i ∧
    l.take (aux_couponExtend q m w i).length = aux_couponExtend q m w i}
  have hh (w : Fin n) := aux_da_row_events_factor p (T w) (fun _ => by trivial) H hH
  rw [show aux_rawMarketLaw n p (aux_couponCylinder ℓ (aux_couponExtend q m a) H) = _ from hh a,
    show aux_rawMarketLaw n p (aux_couponCylinder ℓ (aux_couponExtend q m b) H) = _ from hh b]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = m
  · subst i
    simpa [T, aux_couponExtend, Set.preimage, List.length_append, List.length_singleton,
      aux_coupon_take_append_iff, aux_rowAllowed, and_assoc] using
      aux_da_next_name_mass_eq p (q m) (ℓ m) ha hb
  · simp [T, aux_couponExtend, Function.update_of_ne hi]

lemma aux_coupon_next_fresh {α : Type*} {l q : List α} {w : α} (hl : l.Nodup)
    (hq : l.take q.length = q) (hw : l[q.length]? = some w) :
    w ∉ q := by
  have h := (List.take_sublist (q.length+1) l).nodup hl
  rw [(aux_coupon_take_append_iff l q w).mpr ⟨hq,hw⟩] at h
  intro hm
  exact h.disjoint hm (by simp)

lemma aux_coupon_cylinder_partition {n : ℕ} (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (H : Set (Fin n → Fin n → ℝ)) (m : Fin n) (hm : (q m).length < ℓ m) :
    aux_couponCylinder ℓ q H = ⋃ j : Fin n, aux_couponCylinder ℓ (aux_couponExtend q m j) H := by
  ext z
  simp only [Set.mem_iUnion, aux_coupon_cylinder_extend, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro hz
    have hlen : (q m).length < (aux_couponRows z m).length := by rw [(hz.1 m).1]; exact hm
    exact ⟨(aux_couponRows z m)[(q m).length], hz, List.getElem?_eq_getElem hlen⟩
  · rintro ⟨j,hz,_⟩
    exact hz

lemma aux_coupon_extend_disjoint {n : ℕ} (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (H : Set (Fin n → Fin n → ℝ)) (m : Fin n) :
    Pairwise (fun a b : Fin n => Disjoint (aux_couponCylinder ℓ (aux_couponExtend q m a) H)
      (aux_couponCylinder ℓ (aux_couponExtend q m b) H)) := by
  intro a b hab
  rw [aux_coupon_cylinder_extend, aux_coupon_cylinder_extend, Set.disjoint_left]
  intro z ha hb
  exact hab (Option.some.inj (ha.2.symm.trans hb.2))

lemma aux_coupon_cylinder_avoid_bound {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    {H : Set (Fin n → Fin n → ℝ)} (hH : MeasurableSet H) (m w : Fin n)
    (hm : (q m).length < ℓ m) (hw : w ∉ q m) :
    ∑ j ∈ Finset.univ.erase w,
        (aux_rawMarketLaw n p).real (aux_couponCylinder ℓ (aux_couponExtend q m j) H) ≤
      (1-1/(n : ℝ))*(aux_rawMarketLaw n p).real (aux_couponCylinder ℓ q H) := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let μ := aux_rawMarketLaw n p
  have : IsProbabilityMeasure μ := by unfold μ aux_rawMarketLaw; infer_instance
  let C := aux_couponCylinder ℓ q H
  let D j := aux_couponCylinder ℓ (aux_couponExtend q m j) H
  have hle (j : Fin n) : μ.real (D j) ≤ μ.real (D w) := by
    by_cases hj : j ∈ q m
    · have he : D j = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hz' := hz
        change z ∈ aux_couponCylinder ℓ (aux_couponExtend q m j) H at hz'
        rw [aux_coupon_cylinder_extend] at hz'
        exact aux_coupon_next_fresh (aux_sorted_allowed_nodup _ _) (hz'.1.1 m).2 hz'.2 hj
      simp [he, measureReal_nonneg]
    · exact le_of_eq (congrArg ENNReal.toReal
        (aux_coupon_cylinder_extend_mass_eq p ℓ q hH m hj hw))
  have hsplit : μ.real C = ∑ j : Fin n, μ.real (D j) := by
    change μ.real (aux_couponCylinder ℓ q H) = _
    rw [aux_coupon_cylinder_partition ℓ q H m hm, measureReal_iUnion_fintype (μ := μ)
      (aux_coupon_extend_disjoint ℓ q H m) (fun _ => aux_coupon_cylinder_measurable ℓ _ hH)
      (fun _ => measure_ne_top _ _)]
  have hhit : μ.real C / (n : ℝ) ≤ μ.real (D w) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    rw [hsplit]
    calc
      _ ≤ ∑ _j : Fin n, μ.real (D w) := Finset.sum_le_sum fun _ _ => hle _
      _ = _ := by simp [mul_comm]
  have hs : (∑ j ∈ Finset.univ.erase w, μ.real (D j)) + μ.real (D w) = μ.real C := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ w), hsplit]
  change (∑ j ∈ Finset.univ.erase w, μ.real (D j)) ≤ (1-1/(n : ℝ))*μ.real C
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  linarith

def aux_couponPairs {n : ℕ} (q : Fin n → List (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.2 ∈ q e.1

lemma aux_coupon_pairs_mem {n : ℕ} (q : Fin n → List (Fin n)) (m w : Fin n) :
    (m,w) ∈ aux_couponPairs q ↔ w ∈ q m := by simp [aux_couponPairs]

lemma aux_coupon_extend_pairs {n : ℕ} (q : Fin n → List (Fin n)) (m w : Fin n) :
    aux_couponPairs (aux_couponExtend q m w) = insert (m,w) (aux_couponPairs q) := by
  ext ⟨i,v⟩
  by_cases hi : i = m
  · subst i
    simp [aux_coupon_pairs_mem, aux_couponExtend, or_comm, eq_comm]
  · simp [aux_coupon_pairs_mem, aux_couponExtend, Function.update_of_ne hi, hi]

def aux_couponReceiverProfile {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) : Profile n :=
  ⟨fun _ => Equiv.refl _, Q⟩

def aux_couponActive {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ)
    (q : Fin n → List (Fin n)) (m : Fin n) : Prop :=
  (q m).length < ℓ m ∧ ∀ v, ¬aux_daHeld (aux_couponReceiverProfile Q) (aux_couponPairs q) m v

noncomputable def aux_couponPick {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ)
    (q : Fin n → List (Fin n)) : Option (Fin n) := by
  classical
  exact if h : ∃ m, aux_couponActive Q ℓ q m then some h.choose else none

lemma aux_coupon_pick_some {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ)
    (q : Fin n → List (Fin n)) (m : Fin n) (h : aux_couponPick Q ℓ q = some m) :
    aux_couponActive Q ℓ q m := by
  unfold aux_couponPick at h
  split at h
  · rename_i he
    exact (Option.some.inj h) ▸ he.choose_spec
  · contradiction

lemma aux_coupon_pick_none {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ)
    (q : Fin n → List (Fin n)) (h : aux_couponPick Q ℓ q = none) :
    ∀ m, ¬aux_couponActive Q ℓ q m := by
  unfold aux_couponPick at h
  split at h
  · contradiction
  · rename_i he
    exact fun m hm => he ⟨m,hm⟩

def aux_couponAvoids {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ) (w : Fin n)
    (R : Fin n → List (Fin n)) : ℕ → (Fin n → List (Fin n)) → Prop
  | 0, _ => True
  | k+1, q =>
    match aux_couponPick Q ℓ q with
    | none => False
    | some m => ∃ j, j ≠ w ∧ (R m)[(q m).length]? = some j ∧
      aux_couponAvoids Q ℓ w R k (aux_couponExtend q m j)

lemma aux_coupon_avoid_rec_bound {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ) (w : Fin n)
    {H : Set (Fin n → Fin n → ℝ)} (hH : MeasurableSet H) (k : ℕ)
    (q : Fin n → List (Fin n)) (hw : ∀ i, w ∉ q i) :
    (aux_rawMarketLaw n p).real (aux_couponCylinder ℓ q H ∩
      {z | aux_couponAvoids Q ℓ w (aux_couponRows z) k q}) ≤
        (1-1/(n : ℝ))^k * (aux_rawMarketLaw n p).real (aux_couponCylinder ℓ q H) := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let μ := aux_rawMarketLaw n p
  have : IsProbabilityMeasure μ := by unfold μ aux_rawMarketLaw; infer_instance
  let r : ℝ := 1-1/(n : ℝ)
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hn))
  induction k generalizing q with
  | zero => simp [aux_couponAvoids]
  | succ k ih =>
    cases hm : aux_couponPick Q ℓ q with
    | none =>
      simp only [aux_couponAvoids, hm, Set.ofPred_false, Set.inter_empty, measureReal_empty]
      exact mul_nonneg (pow_nonneg hr _) measureReal_nonneg
    | some m =>
      let D j := aux_couponCylinder ℓ (aux_couponExtend q m j) H
      let V j := {z | aux_couponAvoids Q ℓ w (aux_couponRows z) k (aux_couponExtend q m j)}
      have he : aux_couponCylinder ℓ q H ∩ {z | aux_couponAvoids Q ℓ w (aux_couponRows z) (k+1) q} =
          ⋃ j ∈ Finset.univ.erase w, D j ∩ V j := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, aux_couponAvoids, hm,
          Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, D, V,
          aux_coupon_cylinder_extend]
        aesop
      rw [he]
      change μ.real _ ≤ r^(k+1) * μ.real (aux_couponCylinder ℓ q H)
      calc
        _ ≤ ∑ j ∈ Finset.univ.erase w, μ.real (D j ∩ V j) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ j ∈ Finset.univ.erase w, r^k * μ.real (D j) := by
          refine Finset.sum_le_sum fun j hj => ih (aux_couponExtend q m j) (fun i => ?_)
          by_cases hi : i = m
          · subst i
            simp [aux_couponExtend, hw m, (Finset.ne_of_mem_erase hj).symm]
          · simpa [aux_couponExtend, Function.update_of_ne hi] using hw i
        _ ≤ _ := by
          rw [← Finset.mul_sum, pow_succ, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (aux_coupon_cylinder_avoid_bound hn p ℓ q hH m w (aux_coupon_pick_some Q ℓ q m hm).1 (hw m))
            (pow_nonneg hr _)

lemma aux_coupon_allowed_sorted {n : ℕ} (P : Profile n) (A : Admissibility n) (m : Fin n) :
    (aux_marketAllowed P A m).Pairwise (fun u v => P.manRank m u < P.manRank m v) := by
  unfold aux_marketAllowed aux_sortedAllowed
  apply List.Pairwise.filter
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

lemma aux_coupon_consistent_step {n : ℕ} (P : Profile n) (A : Admissibility n)
    (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (hl : ∀ i, (aux_marketAllowed P A i).length = ℓ i)
    (hq : ∀ i, (aux_marketAllowed P A i).take (q i).length = q i)
    (m : Fin n) (hm : aux_couponActive P.womanRank ℓ q m) :
    ∃ j, (aux_marketAllowed P A m)[(q m).length]? = some j ∧ j ∉ q m ∧
      (∀ i, (aux_marketAllowed P A i).take (aux_couponExtend q m j i).length =
        aux_couponExtend q m j i) ∧
      aux_daStep P A (aux_couponPairs q) (aux_couponPairs (aux_couponExtend q m j)) := by
  let l := aux_marketAllowed P A m
  let k := (q m).length
  have hk : k < l.length := (hl m).symm ▸ hm.1
  let j := l[k]
  have hj : l[k]? = some j := List.getElem?_eq_getElem hk
  have hqj : j ∉ q m := aux_coupon_next_fresh (aux_sorted_allowed_nodup _ _) (hq m) hj
  refine ⟨j,hj,hqj,fun i => ?_,m,j,⟨hm.2,?_,?_,?_⟩,aux_coupon_extend_pairs q m j⟩
  · by_cases hi : i = m
    · subst i
      simpa only [aux_couponExtend, Function.update_self, List.length_append, List.length_singleton] using
        (aux_coupon_take_append_iff l (q m) j).mpr ⟨hq m,hj⟩
    · simpa [aux_couponExtend, Function.update_of_ne hi] using hq i
  · exact (aux_mem_sorted_allowed _ _ _).mp (List.mem_iff_getElem.mpr ⟨k,hk,rfl⟩)
  · exact fun h => hqj ((aux_coupon_pairs_mem q m j).mp h)
  · intro v hv hn
    have hv' : v ∈ l := (aux_mem_sorted_allowed _ _ _).mpr hv
    obtain ⟨i,hi,hir⟩ := List.mem_iff_getElem.mp hv'
    have hki : k ≤ i := by
      by_contra! hlt
      apply hn
      rw [aux_coupon_pairs_mem, ← hq m]
      have hz : i < (l.take k).length := by rw [List.length_take]; omega
      exact List.mem_iff_getElem.mpr ⟨i,hz,by simpa using hir⟩
    rcases hki.eq_or_lt with he | hlt
    · subst i
      exact hir ▸ le_rfl
    · exact (hir ▸ (List.pairwise_iff_getElem.mp (aux_coupon_allowed_sorted P A m) _ _ hk hi hlt)).le

lemma aux_coupon_inactive_terminal {n : ℕ} (P : Profile n) (A : Admissibility n)
    (ℓ : Fin n → ℕ) (q : Fin n → List (Fin n))
    (hl : ∀ i, (aux_marketAllowed P A i).length = ℓ i)
    (hq : ∀ i, (aux_marketAllowed P A i).take (q i).length = q i)
    (hm : aux_couponPick P.womanRank ℓ q = none) :
    ∀ t, ¬aux_daStep P A (aux_couponPairs q) t := by
  rintro t ⟨m,j,hj,_⟩
  apply aux_coupon_pick_none _ _ _ hm m
  refine ⟨?_,hj.1⟩
  by_contra! hle
  have hq' : q m = aux_marketAllowed P A m := (hq m).symm.trans
    (List.take_of_length_le (by rwa [hl m]))
  exact hj.2.2.1 ((aux_coupon_pairs_mem q m j).mpr
    (hq'.symm ▸ (aux_mem_sorted_allowed _ _ _).mpr hj.2.1))

lemma aux_coupon_truncated_run {n : ℕ} (P : Profile n) (A : Admissibility n)
    (ℓ : Fin n → ℕ) (L : ℕ) (q : Fin n → List (Fin n))
    (hl : ∀ i, (aux_marketAllowed P A i).length = ℓ i)
    (hq : ∀ i, (aux_marketAllowed P A i).take (q i).length = q i)
    (hs : aux_daReachable P A (aux_couponPairs q)) :
    ∃ q' : Fin n → List (Fin n), aux_daReachable P A (aux_couponPairs q') ∧
      (aux_couponPairs q) ⊆ (aux_couponPairs q') ∧
      (aux_couponPairs q').card ≤ (aux_couponPairs q).card + L ∧
      ((∀ t, ¬aux_daStep P A (aux_couponPairs q') t) ∨
        ∀ w, (∀ m, w ∉ q' m) → aux_couponAvoids P.womanRank ℓ w (aux_marketAllowed P A) L q) := by
  induction L generalizing q with
  | zero => exact ⟨q,hs,Finset.Subset.refl _,by simp,Or.inr (fun _ _ => trivial)⟩
  | succ L ih =>
    cases hm : aux_couponPick P.womanRank ℓ q with
    | none => exact ⟨q,hs,Finset.Subset.refl _,by omega,
        Or.inl (aux_coupon_inactive_terminal P A ℓ q hl hq hm)⟩
    | some m =>
      obtain ⟨j,hj,hfresh,hq',hstep⟩ := aux_coupon_consistent_step P A ℓ q hl hq m
        (aux_coupon_pick_some _ _ _ m hm)
      let u := aux_couponExtend q m j
      have hsub : aux_couponPairs q ⊆ aux_couponPairs u := by
        rw [aux_coupon_extend_pairs]
        exact Finset.subset_insert _ _
      have hc : (aux_couponPairs u).card = (aux_couponPairs q).card+1 := by
        rw [aux_coupon_extend_pairs, Finset.card_insert_of_notMem
          (fun h => hfresh ((aux_coupon_pairs_mem q m j).mp h))]
      obtain ⟨q',hs',hqsub,hct,hend⟩ := ih u hq' (hs.tail hstep)
      refine ⟨q',hs',hsub.trans hqsub,by omega, hend.imp id (fun hv w hw => ?_)⟩
      have hmem : (m,j) ∈ aux_couponPairs q' := hqsub (by rw [aux_coupon_extend_pairs]; exact Finset.mem_insert_self _ _)
      have hne : j ≠ w := fun h => hw m (h ▸ (aux_coupon_pairs_mem q' m j).mp hmem)
      simpa only [aux_couponAvoids, hm] using (show ∃ x, x ≠ w ∧
        (aux_marketAllowed P A m)[(q m).length]? = some x ∧
        aux_couponAvoids P.womanRank ℓ w (aux_marketAllowed P A) L (aux_couponExtend q m x)
        from ⟨j,hne,hj,hv w hw⟩)

def aux_couponTerminalBad {n : ℕ} (L : ℕ) : Set (Profile n × Admissibility n) :=
  {ω | ¬ ∃ s, aux_daReachable ω.1 ω.2 s ∧ (∀ t, ¬aux_daStep ω.1 ω.2 s t) ∧ s.card ≤ L}

lemma aux_coupon_terminal_bad_avoids {n : ℕ} (P : Profile n) (A : Admissibility n)
    (ℓ : Fin n → ℕ) (hl : ∀ i, (aux_marketAllowed P A i).length = ℓ i) (L : ℕ)
    (hb : (P,A) ∈ aux_couponTerminalBad L) :
    ∃ w, aux_couponAvoids P.womanRank ℓ w (aux_marketAllowed P A) L (fun _ => []) := by
  classical
  let q : Fin n → List (Fin n) := fun _ => []
  have hq : aux_couponPairs q = ∅ := by ext ⟨m,w⟩; simp [aux_coupon_pairs_mem,q]
  have hs : aux_daReachable P A (aux_couponPairs q) := hq.symm ▸ Relation.ReflTransGen.refl
  obtain ⟨q',hs',_,hc,hend⟩ := aux_coupon_truncated_run P A ℓ L q hl (by simp [q]) hs
  have hc' : (aux_couponPairs q').card ≤ L := by simpa [hq] using hc
  have hnt : ¬∀ t, ¬aux_daStep P A (aux_couponPairs q') t := fun ht => hb ⟨_,hs',ht,hc'⟩
  have hw : ∃ w : Fin n, ∀ m, w ∉ q' m := by
    by_contra! hno
    apply hnt
    apply aux_da_all_recipients_terminal hs'
    ext w
    obtain ⟨m,hm⟩ := hno w
    simpa only [Finset.mem_univ, iff_true] using
      (Finset.mem_image_of_mem Prod.snd ((aux_coupon_pairs_mem q' m w).mpr hm) :
        w ∈ (aux_couponPairs q').image Prod.snd)
  obtain ⟨w,hw⟩ := hw
  exact ⟨w,(hend.resolve_left hnt) w hw⟩

def aux_couponReceiverCondition {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) :
    Set (Fin n → Fin n → ℝ) :=
  {y | ∀ w, (Tuple.sort (y w)).symm = Q w}

lemma aux_coupon_receiver_condition_measurable {n : ℕ} (Q : Fin n → Equiv.Perm (Fin n)) :
    MeasurableSet (aux_couponReceiverCondition Q) := by
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  rw [show aux_couponReceiverCondition Q = ⋂ w : Fin n,
    (fun y => Tuple.sort (y w)) ⁻¹' {(Q w).symm} by
      ext y
      simp only [aux_couponReceiverCondition, Set.mem_ofPred_eq, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff]
      apply forall_congr'
      intro w
      exact ⟨fun h => by rw [← h, Equiv.symm_symm],
        fun h => by rw [h, Equiv.symm_symm]⟩]
  exact MeasurableSet.iInter fun w => ((aux_sort_measurable n).comp (measurable_pi_apply w)) (by trivial)

lemma aux_coupon_raw_bad_cylinder {n : ℕ} (hn : 0 < n) (p : unitInterval) (L : ℕ)
    (Q : Fin n → Equiv.Perm (Fin n)) (ℓ : Fin n → ℕ) :
    let μ := aux_rawMarketLaw n p
    let C := aux_couponCylinder ℓ (fun _ => []) (aux_couponReceiverCondition Q)
    μ.real (C ∩ aux_marketFromEdgeScores ⁻¹' aux_couponTerminalBad L) ≤
      ((n : ℝ)*(1-1/(n : ℝ))^L)*μ.real C := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let μ := aux_rawMarketLaw n p
  have : IsProbabilityMeasure μ := by unfold μ aux_rawMarketLaw; infer_instance
  let H := aux_couponReceiverCondition Q
  let C := aux_couponCylinder ℓ (fun _ => []) H
  let U (w : Fin n) := C ∩ {z | aux_couponAvoids Q ℓ w (aux_couponRows z) L (fun _ => [])}
  have hsub : C ∩ aux_marketFromEdgeScores ⁻¹' aux_couponTerminalBad L ⊆ ⋃ w, U w := by
    rintro z ⟨hz,hbad⟩
    let ω := aux_marketFromEdgeScores z
    have hR (i : Fin n) : aux_marketAllowed ω.1 ω.2 i = aux_couponRows z i :=
      aux_market_allowed_from_scores z i
    have hQ : ω.1.womanRank = Q := funext hz.2
    obtain ⟨w,hw⟩ := aux_coupon_terminal_bad_avoids ω.1 ω.2 ℓ
      (fun i => (hR i).symm ▸ (hz.1 i).1) L hbad
    rw [hQ, show aux_marketAllowed ω.1 ω.2 = aux_couponRows z from funext hR] at hw
    exact Set.mem_iUnion.mpr ⟨w,hz,hw⟩
  change μ.real (C ∩ aux_marketFromEdgeScores ⁻¹' aux_couponTerminalBad L) ≤
    ((n : ℝ)*(1-1/(n : ℝ))^L)*μ.real C
  calc
    _ ≤ ∑ w : Fin n, μ.real (U w) := (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _w : Fin n, (1-1/(n : ℝ))^L * μ.real C := Finset.sum_le_sum fun w _ =>
      aux_coupon_avoid_rec_bound hn p Q ℓ w (aux_coupon_receiver_condition_measurable Q) L _ (by simp)
    _ = _ := by simp [mul_assoc]

abbrev aux_CouponCell (n : ℕ) := (Fin n → Equiv.Perm (Fin n)) × (Fin n → Fin (n+1))

def aux_couponCellSet {n : ℕ} (u : aux_CouponCell n) : Set (aux_rawMarketSample n) :=
  aux_couponCylinder (fun i => (u.2 i).val) (fun _ => []) (aux_couponReceiverCondition u.1)

lemma aux_coupon_cell_partition (n : ℕ) :
    (⋃ u : aux_CouponCell n, aux_couponCellSet u) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  let ω := aux_marketFromEdgeScores z
  have hr (i : Fin n) : (aux_couponRows z i).length ≤ n := by
    let l := aux_couponRows z i
    have h : l.Nodup := aux_sorted_allowed_nodup _ _
    rw [← List.toFinset_card_of_nodup h]
    simpa using Finset.card_le_univ l.toFinset
  let u : aux_CouponCell n := (ω.1.womanRank, fun i => ⟨(aux_couponRows z i).length, by have := hr i; omega⟩)
  exact Set.mem_iUnion.mpr ⟨u,fun i => ⟨rfl,by simp⟩,fun _ => rfl⟩

lemma aux_coupon_cells_disjoint (n : ℕ) :
    Pairwise (fun a b : aux_CouponCell n => Disjoint (aux_couponCellSet a) (aux_couponCellSet b)) := by
  intro a b h
  rw [Set.disjoint_left]
  intro z ha hb
  apply h
  apply Prod.ext
  · exact funext fun w => (ha.2 w).symm.trans (hb.2 w)
  · exact funext fun i => Fin.ext ((ha.1 i).1.symm.trans (hb.1 i).1)

lemma aux_coupon_market_bad_bound {n : ℕ} (hn : 0 < n) (p : unitInterval) (L : ℕ) :
    marketLaw n p (aux_couponTerminalBad L) ≤
      ENNReal.ofReal ((n : ℝ)*Real.exp (-(L : ℝ)/n)) := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let μ := aux_rawMarketLaw n p
  have : IsProbabilityMeasure μ := by unfold μ aux_rawMarketLaw; infer_instance
  let D := aux_marketFromEdgeScores ⁻¹' (aux_couponTerminalBad (n := n) L)
  let C := @aux_couponCellSet n
  have hp : ∑ u : aux_CouponCell n, μ.real (C u) = 1 := by
    rw [← measureReal_iUnion_fintype (μ := μ) (aux_coupon_cells_disjoint n)
      (fun u => aux_coupon_cylinder_measurable _ _ (aux_coupon_receiver_condition_measurable u.1))
      (fun _ => measure_ne_top _ _), aux_coupon_cell_partition, probReal_univ]
  have hcover : D ⊆ ⋃ u : aux_CouponCell n, C u ∩ D := by
    intro z hz
    have he : z ∈ ⋃ u : aux_CouponCell n, C u := by rw [aux_coupon_cell_partition]; trivial
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp he
    exact Set.mem_iUnion.mpr ⟨u,hu,hz⟩
  have hr : μ.real D ≤ (n : ℝ)*Real.exp (-(L : ℝ)/n) := calc
    _ ≤ ∑ u : aux_CouponCell n, μ.real (C u ∩ D) :=
      (measureReal_mono hcover).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ u : aux_CouponCell n, ((n : ℝ)*(1-1/(n : ℝ))^L)*μ.real (C u) :=
      Finset.sum_le_sum fun u _ => aux_coupon_raw_bad_cylinder hn p L u.1 (fun i => (u.2 i).val)
    _ = (n : ℝ)*(1-1/(n : ℝ))^L := by rw [← Finset.mul_sum, hp, mul_one]
    _ ≤ _ := by
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have h₀ : (0 : ℝ) ≤ 1-1/(n : ℝ) :=
        sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast hn))
      have h₁ : (1-1/(n : ℝ)) ≤ Real.exp (-1/(n : ℝ)) := by
        simpa [sub_eq_add_neg, add_comm, neg_div] using Real.add_one_le_exp (-1/(n : ℝ))
      apply mul_le_mul_of_nonneg_left _ hn'.le
      simpa only [← Real.exp_nat_mul, show (L : ℝ)*(-1/(n : ℝ)) = -(L : ℝ)/n by ring] using
        pow_le_pow_left₀ h₀ h₁ L
  rw [← (aux_market_from_edge_scores_law n p).measure_preimage
    (MeasurableSet.of_discrete : MeasurableSet (aux_couponTerminalBad (n := n) L)).nullMeasurableSet]
  exact (ENNReal.ofReal_toReal (measure_ne_top μ D)).symm.le.trans (ENNReal.ofReal_le_ofReal hr)

def aux_couponFlipMarket {n : ℕ} (ω : Profile n × Admissibility n) : Profile n × Admissibility n :=
  (aux_flipProfile ω.1, aux_flipAdmissibility ω.2)

def aux_couponFlipRaw {n : ℕ} (z : aux_rawMarketSample n) : aux_rawMarketSample n :=
  fun e => ((z e.swap).1,(z e.swap).2.swap)

lemma aux_coupon_flip_raw_law (n : ℕ) (p : unitInterval) :
    MeasurePreserving (@aux_couponFlipRaw n) (aux_rawMarketLaw n p) (aux_rawMarketLaw n p) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let I := Fin n × Fin n
  let f (z : Bool × ℝ × ℝ) := (z.1,z.2.swap)
  have hf : MeasurePreserving f (aux_edgeLaw p) (aux_edgeLaw p) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap)
  have h := measurePreserving_pi (ι := I) (fun _ => aux_edgeLaw p) (fun _ => aux_edgeLaw p) (fun _ => hf)
  let g (z : aux_rawMarketSample n) : aux_rawMarketSample n := fun e => z e.swap
  have hg : MeasurePreserving g (aux_rawMarketLaw n p) (aux_rawMarketLaw n p) := by
    refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _, ?_⟩
    simpa only [Measure.infinitePi_eq_pi, aux_rawMarketLaw, g, I] using
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : I => aux_edgeLaw p) Prod.swap_injective)
  exact h.comp hg

lemma aux_coupon_flip_raw_market {n : ℕ} (z : aux_rawMarketSample n) :
    aux_marketFromEdgeScores (aux_couponFlipRaw z) = aux_couponFlipMarket (aux_marketFromEdgeScores z) := by
  rfl

lemma aux_coupon_flip_market_mass {n : ℕ} (p : unitInterval) (S : Set (Profile n × Admissibility n)) :
    marketLaw n p (aux_couponFlipMarket ⁻¹' S) = marketLaw n p S := by
  have hm := aux_market_from_edge_scores_law n p
  rw [← hm.measure_preimage (MeasurableSet.of_discrete (s := aux_couponFlipMarket ⁻¹' S)).nullMeasurableSet,
    ← hm.measure_preimage (MeasurableSet.of_discrete (s := S)).nullMeasurableSet]
  have he : aux_marketFromEdgeScores ⁻¹' (aux_couponFlipMarket ⁻¹' S) =
      aux_couponFlipRaw ⁻¹' (aux_marketFromEdgeScores ⁻¹' S) := by
    ext z
    simp [aux_coupon_flip_raw_market]
  rw [he]
  exact (aux_coupon_flip_raw_law n p).measure_preimage (hm.measurable MeasurableSet.of_discrete).nullMeasurableSet

lemma aux_coupon_endpoints_bad_cover {n : ℕ} (hn : 0 < n) (ζ : ℝ) (hζ : 0 < ζ) :
    {ω : Profile n × Admissibility n |
      (∀ M : PartialMatching n, IsPartialStable ω.1 ω.2 M → M.pairs.card = n) ∧
      ¬ aux_upperEndpointsAvailable ω ζ} ⊆
    aux_couponTerminalBad ⌊(1+ζ)*(n : ℝ)*Real.log n⌋₊ ∪
      aux_couponFlipMarket ⁻¹' aux_couponTerminalBad ⌊(1+ζ)*(n : ℝ)*Real.log n⌋₊ := by
  intro ω hω
  by_contra hbad
  let L := ⌊(1+ζ)*(n : ℝ)*Real.log n⌋₊
  have h₁ : ω ∉ aux_couponTerminalBad L := fun h => hbad (Or.inl h)
  have h₂ : aux_couponFlipMarket ω ∉ aux_couponTerminalBad L := fun h => hbad (Or.inr h)
  have h₁' : ¬ ¬ ∃ s, aux_daReachable ω.1 ω.2 s ∧
      (∀ t, ¬aux_daStep ω.1 ω.2 s t) ∧ s.card ≤ L := h₁
  let ω' := aux_couponFlipMarket ω
  have h₂' : ¬ ¬ ∃ s, aux_daReachable ω'.1 ω'.2 s ∧
      (∀ t, ¬aux_daStep ω'.1 ω'.2 s t) ∧ s.card ≤ L := h₂
  obtain ⟨s,hs,ht,hsL⟩ := not_not.mp h₁'
  obtain ⟨u,hu,hv,huL⟩ := not_not.mp h₂' 
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hL : (L : ℝ) ≤ (1+ζ)*(n : ℝ)*Real.log n := Nat.floor_le (by positivity)
  exact hω.2 (aux_upper_endpoints_from_da ω ζ hω.1 hs ht hu hv
    ((Nat.cast_le.mpr hsL).trans hL) ((Nat.cast_le.mpr huL).trans hL))

lemma aux_da_coupon : aux_couponEndpointLimit := by
  intro ns hns p ζ hζ
  have hl := aux_coupon_floor_limit hns hζ
  have hh := hl.add hl
  simp only [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 1] with i hn
  refine ((measure_mono (aux_coupon_endpoints_bad_cover (by omega) ζ hζ)).trans
    (measure_union_le _ _)).trans ?_
  rw [aux_coupon_flip_market_mass]
  have hb := aux_coupon_market_bad_bound (by omega : 0 < ns i) (p i)
    ⌊(1+ζ)*(ns i : ℝ)*Real.log (ns i)⌋₊
  exact add_le_add hb hb


noncomputable def aux_husbandQ {n : ℕ} (p : unitInterval) (ω : Profile n × Admissibility n)
    (M : PartialMatching n) : ℝ :=
  (totalHusbandRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p : ℝ)*(n : ℝ)^3)

lemma aux_rotation_crossing {α : Type*} {R : α → α → Prop} (ok : α → Prop) (q : α → ℝ)
    (a t : ℝ) (ht : t ≤ 2) {M N : α}
    (hchain : Relation.ReflTransGen R M N)
    (hstep : ∀ {U V}, R U V → ok V ∧ (q U ≤ 2 → q V - q U ≤ a))
    (hM : q M < t) (hN : t ≤ q N) :
    ∃ V, ok V ∧ t ≤ q V ∧ q V ≤ t + a := by
  induction hchain with
  | refl => exact (not_lt_of_ge hN hM).elim
  | @tail U V hMU hUV ih =>
    by_cases hU : t ≤ q U
    · exact ih hU
    · have hu : q U < t := lt_of_not_ge hU
      have hh := hstep hUV
      exact ⟨V,hh.1,hN, by linarith [hh.2 (hu.le.trans ht)]⟩

lemma aux_upper_interpolation_error {q r t η a : ℝ} (ht : 2/3 ≤ t)
    (hq : t ≤ q) (hQa : q ≤ t+a) (hp : |q*r-1| ≤ η) :
    |r-t⁻¹| ≤ (3/2)*η+(9/4)*a := by
  have ht' : 0 < t := (by norm_num : (0:ℝ) < 2/3).trans_le ht
  have hq' : 0 < q := ht'.trans_le hq
  have hqinv : q⁻¹ ≤ 3/2 := by rw [← one_div]; exact (div_le_iff₀ hq').2 (by linarith)
  have htinv : t⁻¹ ≤ 3/2 := by rw [← one_div]; exact (div_le_iff₀ ht').2 (by linarith)
  have hinv : (q*t)⁻¹ ≤ 9/4 := by
    rw [mul_inv]
    calc
      _ ≤ (3/2 : ℝ)*(3/2) := mul_le_mul hqinv htinv (inv_nonneg.mpr ht'.le) (by norm_num)
      _ = _ := by norm_num
  have he : r-t⁻¹ = (q*r-1)*q⁻¹+(t-q)*(q*t)⁻¹ := by field_simp; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hq'),
    abs_of_pos (inv_pos.mpr (mul_pos hq' ht')), abs_of_nonpos (sub_nonpos.mpr hq)]
  exact add_le_add (by
    have hh := mul_le_mul hp hqinv (inv_nonneg.mpr hq'.le) ((abs_nonneg _).trans hp)
    simpa [mul_comm] using hh) (by
      have hh := mul_le_mul (show -(t-q) ≤ a by linarith) hinv
        (inv_nonneg.mpr (mul_pos hq' ht').le) (by linarith)
      simpa [mul_comm] using hh)

lemma aux_upper_event_of_rotation_chain {n : ℕ} (hn : 0 < n) (p : unitInterval) (hp : 0 < (p : ℝ))
    (ω : Profile n × Admissibility n) {ε η a : ℝ} (hη : η ≤ ε)
    (ha : a ≤ ε) (hclose : (3/2)*η+(9/4)*a ≤ ε)
    (hprod : ∀ M : PartialMatching n, IsPartialStable ω.1 ω.2 M →
      |aux_wifeQ p ω M * aux_husbandQ p ω M - 1| ≤ η)
    (hjump : ∀ M N : Matching n, IsPartialStable ω.1 ω.2 M.toPartialMatching →
      aux_wifeQ p ω M.toPartialMatching ≤ 2 → aux_rotationStep ω.1 ω.2 M N →
      aux_wifeQ p ω N.toPartialMatching - aux_wifeQ p ω M.toPartialMatching ≤ a)
    {M N : Matching n} (hM : aux_wifeQ p ω M.toPartialMatching < 2/3)
    (hN : 3/2 < aux_wifeQ p ω N.toPartialMatching)
    (hchain : Relation.ReflTransGen
      (fun M N => IsPartialStable ω.1 ω.2 M.toPartialMatching ∧
        IsPartialStable ω.1 ω.2 N.toPartialMatching ∧ aux_rotationStep ω.1 ω.2 M N) M N) :
    ω ∈ hyperbolaEvent n p ε := by
  refine ⟨hn,hp,fun U hU => (hprod U hU).trans hη,?_⟩
  intro t ht
  let q (U : Matching n) := aux_wifeQ p ω U.toPartialMatching
  obtain ⟨V,hV,htV,hVt⟩ := aux_rotation_crossing (fun U =>
    IsPartialStable ω.1 ω.2 U.toPartialMatching) q a t (ht.2.trans (by norm_num))
    hchain (fun {U W} hUW => ⟨hUW.2.1,fun hq => hjump U W hUW.1 hq hUW.2.2⟩)
    (hM.trans_le ht.1) (ht.2.trans hN.le)
  refine ⟨V.toPartialMatching,hV, max_le ?_ ?_⟩
  · change |q V - t| ≤ ε
    rw [abs_of_nonneg (sub_nonneg.mpr htV)]
    linarith
  · exact (aux_upper_interpolation_error ht.1 htV hVt (hprod _ hV)).trans hclose

def aux_upperProductBad {n : ℕ} (p : unitInterval) (η : ℝ) : Set (Profile n × Admissibility n) :=
  {ω | ∃ M : PartialMatching n, IsPartialStable ω.1 ω.2 M ∧
    η < |aux_wifeQ p ω M * aux_husbandQ p ω M - 1|}

lemma aux_upper_market_product_tail {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ i in atTop, (9/4 : ℝ)*(1+δ)*(Real.log (ns i))^2 ≤ (p i : ℝ)*(ns i : ℝ))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i => marketLaw (ns i) (p i) (aux_upperProductBad (p i) η)) atTop (𝓝 0) := by
  let a : ℝ := min (1/2) (η/8)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have hc := aux_dense_c_tendsto hns p hδ h
  have hbad₁ := aux_above_perfect hns p hδ h
  have hbad₂ := aux_above_rank_relative hns p hc ha
  have hb := hbad₁.add hbad₂
  simp only [add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 1, hc.eventually_ge_atTop (1 : ℝ)] with i hn hi
  let μ := aux_rawMarketLaw (ns i) (p i)
  let U := {ω : Profile (ns i) × Admissibility (ns i) |
    ∃ M : PartialMatching (ns i), IsPartialStable ω.1 ω.2 M ∧ M.pairs.card ≠ ns i}
  have hM := aux_market_from_edge_scores_law (ns i) (p i)
  have hU : MeasurableSet U := MeasurableSet.of_discrete
  have hp : 0 < (p i : ℝ) := (mul_pos_iff_of_pos_right (by exact_mod_cast hn : (0 : ℝ) < ns i)).mp
    (zero_lt_one.trans_le hi)
  rw [← hM.measure_preimage (MeasurableSet.of_discrete : MeasurableSet (aux_upperProductBad (p i) η)).nullMeasurableSet]
  let V := {z : aux_rawMarketSample (ns i) | ∃ M : PartialMatching (ns i),
    IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
    M.pairs.card = ns i ∧
      ¬ (0 < ∑ e ∈ M.pairs, (z e).2.1 ∧ 0 < ∑ e ∈ M.pairs, (z e).2.2 ∧
        |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
          ((p i : ℝ)*(ns i : ℝ)*∑ e ∈ M.pairs, (z e).2.1) - 1| ≤ a ∧
        |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
          ((p i : ℝ)*(ns i : ℝ)*∑ e ∈ M.pairs, (z e).2.2) - 1| ≤ a ∧
        |(p i : ℝ) * (∑ e ∈ M.pairs, (z e).2.1) * (∑ e ∈ M.pairs, (z e).2.2) / (ns i : ℝ) - 1| ≤ a)}
  refine (measure_mono (t := (aux_marketFromEdgeScores ⁻¹' U) ∪ V) ?_).trans
    ((measure_union_le _ _).trans_eq ?_)
  · rintro z ⟨M,hs,hbad⟩
    by_cases hcard : M.pairs.card = ns i
    · apply Or.inr
      refine ⟨M,hs,hcard,?_⟩
      rintro ⟨hX,hY,hW,hH,hXY⟩
      exact (not_lt_of_ge (aux_above_product hp (by exact_mod_cast hn) hX hY hW hH hXY)) hbad
    · exact Or.inl ⟨M,hs,hcard⟩
  · rw [hM.measure_preimage hU.nullMeasurableSet]
    rfl


lemma aux_rotation_chain_stable_edges {n : ℕ} {P : Profile n} {A : Admissibility n} {M N : Matching n}
    (hM : IsPartialStable P A M.toPartialMatching)
    (hchain : Relation.ReflTransGen
      (fun U V => aux_rotationStep P A U V ∧ IsPartialStable P A V.toPartialMatching ∧
        totalWifeRank P A U.toPartialMatching < totalWifeRank P A V.toPartialMatching) M N) :
    Relation.ReflTransGen (fun U V => IsPartialStable P A U.toPartialMatching ∧
      IsPartialStable P A V.toPartialMatching ∧ aux_rotationStep P A U V) M N := by
  suffices hs : IsPartialStable P A N.toPartialMatching ∧
      Relation.ReflTransGen (fun U V => IsPartialStable P A U.toPartialMatching ∧
        IsPartialStable P A V.toPartialMatching ∧ aux_rotationStep P A U V) M N from hs.2
  induction hchain with
  | refl => exact ⟨hM,.refl⟩
  | tail _ hUV ih => exact ⟨hUV.2.1,ih.2.tail ⟨ih.1,hUV.2.1,hUV.1⟩⟩

lemma aux_upper_good_event {n : ℕ} (hn : 1 < n) (p : unitInterval)
    (ω : Profile n × Admissibility n) {δ ζ b η a ε : ℝ} (hδ : 0 < δ) (hζ : 0 < ζ)
    (hb : b = 2*(1+ζ)/(3*Real.sqrt (1+δ))) (hb₀ : 0 < b) (hb₁ : b < 2/3)
    (hc : (9/4)*(1+δ)*(Real.log (n : ℝ))^2 ≤ (p : ℝ)*(n : ℝ))
    (hη₀ : 0 ≤ η) (hη₁ : η < 1-(3/2)*b) (hη : η ≤ ε) (ha : a ≤ ε)
    (herr : (3/2)*η+(9/4)*a ≤ ε)
    (hend : aux_upperEndpointsAvailable ω ζ)
    (hprod : ω ∉ aux_upperProductBad p η) (hjump : ω ∉ aux_rotationJumpBad p a) :
    ω ∈ hyperbolaEvent n p ε := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_pos hnR
  have hcpos : 0 < (p : ℝ)*(n : ℝ) := (by positivity : 0 <
    (9/4 : ℝ)*(1+δ)*(Real.log (n : ℝ))^2).trans_le hc
  have hp : 0 < (p : ℝ) := pos_of_mul_pos_left hcpos (Nat.cast_nonneg n)
  obtain ⟨M,N,hM,hN,hW,hH,hbest⟩ := hend
  have hprod' (U : PartialMatching n) (hU : IsPartialStable ω.1 ω.2 U) :
      |aux_wifeQ p ω U * aux_husbandQ p ω U - 1| ≤ η :=
    le_of_not_gt (fun h => hprod ⟨U,hU,h⟩)
  have hqdefs (U : PartialMatching n) :
      aux_wifeQ p ω U = (totalWifeRank ω.1 ω.2 U : ℝ)/(n*Real.sqrt ((p : ℝ)*n)) := by
    rw [aux_wifeQ,aux_market_rank_scale_eq]
  have hrdefs (U : PartialMatching n) :
      aux_husbandQ p ω U = (totalHusbandRank ω.1 ω.2 U : ℝ)/(n*Real.sqrt ((p : ℝ)*n)) := by
    rw [aux_husbandQ,aux_market_rank_scale_eq]
  have hbprod : |b⁻¹*b - 1| ≤ η := by rw [inv_mul_cancel₀ hb₀.ne', sub_self, abs_zero]; exact hη₀
  obtain ⟨hW',hH',_⟩ := aux_upper_endpoints hδ hζ hnR hc hb hb₀ hW hH hbprod hb₀ le_rfl hη₁
  have hqM : aux_wifeQ p ω M.toPartialMatching < 2/3 := by rw [hqdefs]; exact hW'.trans_lt hb₁
  have hrN : aux_husbandQ p ω N.toPartialMatching ≤ b := by rw [hrdefs]; exact hH'
  have hrpos : 0 < aux_husbandQ p ω N.toPartialMatching := by
    have hnon : 0 ≤ aux_husbandQ p ω N.toPartialMatching := by rw [hrdefs]; positivity
    by_contra hnot
    have he : aux_husbandQ p ω N.toPartialMatching = 0 := le_antisymm (le_of_not_gt hnot) hnon
    have hh := hprod' N.toPartialMatching hN
    rw [he,mul_zero,zero_sub,abs_neg,abs_one] at hh
    linarith
  have hqN := (aux_upper_endpoints hδ hζ hnR hc hb hb₀ hW hH
    (hprod' _ hN) hrpos hrN hη₁).2.2
  exact aux_upper_event_of_rotation_chain (by omega) p hp ω hη ha herr hprod'
    (fun U V hU hq hrot => le_of_not_gt fun h => hjump ⟨U,V,hU,hq,hrot,h⟩)
    hqM hqN (aux_rotation_chain_stable_edges hM (aux_rotation_chain hN hbest M hM))

lemma aux_upper_sequence_of (hCoupon : aux_couponEndpointLimit) (hJump : aux_rotationJumpLimit) :
    aux_UpperSeq := by
  intro δ hδ ε hε ns hns p hc
  obtain ⟨ζ,b,hζ,hb₀,hb₁,hb⟩ := aux_upper_endpoint_constants hδ
  let η := min (ε/8) ((1-(3/2)*b)/2)
  let a := ε/8
  have hη₀ : 0 < η := lt_min (by positivity) (by linarith)
  have hη₁ : η < 1-(3/2)*b := (min_le_right _ _).trans_lt (by linarith)
  have hη : η ≤ ε := (min_le_left _ _).trans (by linarith)
  have ha₀ : 0 < a := by positivity
  have ha : a ≤ ε := by dsimp [a]; linarith
  have herr : (3/2)*η+(9/4)*a ≤ ε := by
    dsimp [a]
    linarith [min_le_left (ε/8) ((1-(3/2)*b)/2)]
  let A i := aux_upperProductBad (n := ns i) (p i) η
  let B i := aux_rotationJumpBad (n := ns i) (p i) a
  let C i := {ω : Profile (ns i) × Admissibility (ns i) |
    ∃ M : PartialMatching (ns i), IsPartialStable ω.1 ω.2 M ∧ M.pairs.card ≠ ns i}
  let D i := {ω : Profile (ns i) × Admissibility (ns i) |
    (∀ M : PartialMatching (ns i), IsPartialStable ω.1 ω.2 M → M.pairs.card = ns i) ∧
      ¬ aux_upperEndpointsAvailable ω ζ}
  have hA := aux_upper_market_product_tail hns p hδ hc hη₀
  have hB := hJump hns p δ hδ hc a ha₀
  have hC := aux_above_perfect hns p hδ hc
  have hD := hCoupon hns p ζ hζ
  have htotal : Tendsto (fun i =>
      (marketLaw (ns i) (p i) (A i) + marketLaw (ns i) (p i) (B i)) +
      (marketLaw (ns i) (p i) (C i) + marketLaw (ns i) (p i) (D i))) atTop (𝓝 0) := by
    simpa only [add_zero] using (hA.add hB).add (hC.add hD)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htotal
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hc,hns.eventually_ge_atTop 2] with i hci hni
  refine (measure_mono (t := (A i ∪ B i) ∪ (C i ∪ D i)) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _)))
  intro ω hω
  by_contra hz
  have hpA : ω ∉ A i := fun hh => hz (Or.inl (Or.inl hh))
  have hpB : ω ∉ B i := fun hh => hz (Or.inl (Or.inr hh))
  have hpC : ω ∉ C i := fun hh => hz (Or.inr (Or.inl hh))
  have hpD : ω ∉ D i := fun hh => hz (Or.inr (Or.inr hh))
  have hcomp (M : PartialMatching (ns i)) (hM : IsPartialStable ω.1 ω.2 M) :
      M.pairs.card = ns i := by
    by_contra hnot
    exact hpC ⟨M,hM,hnot⟩
  have hend : aux_upperEndpointsAvailable ω ζ := by
    by_contra hnot
    exact hpD ⟨hcomp,hnot⟩
  exact hω (aux_upper_good_event (by omega) (p i) ω hδ hζ hb hb₀ hb₁ hci hη₀.le
    hη₁ hη ha herr hend hpA hpB)


lemma aux_upper_sequence : aux_UpperSeq :=
  aux_upper_sequence_of aux_da_coupon aux_rotation_jump


/- The sparse market limit and the threshold theorem. -/

noncomputable def aux_poissonMarkedForest (c : NNReal) :
    Measure (Bool × List ℕ → ℝ × ℝ × ℕ) :=
  Measure.infinitePi fun _ => aux_poissonNodeLaw c


lemma aux_poisson_marked_forest_law (c : NNReal) :
    MeasurePreserving (MeasurableEquiv.curry Bool (List ℕ) (ℝ × ℝ × ℕ))
      (aux_poissonMarkedForest c) (Measure.pi fun _ : Bool => aux_poissonMarkedTree c) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonNodeLaw c) := by unfold aux_poissonNodeLaw; infer_instance
  refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
  simpa only [aux_poissonMarkedForest, aux_poissonMarkedTree, Measure.infinitePi_eq_pi (ι := Bool)]
    using Measure.infinitePi_map_curry (fun (_ : Bool) (_ : List ℕ) => aux_poissonNodeLaw c)


lemma aux_bfs_finite_shape_truncation_error {Ω τ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : Finset τ) (H : τ → Set Ω) (Q : Set Ω)
    (hQ : MeasurableSet Q) (hH : ∀ j ∈ T, MeasurableSet (H j))
    (hd : (↑T : Set τ).PairwiseDisjoint H) :
    |μ.real Q - ∑ j ∈ T, μ.real (H j ∩ Q)| ≤ μ.real (⋃ j ∈ T, H j)ᶜ := by
  let U := ⋃ j ∈ T, H j
  have hdis : (↑T : Set τ).PairwiseDisjoint (fun j => H j ∩ Q) :=
    fun j hj l hl hne => (hd hj hl hne).mono Set.inter_subset_left Set.inter_subset_left
  have hs : (⋃ j ∈ T, H j ∩ Q) = U ∩ Q := by
    ext z
    simp only [U, Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨j,hj,hjz,hz⟩ => ⟨⟨j,hj,hjz⟩,hz⟩, fun ⟨⟨j,hj,hjz⟩,hz⟩ => ⟨j,hj,hjz,hz⟩⟩
  rw [← measureReal_biUnion_finset hdis (fun j hj => (hH j hj).inter hQ), hs,
    abs_of_nonneg (sub_nonneg.mpr (measureReal_mono Set.inter_subset_right))]
  have hsub : Q ⊆ (U ∩ Q) ∪ Uᶜ := fun z hz => by
    by_cases h : z ∈ U
    · exact Or.inl ⟨h,hz⟩
    · exact Or.inr h
  have hle := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  linarith


lemma aux_bfs_tendsto_from_truncations (u : ℕ → ℝ) (v : ℝ)
    (h : ∀ η > 0, ∃ u' : ℕ → ℝ, ∃ v' : ℝ, Tendsto u' atTop (𝓝 v') ∧
      (∀ᶠ i in atTop, |u i-u' i| ≤ η) ∧ |v'-v| ≤ η) :
    Tendsto u atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u',v',ht,hu,hv⟩ := h (ε/4) (by positivity)
  have h₂ := (Metric.tendsto_nhds.mp ht) (ε/4) (by positivity)
  filter_upwards [hu,h₂] with i hi hi'
  rw [Real.dist_eq] at hi' ⊢
  calc
    _ ≤ |u i-u' i| + |u' i-v'| + |v'-v| := by
      calc
        _ = |(u i-u' i) + (u' i-v') + (v'-v)| := by ring_nf
        _ ≤ |(u i-u' i)+(u' i-v')| + |v'-v| := abs_add_le _ _
        _ ≤ _ := add_le_add (abs_add_le (u i-u' i) (u' i-v')) le_rfl
    _ < ε := by linarith


noncomputable def aux_marketDirectedBounds {n : ℕ} (k : ℕ)
    (ω : Profile n × Admissibility n) (e : Fin n × Fin n) (b : Bool) : Bool × Bool :=
  aux_bfsMessageCode (aux_marketMessageRelation ω.1 ω.2) k
    (fun b => if b then Sum.inl e else Sum.inr e) b


noncomputable def aux_marketRootLaw {n : ℕ} (p : unitInterval) (e : Fin n × Fin n) :
    Measure (Profile n × Admissibility n) :=
  ProbabilityTheory.cond (marketLaw n p) {ω | ω.2 e = true}


def aux_sparseFixedDepthLaw : Prop :=
  ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ (p : ℕ → unitInterval) (c : NNReal),
    0 < c → Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop (𝓝 (c : ℝ)) →
    ∀ (e : ∀ i, Fin (ns i) × Fin (ns i)) (k : ℕ) (b : Bool) (val : Bool × Bool),
      Tendsto (fun i => aux_marketRootLaw (p i) (e i)
        {ω | aux_marketDirectedBounds k ω (e i) b = val}) atTop
        (𝓝 (aux_poissonMarkedTree c {X | (aux_poissonTreeMessage X k false,
          aux_poissonTreeMessage X k true) = val}))


lemma aux_measurePreserving_cond {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Z} {f : Ω → Z} (hf : MeasurePreserving f μ ν)
    {C : Set Z} (hC : MeasurableSet C) :
    MeasurePreserving f (ProbabilityTheory.cond μ (f ⁻¹' C)) (ProbabilityTheory.cond ν C) := by
  refine ⟨hf.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply hf.measurable hS, ProbabilityTheory.cond_apply (hf.measurable hC),
    ProbabilityTheory.cond_apply hC, ← Set.preimage_inter,
    hf.measure_preimage hC.nullMeasurableSet, hf.measure_preimage (hC.inter hS).nullMeasurableSet]


lemma aux_bfs_market_root_marked_law {n : ℕ} (p : unitInterval) (e : Fin n × Fin n) :
    MeasurePreserving (fun z : ((Bool × (Fin n × Fin n) → ℝ) × Admissibility n) =>
        (aux_scoreProfile (aux_bfsRowsFromMarks z.1), z.2))
      (ProbabilityTheory.cond
        ((Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => aux_unitScore).prod
          (Admissibility.law n p))
        (Set.univ ×ˢ aux_bfsEdgesPresent {e})) (aux_marketRootLaw p e) := by
  have hm := aux_bfs_marked_market_law n p
  have hE : MeasurableSet {ω : Profile n × Admissibility n | ω.2 e = true} := MeasurableSet.of_discrete
  convert aux_measurePreserving_cond hm hE using 2
  · ext z
    simp [aux_bfsEdgesPresent]
  · rfl


lemma aux_bfs_fixed_depth_of_shape_partition {Ω : ℕ → Type*} {Z : Type*} {J : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Z]
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Z) [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (Q : ∀ n, Set (Ω n)) (R : Set Z)
    (hQ : ∀ n, MeasurableSet (Q n)) (hR : MeasurableSet R)
    (hpart : ∀ η > 0, ∃ T : Finset J, ∃ A : (n : ℕ) → J → Set (Ω n), ∃ B : J → Set Z,
      (∀ n j, j ∈ T → MeasurableSet (A n j)) ∧ (∀ j ∈ T, MeasurableSet (B j)) ∧
      (∀ n, (↑T : Set J).PairwiseDisjoint (A n)) ∧ (↑T : Set J).PairwiseDisjoint B ∧
      (∀ᶠ n in atTop, (μ n).real (⋃ j ∈ T, A n j)ᶜ ≤ η) ∧
      ν.real (⋃ j ∈ T, B j)ᶜ ≤ η ∧
      ∀ j ∈ T, Tendsto (fun n => (μ n).real (A n j ∩ Q n)) atTop (𝓝 (ν.real (B j ∩ R)))) :
    Tendsto (fun n => (μ n).real (Q n)) atTop (𝓝 (ν.real R)) := by
  apply aux_bfs_tendsto_from_truncations
  intro η hη
  obtain ⟨T,A,B,hA,hB,hAd,hBd,herrA,herrB,ht⟩ := hpart η hη
  refine ⟨fun n => ∑ j ∈ T, (μ n).real (A n j ∩ Q n),
    ∑ j ∈ T, ν.real (B j ∩ R), tendsto_finsetSum _ ht, ?_, ?_⟩
  · filter_upwards [herrA] with n hn
    exact (aux_bfs_finite_shape_truncation_error (μ n) T (A n) (Q n) (hQ n) (hA n) (hAd n)).trans hn
  · rw [abs_sub_comm]
    exact (aux_bfs_finite_shape_truncation_error ν T B R hR hB hBd).trans herrB


def aux_marketDirectionDisagrees {n : ℕ} (k : ℕ) (e : Fin n × Fin n) (b : Bool) :
    Set (Profile n × Admissibility n) :=
  {ω | (aux_marketDirectedBounds k ω e b).1 ≠ (aux_marketDirectedBounds k ω e b).2}


def aux_poissonDirectionDisagrees (k : ℕ) : Set (List ℕ → ℝ × ℝ × ℕ) :=
  {X | aux_poissonTreeMessage X k false ≠ aux_poissonTreeMessage X k true}


lemma aux_market_direction_disagrees_iff {n : ℕ} (k : ℕ) (ω : Profile n × Admissibility n)
    (e : Fin n × Fin n) (b : Bool) :
    ω ∈ aux_marketDirectionDisagrees k e b ↔
      let edge := if b then Sum.inl e else Sum.inr e
      let B := aux_messageBounds (aux_marketMessageRelation ω.1 ω.2) k
      ¬ (B.1 edge ↔ B.2 edge) := by
  simp only [aux_marketDirectionDisagrees, Set.mem_ofPred_eq,
    aux_marketDirectedBounds, aux_bfsMessageCode, ne_eq, decide_eq_decide]


lemma aux_market_ambiguous_edge_set {n : ℕ} (k : ℕ) (e : Fin n × Fin n) :
    {ω : Profile n × Admissibility n | e ∈ aux_marketAmbiguousEdges ω.1 ω.2 k} =
      {ω | ω.2 e = true} ∩ (aux_marketDirectionDisagrees k e true ∪ aux_marketDirectionDisagrees k e false) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, aux_marketAmbiguousEdges,
    Finset.mem_filter, Finset.mem_univ, true_and, aux_market_direction_disagrees_iff,
    if_true, Bool.false_eq_true, if_false]


lemma aux_market_ambiguous_mean {n : ℕ} (p : unitInterval) (k : ℕ) :
    (∫⁻ ω : Profile n × Admissibility n, ((aux_marketAmbiguousEdges ω.1 ω.2 k).card : ENNReal)
      ∂marketLaw n p) =
      ∑ e : Fin n × Fin n, ENNReal.ofReal (p : ℝ) * aux_marketRootLaw p e
        (aux_marketDirectionDisagrees k e true ∪ aux_marketDirectionDisagrees k e false) := by
  classical
  have : IsProbabilityMeasure (marketLaw n p) := by unfold marketLaw; infer_instance
  let E (e : Fin n × Fin n) := {ω : Profile n × Admissibility n | e ∈ aux_marketAmbiguousEdges ω.1 ω.2 k}
  have heq (ω : Profile n × Admissibility n) : ((aux_marketAmbiguousEdges ω.1 ω.2 k).card : ENNReal) =
      ∑ e : Fin n × Fin n, (E e).indicator (1 : (Profile n × Admissibility n) → ENNReal) ω := by
    simp [E, Set.indicator_apply]
  simp_rw [heq]
  rw [(aux_count_first_moment (marketLaw n p) Finset.univ E (fun _ _ => MeasurableSet.of_discrete)).1]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [E]
  rw [aux_market_ambiguous_edge_set, ← ProbabilityTheory.cond_mul_eq_inter MeasurableSet.of_discrete
    _ (marketLaw n p), aux_market_edge_marginal n p e.1 e.2, mul_comm]
  rfl


lemma aux_disagreement_mass_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → Bool × Bool) (hf : Measurable f) :
    μ {ω | (f ω).1 ≠ (f ω).2} =
      μ {ω | f ω = (false,true)} + μ {ω | f ω = (true,false)} := by
  let A := f ⁻¹' {(false,true)}
  let B := f ⁻¹' {(true,false)}
  have hset : {ω | (f ω).1 ≠ (f ω).2} = A ∪ B := by
    ext ω
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff]
    generalize f ω = v
    obtain ⟨a,b⟩ := v
    cases a <;> cases b <;> decide
  have hd : Disjoint A B := (Set.disjoint_singleton.mpr
    (show (false,true) ≠ (true,false) by decide)).preimage f
  rw [hset, measure_union hd (hf (measurableSet_singleton _))]
  rfl


lemma aux_market_disagreement_tendsto (hFD : aux_sparseFixedDepthLaw)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ℕ → unitInterval)
    (c : NNReal) (hc : 0 < c) (hp : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 (c : ℝ)))
    (e : ∀ i, Fin (ns i) × Fin (ns i)) (k : ℕ) (b : Bool) :
    Tendsto (fun i => aux_marketRootLaw (p i) (e i) (aux_marketDirectionDisagrees k (e i) b)) atTop
      (𝓝 (aux_poissonMarkedTree c (aux_poissonDirectionDisagrees k))) := by
  have hA := hFD hns p c hc hp e k b (false,true)
  have hB := hFD hns p c hc hp e k b (true,false)
  have hf := (aux_poisson_tree_message_measurable k false).prodMk
    (aux_poisson_tree_message_measurable k true)
  rw [aux_poissonDirectionDisagrees, aux_disagreement_mass_split (aux_poissonMarkedTree c)
    (fun X => (aux_poissonTreeMessage X k false, aux_poissonTreeMessage X k true)) hf]
  simp only [aux_marketDirectionDisagrees]
  simp_rw [aux_disagreement_mass_split _ (fun ω => aux_marketDirectedBounds k ω _ b) Measurable.of_discrete]
  exact hA.add hB


noncomputable def aux_marketAmbiguousAverage {n : ℕ} (p : unitInterval) (k : ℕ) : ENNReal :=
  (∫⁻ ω : Profile n × Admissibility n, ((aux_marketAmbiguousEdges ω.1 ω.2 k).card : ENNReal)
      ∂marketLaw n p) / n


noncomputable def aux_marketAmbiguousRootSup {n : ℕ} (p : unitInterval) (k : ℕ) (b : Bool) : ENNReal :=
  ⨆ e : Fin n × Fin n, aux_marketRootLaw p e (aux_marketDirectionDisagrees k e b)


lemma aux_market_ambiguous_average_le {n : ℕ} (hn : 0 < n) (p : unitInterval) (k : ℕ) :
    aux_marketAmbiguousAverage (n := n) p k ≤ ENNReal.ofReal ((p : ℝ)*(n : ℝ)) *
      (aux_marketAmbiguousRootSup (n := n) p k true + aux_marketAmbiguousRootSup (n := n) p k false) := by
  let U := aux_marketAmbiguousRootSup (n := n) p k true + aux_marketAmbiguousRootSup (n := n) p k false
  rw [aux_marketAmbiguousAverage, aux_market_ambiguous_mean]
  have hb (e : Fin n × Fin n) :
      aux_marketRootLaw p e (aux_marketDirectionDisagrees k e true ∪ aux_marketDirectionDisagrees k e false) ≤ U :=
    (measure_union_le _ _).trans (add_le_add (le_iSup (fun j =>
      aux_marketRootLaw p j (aux_marketDirectionDisagrees k j true)) e)
      (le_iSup (fun j => aux_marketRootLaw p j (aux_marketDirectionDisagrees k j false)) e))
  calc
    _ ≤ (∑ _e : Fin n × Fin n, ENNReal.ofReal (p : ℝ) * U) / n := by
      apply ENNReal.div_le_div_right
      exact Finset.sum_le_sum fun e _ => mul_le_mul' le_rfl (hb e)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, ENNReal.ofReal_mul p.2.1, ENNReal.ofReal_natCast]
      have hN : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
      rw [show (n : ENNReal)*n*(ENNReal.ofReal (p : ℝ)*U) =
          (ENNReal.ofReal (p : ℝ)*n*U)*n by ring, ENNReal.mul_div_cancel_right hN (ENNReal.natCast_ne_top _)]


lemma aux_market_ambiguous_root_sup_tendsto (hFD : aux_sparseFixedDepthLaw)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (hns₀ : ∀ i, 0 < ns i) (p : ℕ → unitInterval)
    (c : NNReal) (hc : 0 < c) (hp : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 (c : ℝ)))
    (k : ℕ) (b : Bool) :
    Tendsto (fun i => aux_marketAmbiguousRootSup (n := ns i) (p i) k b) atTop
      (𝓝 (aux_poissonMarkedTree c (aux_poissonDirectionDisagrees k))) := by
  classical
  let f i (e : Fin (ns i) × Fin (ns i)) := aux_marketRootLaw (p i) e (aux_marketDirectionDisagrees k e b)
  have h (i : ℕ) : ∃ e, ∀ j, f i j ≤ f i e := by
    obtain ⟨e,_,he⟩ := Finset.exists_max_image Finset.univ (f i)
      ⟨(⟨0,hns₀ i⟩,⟨0,hns₀ i⟩),Finset.mem_univ _⟩
    exact ⟨e, fun j => he j (Finset.mem_univ _)⟩
  choose e he using h
  refine (aux_market_disagreement_tendsto hFD hns p c hc hp e k b).congr fun i => ?_
  exact le_antisymm (le_iSup (f i) (e i)) (iSup_le (he i))


def aux_ambiguousExpectationLimit : Prop :=
  ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → (∀ i, 0 < ns i) →
    ∀ (p : ℕ → unitInterval) (c : NNReal), 0 < c →
      Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop (𝓝 (c : ℝ)) →
      ∀ (k : ℕ) (η : ℝ), 0 < η →
      ∀ᶠ i in atTop, aux_marketAmbiguousAverage (n := ns i) (p i) k ≤
        ENNReal.ofReal (2 * (c : ℝ) *
          ((aux_poissonMessageMean c k true : ℝ) - (aux_poissonMessageMean c k false : ℝ)) + η)


lemma aux_ambiguous_expectation_of (hFD : aux_sparseFixedDepthLaw) :
    aux_ambiguousExpectationLimit := by
  intro ns hns hns₀ p c hc hp k η hη
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonNodeLaw c) := by unfold aux_poissonNodeLaw; infer_instance
  have : IsProbabilityMeasure (aux_poissonMarkedTree c) := by unfold aux_poissonMarkedTree; infer_instance
  let D := aux_poissonMarkedTree c (aux_poissonDirectionDisagrees k)
  have hD : D ≠ ⊤ := measure_ne_top _ _
  have hsum := (aux_market_ambiguous_root_sup_tendsto hFD hns hns₀ p c hc hp k true).add
    (aux_market_ambiguous_root_sup_tendsto hFD hns hns₀ p c hc hp k false)
  have hprod : Tendsto (fun i => ENNReal.ofReal ((p i : ℝ)*(ns i : ℝ)) *
      (aux_marketAmbiguousRootSup (n := ns i) (p i) k true +
       aux_marketAmbiguousRootSup (n := ns i) (p i) k false)) atTop
      (𝓝 (ENNReal.ofReal (c : ℝ) * (D + D))) :=
    ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hp) (Or.inr (ENNReal.add_ne_top.mpr ⟨hD,hD⟩)) hsum
      (Or.inr ENNReal.ofReal_ne_top)
  have he : ENNReal.ofReal (c : ℝ) * (D + D) =
      ENNReal.ofReal (2 * (c : ℝ) * ((aux_poissonMessageMean c k true : ℝ) -
        (aux_poissonMessageMean c k false : ℝ))) := by
    rw [← aux_poisson_message_disagreement]
    change _ = ENNReal.ofReal (2*(c : ℝ)*D.toReal)
    calc
      _ = ENNReal.ofReal (c : ℝ) * (ENNReal.ofReal D.toReal + ENNReal.ofReal D.toReal) := by
        rw [ENNReal.ofReal_toReal hD]
      _ = ENNReal.ofReal ((c : ℝ)*(D.toReal+D.toReal)) := by
        calc
          _ = ENNReal.ofReal (c : ℝ) * ENNReal.ofReal (D.toReal+D.toReal) :=
            congrArg _ (ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
          _ = _ := (ENNReal.ofReal_mul (p := (c : ℝ)) (by positivity)).symm
      _ = _ := by congr 1; ring
  have hlt : ENNReal.ofReal (c : ℝ) * (D + D) <
      ENNReal.ofReal (2 * (c : ℝ) * ((aux_poissonMessageMean c k true : ℝ) -
        (aux_poissonMessageMean c k false : ℝ)) + η) := by
    rw [he, ← aux_poisson_message_disagreement]
    apply (ENNReal.ofReal_lt_ofReal_iff' ).2
    exact ⟨lt_add_of_pos_right _ hη, add_pos_of_nonneg_of_pos (by positivity) hη⟩
  filter_upwards [(tendsto_order.mp hprod).2 _ hlt] with i hi
  exact (aux_market_ambiguous_average_le (hns₀ i) (p i) k).trans hi.le


noncomputable def aux_marketDiameterAverage {n : ℕ} (p : unitInterval) : ENNReal :=
  (∫⁻ ω : Profile n × Admissibility n, aux_wifeRankDiameter ω.1 ω.2 ∂marketLaw n p) / n


lemma aux_market_diameter_average_bound {n : ℕ} (hn : 0 < n) (p : unitInterval) (k D : ℕ)
    (hD : 0 < D) (C : ENNReal) (hC : (n : ENNReal)*ENNReal.ofReal (p : ℝ) ≤ C) :
    aux_marketDiameterAverage (n := n) p ≤
      (D : ENNReal) * aux_marketAmbiguousAverage (n := n) p k + (C+C^2)/D := by
  refine (ENNReal.div_le_div_right (aux_market_diameter_mean_bound p k D hD C hC)
    _).trans_eq ?_
  have hN : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ENNReal.add_div, aux_marketAmbiguousAverage, div_eq_mul_inv]
  congr 1
  · rw [div_eq_mul_inv, mul_assoc]
  · have he : (n : ENNReal) * (C+C^2) / D = ((C+C^2)/D) * (n : ENNReal) := by
      simp only [div_eq_mul_inv]; ac_rfl
    rw [he, ENNReal.mul_div_cancel_right hN (ENNReal.natCast_ne_top n)]


lemma aux_market_rank_diameter_markov_average {n : ℕ} (p : unitInterval) (hn : 0 < n)
    (hp : 0 < (p : ℝ)) {v : ℝ} (hv : 0 < v) :
    marketLaw n p {ω | v ≤ aux_marketRankDiameter p ω} ≤
      aux_marketDiameterAverage (n := n) p / ENNReal.ofReal (v * Real.sqrt ((p : ℝ)*(n : ℝ))) := by
  refine (aux_market_rank_diameter_markov p hn hp hv).trans_eq ?_
  have hN : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  have hscale : ENNReal.ofReal (v * Real.sqrt ((p : ℝ)*(n : ℝ)^3)) =
      (n : ENNReal) * ENNReal.ofReal (v * Real.sqrt ((p : ℝ)*(n : ℝ))) := by
    rw [aux_market_rank_scale_eq p, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ n)]
    congr 1
    ring
  rw [aux_marketDiameterAverage, hscale, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hN) (Or.inl (ENNReal.natCast_ne_top _))]
  ac_rfl


lemma aux_ambiguity_small_mean_of (hA : aux_ambiguousExpectationLimit)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (hn : ∀ i, 0 < ns i)
    (p : ℕ → unitInterval) (c : NNReal) (hc : 0 < c)
    (h : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 (c : ℝ))) (u : ℝ) (hu : 0 < u) :
    ∃ k, ∀ᶠ i in atTop, aux_marketAmbiguousAverage (n := ns i) (p i) k ≤ ENNReal.ofReal u := by
  have hzero : Tendsto (fun k => (2 * (c : ℝ)) *
      ((aux_poissonMessageMean c k true : ℝ) - (aux_poissonMessageMean c k false : ℝ)))
      atTop (𝓝 0) := by
    simpa using (aux_poisson_marked_message_coalesce c (by exact_mod_cast hc)).const_mul (2*(c : ℝ))
  obtain ⟨k,hk⟩ := ((tendsto_order.mp hzero).2 (u/2) (by positivity)).exists
  refine ⟨k,?_⟩
  filter_upwards [hA hns hn p c hc h k (u/2) (by positivity)] with i hi
  exact hi.trans (ENNReal.ofReal_le_ofReal (by linarith))


lemma aux_degree_cutoff_exists (C : ENNReal) (hC : C ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, 0 < D ∧ (C+C^2)/D ≤ ENNReal.ofReal η := by
  let A := C+C^2
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC, ENNReal.pow_ne_top hC⟩
  obtain ⟨D,hD⟩ := exists_nat_gt (A.toReal / η)
  have hD' : (0 : ℝ) < D := (div_nonneg ENNReal.toReal_nonneg hη.le).trans_lt hD
  refine ⟨D, by exact_mod_cast hD', ?_⟩
  change A / D ≤ _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_div_of_pos hD']
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hD').mpr
  exact (mul_comm η (D : ℝ)) ▸ ((div_lt_iff₀ hη).mp hD).le


lemma aux_market_diameter_average_tendsto_of (hA : aux_ambiguousExpectationLimit)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (hn : ∀ i, 0 < ns i)
    (p : ℕ → unitInterval) (c : NNReal) (hc : 0 < c)
    (h : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 (c : ℝ))) :
    Tendsto (fun i => aux_marketDiameterAverage (n := ns i) (p i)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_cases ht : ε = ⊤
  · simp [ht]
  let η := ε.toReal
  have hη : 0 < η := ENNReal.toReal_pos hε.ne' ht
  let C : ENNReal := ENNReal.ofReal ((c : ℝ) + 1)
  have hC : ∀ᶠ i in atTop, ((ns i : ℕ) : ENNReal) * ENNReal.ofReal (p i : ℝ) ≤ C := by
    filter_upwards [(tendsto_order.mp h).2 ((c : ℝ)+1) (by linarith)] with i hi
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
    exact ENNReal.ofReal_le_ofReal hi.le
  obtain ⟨D,hD,hDt⟩ := aux_degree_cutoff_exists C ENNReal.ofReal_ne_top (η := η/2) (by positivity)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨k,hk⟩ := aux_ambiguity_small_mean_of hA hns hn p c hc h (η/(2*D)) (by positivity)
  filter_upwards [hC,hk] with i hi hki
  refine (aux_market_diameter_average_bound (hn i) (p i) k D hD C hi).trans ?_
  refine (add_le_add (mul_le_mul' le_rfl hki) hDt).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), 
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have he : (D : ℝ) * (η / (2 * (D : ℝ))) + η / 2 = η := by field_simp; ring
  rw [he, ENNReal.ofReal_toReal ht]


lemma aux_sparse_rank_diameter_positive_of_mean {ns : ℕ → ℕ} (hn : ∀ i, 0 < ns i)
    (p : ℕ → unitInterval) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 c))
    (hm : Tendsto (fun i => aux_marketDiameterAverage (n := ns i) (p i)) atTop (𝓝 0))
    {v : ℝ} (hv : 0 < v) :
    Tendsto (fun i => marketLaw (ns i) (p i) {ω | v ≤ aux_marketRankDiameter (p i) ω}) atTop (𝓝 0) := by
  let scaleLo := ENNReal.ofReal (v * Real.sqrt (c/2))
  have hscaleLo : scaleLo ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hv (Real.sqrt_pos.mpr (half_pos hc)))).ne'
  have hlim : Tendsto (fun i => aux_marketDiameterAverage (n := ns i) (p i) / scaleLo) atTop (𝓝 0) := by
    have hm' := ENNReal.Tendsto.mul_const (b := scaleLo⁻¹) hm (Or.inr (ENNReal.inv_ne_top.mpr hscaleLo))
    simpa only [div_eq_mul_inv, zero_mul] using hm'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(tendsto_order.mp h).1 (c/2) (half_lt_self hc)] with i hi
  have hpi : 0 < (p i : ℝ) := (mul_pos_iff_of_pos_right (Nat.cast_pos.mpr (hn i))).mp
    ((half_pos hc).trans hi)
  refine (aux_market_rank_diameter_markov_average (p i) (hn i) hpi hv).trans ?_
  apply ENNReal.div_le_div_left _ _
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi.le) hv.le)


lemma aux_sparse_rank_diameter_of (hA : aux_ambiguousExpectationLimit) : aux_SparseDiameterLimit := by
  intro ns hns p c₀ hc₀ hp v hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hns.eventually_ge_atTop 1)
  let ns' i := ns (i+N)
  let p' i := p (i+N)
  let c : NNReal := ⟨c₀,hc₀.le⟩
  have hn (i : ℕ) : 0 < ns' i := hN _ (Nat.le_add_left _ _)
  have hns' : Tendsto ns' atTop atTop := (tendsto_add_atTop_iff_nat N).mpr hns
  have hp' : Tendsto (fun i => (p' i : ℝ)*(ns' i : ℝ)) atTop (𝓝 (c : ℝ)) :=
    (tendsto_add_atTop_iff_nat N).mpr hp
  have hm := aux_market_diameter_average_tendsto_of hA hns' hn p' c (by exact_mod_cast hc₀) hp'
  apply (tendsto_add_atTop_iff_nat N).mp
  exact aux_sparse_rank_diameter_positive_of_mean hn p' hc₀ hp' hm hv


abbrev aux_BfsAddress := Bool × List ℕ


def aux_bfsAddressShape (v : aux_BfsAddress) : Bool × ℕ :=
  (aux_bfsPathMan v.1 v.2.length, v.2.length)


def aux_bfsAddressChild (v : aux_BfsAddress) (i : ℕ) : aux_BfsAddress :=
  (v.1, v.2 ++ [i])


def aux_bfsAddressChildren (v : aux_BfsAddress) (j : ℕ) : List aux_BfsAddress :=
  (List.range j).map (aux_bfsAddressChild v)


lemma aux_bfs_address_child_shape (v : aux_BfsAddress) (i : ℕ) :
    aux_bfsAddressShape (aux_bfsAddressChild v i) =
      (!(aux_bfsAddressShape v).1, (aux_bfsAddressShape v).2+1) := by
  have h := aux_bfs_shape_origin_child (!v.1) v.2.length
  simp only [Bool.not_not] at h
  simp only [aux_bfsAddressShape, aux_bfsAddressChild, List.length_append, List.length_singleton]
  rw [h]
  by_cases hp : v.2.length % 2 = 0 <;> simp [aux_bfsPathMan,hp]


lemma aux_bfs_address_children_shapes (v : aux_BfsAddress) (j : ℕ) :
    (aux_bfsAddressChildren v j).map aux_bfsAddressShape =
      List.replicate j (!(aux_bfsAddressShape v).1, (aux_bfsAddressShape v).2+1) := by
  simp only [aux_bfsAddressChildren, List.map_map, Function.comp_def, aux_bfs_address_child_shape]
  simp


def aux_bfsAddressReplay : List ℕ → List aux_BfsAddress →
    Option (List aux_BfsAddress × List aux_BfsAddress)
  | [], q => some ([],q)
  | _ :: _, [] => none
  | j :: g, v :: q => (aux_bfsAddressReplay g (q ++ aux_bfsAddressChildren v j)).map
    (fun state => (v :: state.1, state.2))


lemma aux_bfs_address_replay_erase {k K : ℕ} {g : List ℕ} {s t : aux_BfsShapeState}
    {q : List aux_BfsAddress} (hq : q.map aux_bfsAddressShape = s.queue)
    (h : aux_bfsReplay k K g s = some t) :
    ∃ a b, aux_bfsAddressReplay g q = some (a,b) ∧ b.map aux_bfsAddressShape = t.queue ∧
      a.length = g.length := by
  induction g generalizing q s with
  | nil =>
    simp only [aux_bfsReplay] at h
    split at h
    · cases h
      exact ⟨[],q,rfl,hq,rfl⟩
    · contradiction
  | cons j g ih =>
    cases q with
    | nil => simp [aux_bfsReplay, ← hq] at h
    | cons v q =>
      simp only [List.map_cons] at hq
      by_cases hc : s.seen true + s.seen false ≤ K
      · simp only [aux_bfsReplay, hc, ↓reduceIte, ← hq] at h
        split at h
        · obtain ⟨a,b,hab,hb,ha⟩ := ih (q := q ++ aux_bfsAddressChildren v j)
            (s := aux_bfsShapeAdvance s (aux_bfsAddressShape v) (q.map aux_bfsAddressShape) j)
            (by simp [aux_bfsShapeAdvance, aux_bfs_address_children_shapes]) h
          exact ⟨v::a,b, by simp [aux_bfsAddressReplay,hab], hb, by simp [ha]⟩
        · contradiction
      · simp [aux_bfsReplay,hc] at h


def aux_bfsAddressesOK (processed queue : List aux_BfsAddress) : Prop :=
  (processed ++ queue).Nodup ∧
    ∀ v ∈ processed ++ queue, v.2 ≠ [] → (v.1,v.2.dropLast) ∈ processed


lemma aux_bfs_addresses_initial_ok : aux_bfsAddressesOK [] [(true,[]),(false,[])] := by
  simp [aux_bfsAddressesOK]


lemma aux_bfs_address_children_fresh {processed queue : List aux_BfsAddress} {v : aux_BfsAddress}
    (h : aux_bfsAddressesOK processed (v::queue)) (j : ℕ) :
    List.Disjoint (processed ++ v::queue) (aux_bfsAddressChildren v j) := by
  intro w hw hchild
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hchild
  have hprev : v ∈ processed := by
    simpa [aux_bfsAddressChild] using h.2 _ hw (by simp [aux_bfsAddressChild])
  exact (h.1.disjoint hprev (List.mem_cons_self)) 


lemma aux_bfs_addresses_advance_ok {processed queue : List aux_BfsAddress} {v : aux_BfsAddress}
    (h : aux_bfsAddressesOK processed (v::queue)) (j : ℕ) :
    aux_bfsAddressesOK (processed ++ [v]) (queue ++ aux_bfsAddressChildren v j) := by
  have heq : (processed ++ [v]) ++ (queue ++ aux_bfsAddressChildren v j) =
      (processed ++ v :: queue) ++ aux_bfsAddressChildren v j := by simp [List.append_assoc]
  unfold aux_bfsAddressesOK
  rw [heq]
  refine ⟨h.1.append ?_ (aux_bfs_address_children_fresh h j), ?_⟩
  · exact (List.nodup_range (n := j)).map (fun _ _ he => by
      have hh := (List.append_right_inj v.2).mp (congrArg Prod.snd he)
      simpa using hh)
  · intro u hu hne
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (h.2 _ hu hne)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      simp [aux_bfsAddressChild]


lemma aux_bfs_observe_true_iff {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (C : Finset (Fin n)) (hC : C ⊆ aux_bfsCandidates s v) (e : Fin n × Fin n) :
    (e,true) ∈ aux_bfsObserve s v C ↔ ∃ j ∈ C, aux_bfsEdge v j = e := by
  unfold aux_bfsObserve
  simp only [List.mem_map, Finset.mem_sort, Prod.mk.injEq, decide_eq_true_eq]
  exact ⟨fun ⟨j,_,he,hj⟩ => ⟨j,hj,he⟩, fun ⟨j,hj,he⟩ => ⟨j,hC hj,he,hj⟩⟩


lemma aux_bfs_clean_internal_true {n k K fuel : ℕ} {r : Fin n × Fin n} {t : aux_BfsFrontier n}
    {x : (Fin n × Fin n) → Bool} (hr : x r = true)
    (ht : aux_bfsExplore k K x fuel (aux_bfsInitial r) = some t)
    (hn : x ∉ aux_bfsCollision r k K fuel) {e : Fin n × Fin n}
    (h1 : e.1 ∈ t.seen true) (h2 : e.2 ∈ t.seen false) (he : x e = true) :
    (e,true) ∈ t.history := by
  classical
  have hf : e ∈ t.history.map Prod.fst := by
    by_contra hb
    exact hn ⟨hr,t,ht,e,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1,h2⟩,hb⟩,he⟩
  obtain ⟨⟨e',a⟩,hea,hEq⟩ := List.mem_map.mp hf
  change e' = e at hEq
  subst e'
  have hvalid := aux_bfs_explore_history_valid ht ((aux_bfs_initial_history_valid r x).mpr hr)
  have ha : x e = a := hvalid _ hea
  simpa [← ha,he] using hea


structure aux_BfsRecord (n : ℕ) where
  vertex : aux_BfsVertex n
  children : List (Fin n)


inductive aux_bfsRecords {n : ℕ} (x : (Fin n × Fin n) → Bool) (k : ℕ) :
    aux_BfsFrontier n → List (aux_BfsRecord n) → aux_BfsFrontier n → Prop
  | nil (s) : aux_bfsRecords x k s [] s
  | step {s t v tail records}
      (hq : s.queue = v :: tail) (hv : v.depth < k)
      (hrest : aux_bfsRecords x k (aux_bfsAdvance s v tail (aux_bfsChildren s v x)) records t) :
      aux_bfsRecords x k s (⟨v, (aux_bfsChildren s v x).sort (· ≤ ·)⟩ :: records) t


lemma aux_bfs_explore_records {n k K : ℕ} (g : List ℕ) {s t : aux_BfsFrontier n}
    {x : (Fin n × Fin n) → Bool} (h : aux_bfsExplore k K x g.length s = some t)
    (hg : t.count = s.count ++ g) :
    ∃ recs : List (aux_BfsRecord n), aux_bfsRecords x k s recs t ∧
      recs.map (fun v => v.children.length) = g := by
  induction g generalizing s with
  | nil =>
    simp only [List.length_nil, aux_bfsExplore] at h
    split at h
    · cases h
      exact ⟨[],.nil _,rfl⟩
    · contradiction
  | cons a g ih =>
    simp only [List.length_cons, aux_bfsExplore] at h
    split at h
    · split at h
      · cases h
        have hp := congrArg List.length hg
        simp at hp
      · next v tail hq =>
        split at h
        · next hk =>
          have ht := aux_bfs_explore_count_prefix h
          change s.count ++ [(aux_bfsChildren s v x).card] <+: t.count at ht
          rw [hg, List.prefix_append_right_inj, List.singleton_prefix_cons_iff] at ht
          have hcount :
              t.count = (aux_bfsAdvance s v tail (aux_bfsChildren s v x)).count ++ g := by
            simp [aux_bfsAdvance, hg, List.append_assoc, ht]
          obtain ⟨recs,hrecs,hmap⟩ := ih h hcount
          exact ⟨_, .step hq hk hrecs, by simp [ht,hmap]⟩
        · cases h
          have hp := congrArg List.length hg
          simp at hp
    · contradiction


lemma aux_bfs_records_seen {n k : ℕ} {x : (Fin n × Fin n) → Bool}
    {s t : aux_BfsFrontier n} {recs : List (aux_BfsRecord n)}
    (h : aux_bfsRecords x k s recs t) (b : Bool) (i : Fin n) :
    i ∈ t.seen b ↔ i ∈ s.seen b ∨
      ∃ v ∈ recs, b = !v.vertex.side ∧ i ∈ v.children := by
  induction h with
  | nil => simp
  | @step s t v tail recs hq hv hr ih =>
    rw [ih]
    have he : i ∈ (aux_bfsAdvance s v tail (aux_bfsChildren s v x)).seen b ↔
        i ∈ s.seen b ∨ b = !v.side ∧ i ∈ aux_bfsChildren s v x := by
      cases b <;> cases hvs : v.side <;> simp [aux_bfsAdvance,hvs]
    rw [he]
    simp [or_assoc, exists_or, or_and_right, Finset.mem_sort]


structure aux_BfsNamed (n : ℕ) where
  address : aux_BfsAddress
  vertex : aux_BfsVertex n
  previous : aux_BfsVertex n


def aux_bfsNamedChildren {n : ℕ} (v : aux_BfsNamed n) (labels : List (Fin n)) :
    List (aux_BfsNamed n) :=
  labels.zipIdx.map fun (i,j) =>
    ⟨aux_bfsAddressChild v.address j, ⟨!v.vertex.side, i, v.vertex.depth+1⟩, v.vertex⟩


lemma aux_bfs_named_children_vertices {n : ℕ} (v : aux_BfsNamed n) (labels : List (Fin n)) :
    (aux_bfsNamedChildren v labels).map aux_BfsNamed.vertex =
      labels.map (fun i => ⟨!v.vertex.side, i, v.vertex.depth+1⟩) := by
  simp only [aux_bfsNamedChildren, List.map_map, Function.comp_def]
  change labels.zipIdx.map ((fun i => (⟨!v.vertex.side,i,v.vertex.depth+1⟩ : aux_BfsVertex n)) ∘ Prod.fst) = _
  rw [← List.map_map, List.zipIdx_map_fst]


lemma aux_bfs_named_children_addresses {n : ℕ} (v : aux_BfsNamed n) (labels : List (Fin n)) :
    (aux_bfsNamedChildren v labels).map aux_BfsNamed.address =
      aux_bfsAddressChildren v.address labels.length := by
  simp only [aux_bfsNamedChildren, aux_bfsAddressChildren, List.map_map, Function.comp_def]
  change labels.zipIdx.map (aux_bfsAddressChild v.address ∘ Prod.snd) = _
  rw [← List.map_map, List.zipIdx_map_snd, List.range_eq_range']


def aux_bfsNamedVertexOK {n : ℕ} (v : aux_BfsNamed n) : Prop :=
  (v.vertex.side,v.vertex.depth) = aux_bfsAddressShape v.address ∧
    v.previous.side = !v.vertex.side


lemma aux_bfs_named_child_ok {n : ℕ} {v : aux_BfsNamed n} (hv : aux_bfsNamedVertexOK v)
    {labels : List (Fin n)} {w : aux_BfsNamed n} (hw : w ∈ aux_bfsNamedChildren v labels) :
    aux_bfsNamedVertexOK w := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hw
  simp [aux_bfsNamedVertexOK, aux_bfs_address_child_shape, ← hv.1]


def aux_bfsNamedInitial {n : ℕ} (r : Fin n × Fin n) : List (aux_BfsNamed n) :=
  [⟨(true,[]),⟨true,r.1,0⟩,⟨false,r.2,0⟩⟩,
   ⟨(false,[]),⟨false,r.2,0⟩,⟨true,r.1,0⟩⟩]


lemma aux_bfs_named_initial_vertices {n : ℕ} (r : Fin n × Fin n) :
    (aux_bfsNamedInitial r).map aux_BfsNamed.vertex = (aux_bfsInitial r).queue := rfl


structure aux_BfsNamedRecord (n : ℕ) where
  parent : aux_BfsNamed n
  labels : List (Fin n)


def aux_bfsNamedRecordErase {n : ℕ} (r : aux_BfsNamedRecord n) : aux_BfsRecord n :=
  ⟨r.parent.vertex,r.labels⟩


def aux_bfsNamedReplay {n : ℕ} : List (aux_BfsRecord n) → List (aux_BfsNamed n) →
    Option (List (aux_BfsNamedRecord n) × List (aux_BfsNamed n))
  | [], q => some ([],q)
  | _ :: _, [] => none
  | r :: recs, v :: q => (aux_bfsNamedReplay recs (q ++ aux_bfsNamedChildren v r.children)).map
    (fun state => (⟨v,r.children⟩ :: state.1,state.2))


lemma aux_bfs_named_replay_tracks {n k : ℕ} {x : (Fin n × Fin n) → Bool}
    {s t : aux_BfsFrontier n} {recs : List (aux_BfsRecord n)}
    (h : aux_bfsRecords x k s recs t) {q : List (aux_BfsNamed n)}
    (hq : q.map aux_BfsNamed.vertex = s.queue) :
    ∃ a b, aux_bfsNamedReplay recs q = some (a,b) ∧
      a.map aux_bfsNamedRecordErase = recs ∧ b.map aux_BfsNamed.vertex = t.queue := by
  induction h generalizing q with
  | nil => exact ⟨[],q,rfl,rfl,hq⟩
  | @step s t v tail recs hev hk hrest ih =>
    rw [hev] at hq
    obtain ⟨u,qs,rfl,hu,hqs⟩ := List.map_eq_cons_iff.mp hq
    have hnew : (qs ++ aux_bfsNamedChildren u ((aux_bfsChildren s v x).sort (· ≤ ·))).map
        aux_BfsNamed.vertex =
        (aux_bfsAdvance s v tail (aux_bfsChildren s v x)).queue := by
      rw [List.map_append, aux_bfs_named_children_vertices, hqs, hu]
      rfl
    obtain ⟨a,b,hr,ha,hb⟩ := ih hnew
    exact ⟨⟨u,(aux_bfsChildren s v x).sort (· ≤ ·)⟩::a,b,
      by simp [aux_bfsNamedReplay, hr], by simp [aux_bfsNamedRecordErase,hu,ha],hb⟩


lemma aux_bfs_named_replay_addresses {n : ℕ} {recs : List (aux_BfsRecord n)}
    {q b : List (aux_BfsNamed n)} {a : List (aux_BfsNamedRecord n)}
    (h : aux_bfsNamedReplay recs q = some (a,b)) :
    aux_bfsAddressReplay (recs.map (fun v => v.children.length)) (q.map aux_BfsNamed.address) =
      some (a.map (fun v => v.parent.address),b.map aux_BfsNamed.address) := by
  induction recs generalizing q a b with
  | nil =>
    simp only [aux_bfsNamedReplay, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  | cons r rs ih =>
    cases q with
    | nil => simp [aux_bfsNamedReplay] at h
    | cons v qs =>
      cases he : aux_bfsNamedReplay rs (qs ++ aux_bfsNamedChildren v r.children) with
      | none => simp [aux_bfsNamedReplay,he] at h
      | some t =>
        rcases t with ⟨aa,bb⟩
        simp only [aux_bfsNamedReplay, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        have hi := ih he
        rw [List.map_append, aux_bfs_named_children_addresses] at hi
        simp [aux_bfsAddressReplay,hi]


lemma aux_bfs_named_replay_children_mem {n : ℕ} {recs : List (aux_BfsRecord n)}
    {q b : List (aux_BfsNamed n)} {a : List (aux_BfsNamedRecord n)}
    (h : aux_bfsNamedReplay recs q = some (a,b)) :
    (∀ v ∈ q, v ∈ a.map aux_BfsNamedRecord.parent ++ b) ∧
      ∀ r ∈ a, ∀ v ∈ aux_bfsNamedChildren r.parent r.labels, v ∈ a.map aux_BfsNamedRecord.parent ++ b := by
  induction recs generalizing q a b with
  | nil =>
    simp only [aux_bfsNamedReplay, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | cons r rs ih =>
    cases q with
    | nil => simp [aux_bfsNamedReplay] at h
    | cons v qs =>
      cases he : aux_bfsNamedReplay rs (qs ++ aux_bfsNamedChildren v r.children) with
      | none => simp [aux_bfsNamedReplay,he] at h
      | some t =>
        rcases t with ⟨aa,bb⟩
        simp only [aux_bfsNamedReplay, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨hprev,hchild⟩ := ih he
        constructor
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hprev u (List.mem_append_left _ hu))
        · intro w hw u hu
          rcases List.mem_cons.mp hw with rfl | hw
          · exact List.mem_cons_of_mem _ (hprev u (List.mem_append_right _ hu))
          · exact List.mem_cons_of_mem _ (hchild w hw u hu)


lemma aux_bfs_named_replay_origin {n : ℕ} {recs : List (aux_BfsRecord n)}
    {q b : List (aux_BfsNamed n)} {a : List (aux_BfsNamedRecord n)}
    (h : aux_bfsNamedReplay recs q = some (a,b)) :
    ∀ v ∈ a.map aux_BfsNamedRecord.parent ++ b, v ∈ q ∨
      ∃ r ∈ a, v ∈ aux_bfsNamedChildren r.parent r.labels := by
  induction recs generalizing q a b with
  | nil =>
    simp only [aux_bfsNamedReplay, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | cons r rs ih =>
    cases q with
    | nil => simp [aux_bfsNamedReplay] at h
    | cons v q =>
      cases he : aux_bfsNamedReplay rs (q ++ aux_bfsNamedChildren v r.children) with
      | none => simp [aux_bfsNamedReplay,he] at h
      | some t =>
        rcases t with ⟨aa,bb⟩
        simp only [aux_bfsNamedReplay, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Or.inl List.mem_cons_self
        · rcases ih he w hw with hq | ⟨u,hu,hw⟩
          · rcases List.mem_append.mp hq with hq | hq
            · exact Or.inl (List.mem_cons_of_mem _ hq)
            · exact Or.inr ⟨_,List.mem_cons_self,hq⟩
          · exact Or.inr ⟨u,List.mem_cons_of_mem _ hu,hw⟩


lemma aux_bfs_named_replay_valid {n : ℕ} {recs : List (aux_BfsRecord n)}
    {q b : List (aux_BfsNamed n)} {a : List (aux_BfsNamedRecord n)}
    (h : aux_bfsNamedReplay recs q = some (a,b))
    (hq : ∀ v ∈ q, aux_bfsNamedVertexOK v) :
    ∀ v ∈ a.map aux_BfsNamedRecord.parent ++ b, aux_bfsNamedVertexOK v := by
  induction recs generalizing q a b with
  | nil =>
    simp only [aux_bfsNamedReplay, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simpa using hq
  | cons r rs ih =>
    cases q with
    | nil => simp [aux_bfsNamedReplay] at h
    | cons v q =>
      cases he : aux_bfsNamedReplay rs (q ++ aux_bfsNamedChildren v r.children) with
      | none => simp [aux_bfsNamedReplay,he] at h
      | some t =>
        rcases t with ⟨aa,bb⟩
        simp only [aux_bfsNamedReplay, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        have hv := hq v List.mem_cons_self
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · refine ih he (fun u hu => ?_) w hw
          exact (List.mem_append.mp hu).elim
            (fun hu => hq u (List.mem_cons_of_mem _ hu)) (aux_bfs_named_child_ok hv)


lemma aux_bfs_records_neighbors_seen {n k : ℕ} {x : (Fin n × Fin n) → Bool}
    {s t : aux_BfsFrontier n} {recs : List (aux_BfsRecord n)}
    (h : aux_bfsRecords x k s recs t) (r : aux_BfsRecord n) (hr : r ∈ recs)
    (j : Fin n) (hj : x (aux_bfsEdge r.vertex j) = true) :
    j ∈ t.seen (!r.vertex.side) := by
  induction h with
  | nil => simp at hr
  | @step s t v tail recs hq hk hrec ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · apply (aux_bfs_records_seen hrec _ _).mpr
      apply Or.inl
      by_cases hs : j ∈ s.seen (!v.side)
      · exact aux_bfs_seen_advance _ _ _ _ _ hs
      · have hc : j ∈ aux_bfsChildren s v x := by
          simp [aux_bfsChildren, aux_bfsCandidates, hs, hj]
        have hne : (!v.side) ≠ v.side := by cases v.side <;> decide
        simp [aux_bfsAdvance, hne, hc]
    · exact ih hr


def aux_bfsNamedKey {n : ℕ} (v : aux_BfsNamed n) : Bool × Fin n :=
  (v.vertex.side,v.vertex.label)


def aux_bfsNamedEdge {n : ℕ} (v : aux_BfsNamed n) : Fin n × Fin n :=
  aux_bfsEdge v.vertex v.previous.label


def aux_bfsNamedKnown {n : ℕ} (s : aux_BfsFrontier n) (known : List (aux_BfsNamed n)) : Prop :=
  (known.map aux_bfsNamedKey).Nodup ∧
  (∀ b i, i ∈ s.seen b ↔ (b,i) ∈ known.map aux_bfsNamedKey) ∧
  (∀ e, (e,true) ∈ s.history ↔ e ∈ known.map aux_bfsNamedEdge)


lemma aux_bfs_named_known_initial {n : ℕ} (r : Fin n × Fin n) :
    aux_bfsNamedKnown (aux_bfsInitial r) (aux_bfsNamedInitial r) := by
  simp only [aux_bfsNamedKnown,aux_bfsInitial,aux_bfsNamedInitial,aux_bfsNamedKey,
    aux_bfsNamedEdge,aux_bfsEdge,List.map_cons,List.map_nil,Bool.false_eq_true,if_false,if_true]
  refine ⟨by simp, ?_,by simp⟩
  intro b i
  cases b <;> simp [eq_comm]


lemma aux_bfs_named_children_keys {n : ℕ} (v : aux_BfsNamed n) (ls : List (Fin n)) :
    (aux_bfsNamedChildren v ls).map aux_bfsNamedKey = ls.map (fun i => (!v.vertex.side,i)) := by
  change (aux_bfsNamedChildren v ls).map
    ((fun u : aux_BfsVertex n => (u.side,u.label)) ∘ aux_BfsNamed.vertex) = _
  rw [← List.map_map, aux_bfs_named_children_vertices, List.map_map]
  rfl


lemma aux_bfs_named_children_edges {n : ℕ} (v : aux_BfsNamed n) (ls : List (Fin n)) :
    (aux_bfsNamedChildren v ls).map aux_bfsNamedEdge = ls.map (aux_bfsEdge v.vertex) := by
  have he (i : Fin n) (j : ℕ) :
      aux_bfsNamedEdge (⟨aux_bfsAddressChild v.address j,
        ⟨!v.vertex.side,i,v.vertex.depth+1⟩,v.vertex⟩ : aux_BfsNamed n) = aux_bfsEdge v.vertex i := by
    cases h : v.vertex.side <;> simp [aux_bfsNamedEdge,aux_bfsEdge,h]
  simp only [aux_bfsNamedChildren, List.map_map, Function.comp_def]
  conv_rhs => rw [← List.zipIdx_map_fst 0 ls, List.map_map]
  apply List.map_congr_left
  rintro ⟨i,j⟩ _
  exact he i j


lemma aux_bfs_named_known_advance {n : ℕ} {s : aux_BfsFrontier n}
    {known : List (aux_BfsNamed n)} (h : aux_bfsNamedKnown s known)
    (v : aux_BfsNamed n) (tail : List (aux_BfsVertex n)) (C : Finset (Fin n))
    (hC : C ⊆ aux_bfsCandidates s v.vertex) :
    aux_bfsNamedKnown (aux_bfsAdvance s v.vertex tail C)
      (known ++ aux_bfsNamedChildren v (C.sort (· ≤ ·))) := by
  rw [aux_bfsNamedKnown]
  simp only [List.map_append, aux_bfs_named_children_keys, aux_bfs_named_children_edges]
  refine ⟨h.1.append ?_ ?_, ?_, ?_⟩
  · exact (Finset.sort_nodup _ _).map (fun _ _ he => (Prod.mk.inj he).2)
  · intro m hm hx
    obtain ⟨i,hi,hr⟩ := List.mem_map.mp hx
    have hs : (!v.vertex.side,i) ∈ known.map aux_bfsNamedKey := hr.symm ▸ hm
    have hc : i ∈ C := by simpa using hi
    exact (Finset.mem_sdiff.mp (hC hc)).2 ((h.2.1 _ _).mpr hs)
  · intro b i
    have he : (b,i) ∈ (C.sort (· ≤ ·)).map (fun j => (!v.vertex.side,j)) ↔
        b = !v.vertex.side ∧ i ∈ C := by
      simp [List.mem_map, Finset.mem_sort, eq_comm, and_comm]
    rw [List.mem_append, he, ← h.2.1]
    cases b <;> cases hv : v.vertex.side <;> simp [aux_bfsAdvance,hv]
  · intro e
    simp only [aux_bfsAdvance, List.mem_append]
    rw [h.2.2, aux_bfs_observe_true_iff s v.vertex C hC]
    simp only [List.mem_map, Finset.mem_sort]


lemma aux_bfs_named_replay_known {n k : ℕ} {x : (Fin n × Fin n) → Bool}
    {s t : aux_BfsFrontier n} {recs : List (aux_BfsRecord n)}
    (h : aux_bfsRecords x k s recs t)
    {q prior b : List (aux_BfsNamed n)} {a : List (aux_BfsNamedRecord n)}
    (hq : q.map aux_BfsNamed.vertex = s.queue)
    (hk : aux_bfsNamedKnown s (prior ++ q))
    (ha : aux_bfsNamedReplay recs q = some (a,b)) :
    aux_bfsNamedKnown t (prior ++ a.map aux_BfsNamedRecord.parent ++ b) := by
  induction h generalizing q prior a b with
  | nil =>
    simp only [aux_bfsNamedReplay, Option.some.injEq, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl,rfl⟩
    simpa using hk
  | @step s t v tail recs he hv hr ih =>
    cases q with
    | nil => simp [he] at hq
    | cons w q =>
      have ⟨hw,hq⟩ : w.vertex = v ∧ q.map aux_BfsNamed.vertex = tail := by simpa [he] using hq
      subst v
      let C := aux_bfsChildren s w.vertex x
      let q' := q ++ aux_bfsNamedChildren w (C.sort (· ≤ ·))
      have hq' : q'.map aux_BfsNamed.vertex = (aux_bfsAdvance s w.vertex tail C).queue := by
        rw [show q' = _ from rfl, List.map_append, aux_bfs_named_children_vertices, hq]
        rfl
      have hk' : aux_bfsNamedKnown (aux_bfsAdvance s w.vertex tail C) ((prior ++ [w]) ++ q') := by
        simpa [q',List.append_assoc] using
          aux_bfs_named_known_advance hk w tail C (Finset.filter_subset _ _)
      change (aux_bfsNamedReplay recs q').map (fun o => (⟨w,C.sort (· ≤ ·)⟩::o.1,o.2)) =
        some (a,b) at ha
      cases hx : aux_bfsNamedReplay recs q' with
      | none => simp [hx] at ha
      | some result =>
        rcases result with ⟨aa,bb⟩
        have hp : (⟨w,C.sort (· ≤ ·)⟩ :: aa,bb) = (a,b) := by
          simpa [hx] using ha
        rcases Prod.mk.inj hp with ⟨rfl,rfl⟩
        simpa [List.append_assoc] using ih hq' hk' hx


abbrev aux_BfsDirected (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)


def aux_bfsOutward {n : ℕ} (v : aux_BfsVertex n) (j : Fin n) : aux_BfsDirected n :=
  if v.side then .inl (aux_bfsEdge v j) else .inr (aux_bfsEdge v j)


def aux_bfsInward {n : ℕ} (v : aux_BfsVertex n) (j : Fin n) : aux_BfsDirected n :=
  if v.side then .inr (aux_bfsEdge v j) else .inl (aux_bfsEdge v j)


lemma aux_bfs_score_relation_outward {n : ℕ} (x : Bool × (Fin n × Fin n) → ℝ)
    (A : Admissibility n) (v : aux_BfsVertex n) (p : Fin n) (e : aux_BfsDirected n) :
    aux_bfsScoreMessageRelation (aux_bfsRowsFromMarks x).1 (aux_bfsRowsFromMarks x).2 A
      (aux_bfsOutward v p) e ↔
      ∃ j, aux_bfsInward v j = e ∧ A (aux_bfsEdge v j) ∧
        x (v.side, aux_bfsEdge v j) < x (v.side, aux_bfsEdge v p) := by
  rcases e with ⟨u,w⟩ | ⟨u,w⟩ <;> cases hs : v.side <;>
    simp [aux_bfsOutward, aux_bfsInward, aux_bfsEdge, hs, aux_bfsRowsFromMarks,
      aux_bfsScoreMessageRelation, and_assoc]


lemma aux_bfs_initial_reverse {n : ℕ} (r : Fin n × Fin n) (u : aux_BfsNamed n)
    (hu : u ∈ aux_bfsNamedInitial r) :
    ∃ v ∈ aux_bfsNamedInitial r, v.vertex = u.previous ∧ v.previous = u.vertex := by
  simp only [aux_bfsNamedInitial, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨⟨(false,[]),⟨false,r.2,0⟩,⟨true,r.1,0⟩⟩,by simp [aux_bfsNamedInitial],rfl,rfl⟩
  · exact ⟨⟨(true,[]),⟨true,r.1,0⟩,⟨false,r.2,0⟩⟩,by simp [aux_bfsNamedInitial],rfl,rfl⟩


lemma aux_bfs_named_edge_cases {n : ℕ} (u : aux_BfsNamed n) (v : aux_BfsVertex n) (j : Fin n)
    (hu : aux_bfsNamedVertexOK u) (he : aux_bfsNamedEdge u = aux_bfsEdge v j) :
    (aux_bfsNamedKey u = (v.side,v.label) ∧ u.previous.label = j) ∨
      ((u.previous.side,u.previous.label) = (v.side,v.label) ∧ u.vertex.label = j) := by
  cases h₁ : u.vertex.side <;> cases h₂ : v.side <;>
    simp [aux_bfsNamedEdge,aux_bfsNamedKey,aux_bfsEdge,h₁,h₂,hu.2] at he ⊢ <;>
    tauto


lemma aux_bfs_named_neighbors {n k K : ℕ} {root : Fin n × Fin n} {t : aux_BfsFrontier n}
    {x : (Fin n × Fin n) → Bool} {g : List ℕ}
    (hr : x root = true) (ht : aux_bfsExplore k K x g.length (aux_bfsInitial root) = some t)
    (hclean : x ∉ aux_bfsCollision root k K g.length)
    {recs : List (aux_BfsRecord n)} {a : List (aux_BfsNamedRecord n)} {b : List (aux_BfsNamed n)}
    (hrecords : aux_bfsRecords x k (aux_bfsInitial root) recs t)
    (hexact : a.map aux_bfsNamedRecordErase = recs)
    (hname : aux_bfsNamedReplay recs (aux_bfsNamedInitial root) = some (a,b))
    (hknown : aux_bfsNamedKnown t (a.map aux_BfsNamedRecord.parent ++ b))
    (r : aux_BfsNamedRecord n) (hrec : r ∈ a) (j : Fin n) :
    x (aux_bfsEdge r.parent.vertex j) = true ↔ j = r.parent.previous.label ∨ j ∈ r.labels := by
  let known := a.map aux_BfsNamedRecord.parent ++ b
  let v := r.parent
  have hv : v ∈ known := List.mem_append_left _ (List.mem_map_of_mem hrec)
  have hk (u : aux_BfsNamed n) (hu : u ∈ known) :
      u.vertex.label ∈ t.seen u.vertex.side :=
    (hknown.2.1 _ _).mpr (List.mem_map_of_mem hu)
  have hinit (u : aux_BfsNamed n) (hu : u ∈ aux_bfsNamedInitial root) : aux_bfsNamedVertexOK u := by
    simp only [aux_bfsNamedInitial,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> simp [aux_bfsNamedVertexOK,aux_bfsAddressShape,aux_bfsPathMan]
  have hvalid := aux_bfs_named_replay_valid hname hinit
  have hmem := aux_bfs_named_replay_children_mem hname
  have hnd : (a.map (aux_bfsNamedKey ∘ aux_BfsNamedRecord.parent)).Nodup := by
    have h := (List.nodup_append'.mp (by simpa only [List.map_append] using hknown.1)).1
    rwa [List.map_map] at h
  constructor
  · intro h
    have hseen : j ∈ t.seen (!v.vertex.side) :=
      aux_bfs_records_neighbors_seen hrecords (aux_bfsNamedRecordErase r)
        (hexact ▸ List.mem_map_of_mem hrec) j h
    let e := aux_bfsEdge v.vertex j
    have hm : e.1 ∈ t.seen true ∧ e.2 ∈ t.seen false := by
      have hv' := hk v hv
      cases hside : v.vertex.side
      · exact ⟨by simpa [e,aux_bfsEdge,hside] using hseen,by simpa [e,aux_bfsEdge,hside] using hv'⟩
      · exact ⟨by simpa [e,aux_bfsEdge,hside] using hv',by simpa [e,aux_bfsEdge,hside] using hseen⟩
    have ht' := aux_bfs_clean_internal_true hr ht hclean hm.1 hm.2 h
    obtain ⟨u,hu,he⟩ := List.mem_map.mp ((hknown.2.2 e).mp ht')
    rcases aux_bfs_named_edge_cases u v.vertex j (hvalid u hu) he with ⟨hkey,hl⟩ | ⟨hkey,hl⟩
    · have heq : u = v := List.inj_on_of_nodup_map hknown.1 hu hv hkey
      exact Or.inl (by simpa only [heq,v] using hl.symm)
    · rcases aux_bfs_named_replay_origin hname u hu with hi | ⟨s,hs,hchild⟩
      · obtain ⟨w,hw,hvp,huv⟩ := aux_bfs_initial_reverse root u hi
        have hkey' : aux_bfsNamedKey w = aux_bfsNamedKey v := by
          dsimp [aux_bfsNamedKey]
          rw [hvp]
          exact hkey
        have heq : w = v := List.inj_on_of_nodup_map hknown.1 (hmem.1 w hw) hv hkey'
        apply Or.inl
        change j = v.previous.label
        rw [← heq,huv,hl]
      · obtain ⟨⟨u',i⟩,hi,rfl⟩ := List.mem_map.mp hchild
        have heq : s = r := List.inj_on_of_nodup_map hnd hs hrec hkey
        subst s
        exact Or.inr (hl ▸ List.fst_mem_of_mem_zipIdx hi)
  · intro h
    have hhistory := aux_bfs_explore_history_valid ht ((aux_bfs_initial_history_valid root x).mpr hr)
    apply hhistory (aux_bfsEdge v.vertex j,true)
    apply (hknown.2.2 _).mpr
    rcases h with rfl | hj
    · exact List.mem_map_of_mem hv
    · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hj
      let u : aux_BfsNamed n := ⟨aux_bfsAddressChild v.address i,
        ⟨!v.vertex.side,j,v.vertex.depth+1⟩,v.vertex⟩
      have hu : u ∈ aux_bfsNamedChildren v r.labels :=
        List.mem_map.mpr ⟨(j,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,rfl⟩
      have he : aux_bfsNamedEdge u = aux_bfsEdge v.vertex j := by
        cases hside : v.vertex.side <;> simp [u,aux_bfsNamedEdge,aux_bfsEdge,hside]
      exact List.mem_map.mpr ⟨u,hmem.2 r hrec u hu,he⟩


lemma aux_bfs_named_parent_exists {n : ℕ} {root : Fin n × Fin n} {recs : List (aux_BfsRecord n)}
    {a : List (aux_BfsNamedRecord n)} {b : List (aux_BfsNamed n)}
    (h : aux_bfsNamedReplay recs (aux_bfsNamedInitial root) = some (a,b)) :
    ∀ u ∈ a.map aux_BfsNamedRecord.parent ++ b,
      ∃ v ∈ a.map aux_BfsNamedRecord.parent ++ b, v.vertex = u.previous ∧
        (v.vertex.depth < u.vertex.depth ∨ v.address.1 ≠ u.address.1) := by
  intro u hu
  rcases aux_bfs_named_replay_origin h u hu with hi | ⟨r,hr,hd⟩
  · simp only [aux_bfsNamedInitial, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · refine ⟨⟨(false,[]),⟨false,root.2,0⟩,⟨true,root.1,0⟩⟩,?_,rfl,Or.inr (by simp)⟩
      exact (aux_bfs_named_replay_children_mem h).1 _ (by simp [aux_bfsNamedInitial])
    · refine ⟨⟨(true,[]),⟨true,root.1,0⟩,⟨false,root.2,0⟩⟩,?_,rfl,Or.inr (by simp)⟩
      exact (aux_bfs_named_replay_children_mem h).1 _ (by simp [aux_bfsNamedInitial])
  · obtain ⟨⟨j,i⟩,_,rfl⟩ := List.mem_map.mp hd
    exact ⟨r.parent,List.mem_append_left _ (List.mem_map_of_mem hr),rfl,Or.inl (Nat.lt_succ_self _)⟩


lemma aux_bfs_named_edge_injective_one_root {n : ℕ} {known : List (aux_BfsNamed n)}
    (hnd : (known.map aux_bfsNamedKey).Nodup)
    (hvalid : ∀ w ∈ known, aux_bfsNamedVertexOK w)
    (hpar : ∀ u ∈ known, ∃ v ∈ known, v.vertex = u.previous ∧
        (v.vertex.depth < u.vertex.depth ∨ v.address.1 ≠ u.address.1))
    {u v : aux_BfsNamed n} (hu : u ∈ known) (hv : v ∈ known)
    (hR : u.address.1 = v.address.1) (he : aux_bfsNamedEdge u = aux_bfsNamedEdge v) :
    u = v := by
  rcases aux_bfs_named_edge_cases u v.vertex v.previous.label (hvalid u hu) he with h | ⟨hp,hl⟩
  · exact List.inj_on_of_nodup_map hnd hu hv h.1
  · obtain ⟨u',hu',hup,ha⟩ := hpar u hu
    obtain ⟨v',hv',hvp,hb⟩ := hpar v hv
    have he₁ : u' = v := List.inj_on_of_nodup_map hnd hu' hv (by simpa [aux_bfsNamedKey,hup] using hp)
    have he₂ : v' = u := by
      apply List.inj_on_of_nodup_map hnd hv' hu
      have hs : u.previous.side = v.vertex.side := congrArg Prod.fst hp
      have hs' : v.previous.side = u.vertex.side := by
        rw [(hvalid v hv).2, ← hs, (hvalid u hu).2, Bool.not_not]
      exact Prod.ext (by simpa [aux_bfsNamedKey,hvp] using hs') (by simpa [hvp,aux_bfsNamedKey] using hl.symm)
    have hlt : v.vertex.depth < u.vertex.depth := (he₁ ▸ ha).resolve_right (fun h => h hR.symm)
    have hgt : u.vertex.depth < v.vertex.depth := (he₂ ▸ hb).resolve_right (fun h => h hR)
    exact (Nat.lt_asymm hlt hgt).elim


def aux_bfsNamedMark {n : ℕ} (x : Bool × (Fin n × Fin n) → ℝ) (v : aux_BfsNamed n) :
    ℝ × ℝ :=
  (x (!v.vertex.side,aux_bfsNamedEdge v), x (v.vertex.side,aux_bfsNamedEdge v))


def aux_bfsNamedOutgoing {n : ℕ} (v : aux_BfsNamed n) : aux_BfsDirected n :=
  aux_bfsOutward v.vertex v.previous.label


lemma aux_bfs_child_marks {n : ℕ} (x : Bool × (Fin n × Fin n) → ℝ)
    (v w : aux_BfsNamed n) (hside : w.vertex.side = !v.vertex.side)
    (hprevious : w.previous = v.vertex) :
    (aux_bfsNamedMark x w).1 = x (v.vertex.side,aux_bfsEdge v.vertex w.vertex.label) ∧
    aux_bfsNamedOutgoing w = aux_bfsInward v.vertex w.vertex.label := by
  cases h : v.vertex.side <;>
    simp [aux_bfsNamedMark,aux_bfsNamedEdge,aux_bfsEdge,aux_bfsNamedOutgoing,
      aux_bfsOutward,aux_bfsInward,hprevious,hside,h]


lemma aux_bfs_named_local_message {n : ℕ} (x : Bool × (Fin n × Fin n) → ℝ)
    (A : Admissibility n) (v : aux_BfsNamed n) (q : ℕ) (child : Fin q → aux_BfsNamed n)
    (hchild : ∀ i, (child i).vertex.side = !v.vertex.side ∧ (child i).previous = v.vertex)
    (hneigh : ∀ j, A (aux_bfsEdge v.vertex j) ↔ j = v.previous.label ∨
      ∃ i, (child i).vertex.label = j) (e : aux_BfsDirected n) :
    aux_bfsScoreMessageRelation (aux_bfsRowsFromMarks x).1 (aux_bfsRowsFromMarks x).2 A
      (aux_bfsNamedOutgoing v) e ↔
      ∃ i, aux_bfsNamedOutgoing (child i) = e ∧
        (aux_bfsNamedMark x (child i)).1 < (aux_bfsNamedMark x v).2 := by
  rw [aux_bfsNamedOutgoing, aux_bfs_score_relation_outward]
  constructor
  · rintro ⟨j,he,hj,hx⟩
    rcases (hneigh j).mp hj with rfl | ⟨i,rfl⟩
    · exact (lt_irrefl _ hx).elim
    · obtain ⟨hm,hd⟩ := aux_bfs_child_marks x v (child i) (hchild i).1 (hchild i).2
      exact ⟨i,hd.trans he,hm.symm ▸ hx⟩
  · rintro ⟨i,he,hx⟩
    obtain ⟨hm,hd⟩ := aux_bfs_child_marks x v (child i) (hchild i).1 (hchild i).2
    exact ⟨(child i).vertex.label, hd.symm.trans he, (hneigh _).mpr (Or.inr ⟨i,rfl⟩),hm ▸ hx⟩

/- L_bfs_fixed_depth: the truncated shape limit for arbitrary market-size sequences. -/


lemma aux_bfs_p_tendsto_zero_seq {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {p : ℕ → unitInterval} {c : ℝ}
    (hc : Tendsto (fun i => (ns i : ℝ)*(p i : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun i => (p i : ℝ)) atTop (𝓝 0) := by
  have invlim := (tendsto_natCast_atTop_atTop.comp hns : Tendsto (fun i => (ns i : ℝ)) atTop atTop).inv_tendsto_atTop
  have h := hc.mul invlim
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hns.eventually_ge_atTop 1] with i hi
  have hn : (ns i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change ((ns i : ℝ)*(p i : ℝ))*(ns i : ℝ)⁻¹ = (p i : ℝ)
  field_simp


lemma aux_bfs_binomial_shifted_sub_limit_seq {p : ℕ → unitInterval} {c : ℝ} {N ns : ℕ → ℕ}
    (hns : Tendsto ns atTop atTop) (K : ℕ) (hp : Tendsto (fun n : ℕ => (ns n : ℝ) * (p n : ℝ)) atTop (𝓝 c))
    (hN : ∀ᶠ n in atTop, ns n - K ≤ N n ∧ N n ≤ ns n) :
    Tendsto (fun n => (N n : ℝ) * (p n : ℝ)) atTop (𝓝 c) := by
  have hp' := aux_bfs_p_tendsto_zero_seq hns hp
  have hgap : Tendsto (fun n : ℕ => ((ns n : ℝ) - (N n : ℝ)) * (p n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ => (K : ℝ) * (p n : ℝ)) atTop (𝓝 0) by simpa using hp'.const_mul (K : ℝ)) ?_ ?_
    · filter_upwards [hN] with n hn
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn.2)) (p n).2.1
    · filter_upwards [hN] with n hn
      have h : ns n ≤ N n + K := by omega
      have h' : (ns n : ℝ) ≤ (N n : ℝ) + (K : ℝ) := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_right (by linarith) (p n).2.1
  convert hp.sub hgap using 1
  · funext n
    ring
  · rw [sub_zero]


open Asymptotics in
lemma aux_bfs_binomial_shifted_limit_seq {p : ℕ → unitInterval} {c : ℝ} {N ns : ℕ → ℕ}
    (hns : Tendsto ns atTop atTop) (K j : ℕ) (hp : Tendsto (fun n : ℕ => (ns n : ℝ) * (p n : ℝ)) atTop (𝓝 c))
    (hN : ∀ᶠ n in atTop, ns n - K ≤ N n ∧ N n ≤ ns n) :
    Tendsto (fun n => (N n).choose j * (p n : ℝ)^j * (1 - (p n : ℝ))^(N n - j))
      atTop (𝓝 (Real.exp (-c) * c^j / j.factorial)) := by
  have hp' := aux_bfs_p_tendsto_zero_seq hns hp
  have hNp := aux_bfs_binomial_shifted_sub_limit_seq hns K hp hN
  have hNtop : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hN, hns.eventually_ge_atTop (a + K)] with n hn ha
    omega
  have hchoose : Tendsto (fun n => (N n).choose j * (p n : ℝ)^j) atTop
      (𝓝 (c^j / j.factorial)) := by
    have he : (fun n => (N n).choose j * (p n : ℝ)^j) ~[atTop]
        (fun n => ((N n : ℝ) * (p n : ℝ))^j / j.factorial) := calc
      _ ~[atTop] (fun n => ((N n : ℝ)^j / j.factorial) * (p n : ℝ)^j) :=
        ((isEquivalent_choose j).comp_tendsto hNtop).mul IsEquivalent.refl
      _ ~[atTop] _ := EventuallyEq.isEquivalent (.of_eq (by ext n; rw [mul_pow]; ring))
    exact he.tendsto_nhds_iff.mpr ((hNp.pow j).div_const _)
  have hNj : Tendsto (fun n => ((N n - j : ℕ) : ℝ) * (p n : ℝ)) atTop (𝓝 c) :=
    aux_bfs_binomial_shifted_sub_limit_seq hns (K + j) hp (by
      filter_upwards [hN] with n hn
      omega)
  have hbase : Tendsto (fun n => 1 - (p n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp'
  have hlog : Tendsto (fun n => ((N n - j : ℕ) : ℝ) * Real.log (1 - (p n : ℝ))) atTop
      (𝓝 (-c)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [div_one, neg_div] using hNj.neg.div hbase one_ne_zero) hNj.neg ?_ ?_
    · filter_upwards [hp'.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
      have ha : 0 < 1 - (p n : ℝ) := sub_pos.mpr hn
      have hl := Real.one_sub_inv_le_log_of_pos ha
      have he : 1 - (1 - (p n : ℝ))⁻¹ = -(p n : ℝ) / (1 - (p n : ℝ)) := by
        field_simp
        ring
      rw [he] at hl
      change -((N n - j : ℕ) * (p n : ℝ)) / (1 - (p n : ℝ)) ≤ _
      rw [← mul_neg, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    · filter_upwards [hp'.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
      have hl := Real.log_le_sub_one_of_pos (sub_pos.mpr hn)
      change _ ≤ -((N n - j : ℕ) * (p n : ℝ))
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpow : Tendsto (fun n => (1 - (p n : ℝ))^(N n - j)) atTop (𝓝 (Real.exp (-c))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
    filter_upwards [hp'.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
    exact (Real.exp_nat_mul _ _).trans (congrArg (fun x : ℝ => x^(N n-j))
      (Real.exp_log (sub_pos.mpr hn)))
  rw [mul_div_assoc, mul_comm]
  exact hchoose.mul hpow



lemma aux_bfs_truncated_law_seq {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (k K : ℕ) (g : List ℕ) {t : aux_BfsShapeState}
    (hshape : aux_bfsReplay k K g aux_bfsInitialShape = some t) (hK : 2 ≤ K)
    (p : ℕ → unitInterval) (r : ∀ n : ℕ, Fin (ns n) × Fin (ns n)) (c : NNReal) (hc : 0 < c)
    (hp : Tendsto (fun n : ℕ => (ns n : ℝ) * (p n : ℝ)) atTop (𝓝 (c : ℝ))) :
    Tendsto (fun n => aux_bfsRootLaw (p n) (r n)
      (aux_bfsShapeEvent (r n) k K g \ aux_bfsCollision (r n) k K g.length)) atTop
      (𝓝 (aux_poissonBfsLaw c (aux_poissonBfsShape k K g))) := by
  have hp0 := aux_bfs_p_tendsto_zero_seq hns hp
  have hppos : ∀ᶠ n in atTop, 0 < (p n : ℝ) := by
    filter_upwards [(tendsto_order.1 hp).1 0 (show (0 : ℝ) < (c : ℝ) from hc)] with n hn
    exact pos_of_mul_pos_right hn (Nat.cast_nonneg _)
  have hbin : Tendsto (fun n => ∏ i ∈ Finset.range g.length,
      ProbabilityTheory.binomial (aux_bfsShapeTrials k K g i (ns n)) (p n) {g[i]?.getD 0})
      atTop (𝓝 (∏ i ∈ Finset.range g.length, ProbabilityTheory.poissonMeasure c {g[i]?.getD 0})) := by
    refine ENNReal.tendsto_finsetProd_of_ne_top _ (fun i hi => ?_) (fun _ _ => measure_ne_top _ _)
    have hlim := aux_bfs_binomial_shifted_limit_seq hns K (g[i]?.getD 0) hp
      (Eventually.of_forall fun n => aux_bfs_shape_trials_bounds hshape (Finset.mem_range.mp hi) (ns n))
    simpa only [Function.comp_def, ProbabilityTheory.binomial_singleton, ProbabilityTheory.poissonMeasure_singleton]
      using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hraw : Tendsto (fun n => aux_bfsRootLaw (p n) (r n) (aux_bfsShapeEvent (r n) k K g))
      atTop (𝓝 (aux_poissonBfsLaw c (aux_poissonBfsShape k K g))) := by
    rw [aux_poisson_bfs_shape_mass]
    refine hbin.congr' ?_
    filter_upwards [hppos] with n hn
    exact (aux_bfs_shape_product (p n) hn (r n) k K g hshape hK).symm
  have hz : Tendsto (fun n => (K : ENNReal)^2 * ENNReal.ofReal (p n : ℝ)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp0
    simpa [Function.comp_def] using ENNReal.Tendsto.const_mul
      (show Tendsto (fun n => ENNReal.ofReal (p n : ℝ)) atTop (𝓝 0) by simpa [Function.comp_def] using h)
      (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top K)))
  apply aux_bfs_shape_sdiff_limit _ _ _ _ _ (fun _ => MeasurableSet.of_discrete) _ hz hraw
  filter_upwards [hppos] with n hn
  exact aux_bfs_explore_collision_cap (p n) hn (r n) k K g.length


lemma aux_poisson_message_eq_local_bounds {E : Type*} (R : E → E → Prop)
    (F : List ℕ → E) (X : List ℕ → ℝ × ℝ × ℕ)
    (Q : List ℕ → Prop)
    (hchildren : ∀ a i, Q a → i < (X a).2.2 → Q (a ++ [i]))
    (k : ℕ) (a : List ℕ) (ha : Q a)
    (hlocal : ∀ s, Q s → s.length < a.length+k → ∀ e, R (F s) e ↔
      ∃ i, i < (X s).2.2 ∧ F (s ++ [i]) = e ∧ (X (s ++ [i])).1 < (X s).2.1) :
    ((aux_messageBounds R k).1 (F a) ↔
      aux_poissonTreeMessage (fun s => X (a++s)) k false = true) ∧
    ((aux_messageBounds R k).2 (F a) ↔
      aux_poissonTreeMessage (fun s => X (a++s)) k true = true) := by
  classical
  induction k generalizing a with
  | zero => simp [aux_messageBounds,aux_poissonTreeMessage]
  | succ k ih =>
    have hc (i : ℕ) (hi : i < (X a).2.2) := ih (a ++ [i]) (hchildren a i ha hi)
      (fun s hs hl => hlocal s hs (by simpa [List.length_append, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hl))
    have hr := hlocal a ha (by omega)
    simp only [aux_messageBounds, aux_messageUpdate, aux_poissonTreeMessage,
      Bool.not_false, Bool.not_true]
    have he (i : ℕ) : (fun s : List ℕ => X (a ++ i :: s)) =
        fun s => X ((a ++ [i]) ++ s) := by
      funext s
      simp [List.append_assoc]
    simp only [List.append_nil, decide_eq_true_eq]
    simp_rw [he]
    constructor
    · constructor
      · intro h i hi ⟨hs,hx⟩
        exact h (F (a++[i])) ((hr _).mpr ⟨i,hi,rfl,hs⟩) ((hc i hi).2.mpr hx)
      · intro h e he' hx
        obtain ⟨i,hi,rfl,hs⟩ := (hr _).mp he'
        exact h i hi ⟨hs,(hc i hi).2.mp hx⟩
    · constructor
      · intro h i hi ⟨hs,hx⟩
        exact h (F (a++[i])) ((hr _).mpr ⟨i,hi,rfl,hs⟩) ((hc i hi).1.mpr hx)
      · intro h e he' hx
        obtain ⟨i,hi,rfl,hs⟩ := (hr _).mp he'
        exact h i hi ⟨hs,(hc i hi).1.mp hx⟩


def aux_bfsDepthOrdered (q : List ℕ) : Prop :=
  q.Pairwise (fun a b => a ≤ b ∧ b ≤ a+1)


lemma aux_bfs_depth_ordered_advance {d : ℕ} {q : List ℕ} (h : aux_bfsDepthOrdered (d::q))
    (j : ℕ) : aux_bfsDepthOrdered (q ++ List.replicate j (d+1)) := by
  unfold aux_bfsDepthOrdered at h ⊢
  obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
  refine List.pairwise_append.mpr ⟨h₂, ?_, ?_⟩
  · induction j with
    | zero => simp
    | succ j ih => simp [List.replicate_succ, ih]
  · intro a ha b hb
    have he : b = d+1 := List.eq_of_mem_replicate hb
    subst b
    exact ⟨(h₁ a ha).2, Nat.add_le_add_right (h₁ a ha).1 1⟩


lemma aux_bfs_depth_ordered_head {d k : ℕ} {q : List ℕ} (h : aux_bfsDepthOrdered (d::q))
    (hd : k ≤ d) :
    ∀ j ∈ d::q, k ≤ j := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact hd
  · exact hd.trans ((List.pairwise_cons.mp h).1 j hj).1


lemma aux_poisson_generation_append_child {N : List ℕ → ℕ} {a : List ℕ} {i : ℕ} :
    a ++ [i] ∈ aux_poissonGeneration N (a.length+1) ↔
      a ∈ aux_poissonGeneration N a.length ∧ i < N a := by
  induction a generalizing N with
  | nil => simp [aux_poissonGeneration]
  | cons j a ih =>
    simp only [List.cons_append, List.length_cons, aux_poisson_generation_mem, ih]
    tauto


lemma aux_poisson_tree_message_local {X Y : List ℕ → ℝ × ℝ × ℕ} {k : ℕ}
    (h : ∀ a ∈ aux_poissonTree (fun a => (X a).2.2) k,
      (X a).1 = (Y a).1 ∧ (X a).2.1 = (Y a).2.1 ∧
        (a.length < k → (X a).2.2 = (Y a).2.2)) (b : Bool) :
    aux_poissonTreeMessage X k b = aux_poissonTreeMessage Y k b := by
  classical
  induction k generalizing X Y b with
  | zero => rfl
  | succ k ih =>
    have hr : [] ∈ aux_poissonTree (fun a => (X a).2.2) (k+1) :=
      aux_poisson_tree_mem.mpr ⟨by simp, by simp [aux_poissonGeneration]⟩
    have hN := (h [] hr).2.2 (by simp)
    have hs (i : ℕ) (hi : i < (X []).2.2) (s : List ℕ)
        (hm : s ∈ aux_poissonTree (fun a => (X (i::a)).2.2) k) :
        i::s ∈ aux_poissonTree (fun a => (X a).2.2) (k+1) := by
      obtain ⟨hd,hg⟩ := aux_poisson_tree_mem.mp hm
      exact aux_poisson_tree_mem.mpr ⟨Nat.succ_le_succ hd,aux_poisson_generation_mem.mpr ⟨hi,hg⟩⟩
    simp only [aux_poissonTreeMessage]
    apply decide_eq_decide.mpr
    rw [← hN, (h [] hr).2.1]
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    have he := ih (X := fun s => X (i::s)) (Y := fun s => Y (i::s))
      (fun s hm => ⟨(h (i::s) (hs i hi s hm)).1, (h (i::s) (hs i hi s hm)).2.1,
        fun hs' => (h (i::s) (hs i hi s hm)).2.2 (by simpa using Nat.succ_lt_succ hs')⟩) (!b)
    rw [he, (h [i] (hs i hi [] (aux_poisson_tree_mem.mpr ⟨by simp,by simp [aux_poissonGeneration]⟩))).1]


lemma aux_bfs_address_replay_ok {g : List ℕ} {done q a b : List aux_BfsAddress}
    (hq : aux_bfsAddressesOK done q) (h : aux_bfsAddressReplay g q = some (a,b)) :
    aux_bfsAddressesOK (done ++ a) b := by
  induction g generalizing done q a b with
  | nil =>
    simp only [aux_bfsAddressReplay, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simpa using hq
  | cons j g ih =>
    cases q with
    | nil => simp [aux_bfsAddressReplay] at h
    | cons v q =>
      cases he : aux_bfsAddressReplay g (q ++ aux_bfsAddressChildren v j) with
      | none => simp [aux_bfsAddressReplay,he] at h
      | some out =>
        rcases out with ⟨a',b'⟩
        simp only [aux_bfsAddressReplay, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        simpa [List.append_assoc] using ih (aux_bfs_addresses_advance_ok hq j) he


lemma aux_bfs_address_replay_children_mem {N : aux_BfsAddress → ℕ}
    {g : List ℕ} {q a b : List aux_BfsAddress}
    (h : aux_bfsAddressReplay g q = some (a,b)) (hN : a.map N = g) :
    (∀ v ∈ q, v ∈ a ++ b) ∧
      ∀ v ∈ a, ∀ w ∈ aux_bfsAddressChildren v (N v), w ∈ a ++ b := by
  induction g generalizing q a b with
  | nil =>
    simp only [aux_bfsAddressReplay, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | cons j g ih =>
    cases q with
    | nil => simp [aux_bfsAddressReplay] at h
    | cons v q =>
      cases he : aux_bfsAddressReplay g (q ++ aux_bfsAddressChildren v j) with
      | none => simp [aux_bfsAddressReplay,he] at h
      | some out =>
        rcases out with ⟨a',b'⟩
        simp only [aux_bfsAddressReplay, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        simp only [List.map_cons,List.cons.injEq] at hN
        obtain ⟨hj,hNtail⟩ := hN
        subst j
        obtain ⟨hold,hnew⟩ := ih he hNtail
        constructor
        · intro v' hv'
          rcases List.mem_cons.mp hv' with rfl | hv'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hold v' (List.mem_append_left _ hv'))
        · intro v' hv' w hw
          rcases List.mem_cons.mp hv' with rfl | hv'
          · exact List.mem_cons_of_mem _ (hold w (List.mem_append_right _ hw))
          · exact List.mem_cons_of_mem _ (hnew v' hv' w hw)


lemma aux_bfs_address_replay_deterministic {N : aux_BfsAddress → ℕ} {k : ℕ}
    {g₁ g₂ : List ℕ} {q a₁ a₂ b₁ b₂ : List aux_BfsAddress}
    (h₁ : aux_bfsAddressReplay g₁ q = some (a₁,b₁)) (h₂ : aux_bfsAddressReplay g₂ q = some (a₂,b₂))
    (hN₁ : a₁.map N = g₁) (hN₂ : a₂.map N = g₂)
    (ha₁ : ∀ v ∈ a₁, v.2.length < k) (ha₂ : ∀ v ∈ a₂, v.2.length < k)
    (hb₁ : ∀ v ∈ b₁, k ≤ v.2.length) (hb₂ : ∀ v ∈ b₂, k ≤ v.2.length) :
    g₁ = g₂ := by
  induction g₁ generalizing g₂ q a₁ a₂ b₁ b₂ with
  | nil =>
    simp only [aux_bfsAddressReplay,Option.some.injEq,Prod.mk.injEq] at h₁
    rcases h₁ with ⟨rfl,rfl⟩
    cases g₂ with
    | nil => rfl
    | cons j g =>
      cases q with
      | nil => simp [aux_bfsAddressReplay] at h₂
      | cons v qs =>
        cases he : aux_bfsAddressReplay g (qs ++ aux_bfsAddressChildren v j) with
        | none => simp [aux_bfsAddressReplay,he] at h₂
        | some out =>
          rcases out with ⟨a,b⟩
          simp only [aux_bfsAddressReplay, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h₂
          rcases h₂ with ⟨rfl,rfl⟩
          exact ((not_lt_of_ge (hb₁ v List.mem_cons_self)) (ha₂ v List.mem_cons_self)).elim
  | cons j₁ g₁ ih =>
    cases q with
    | nil => simp [aux_bfsAddressReplay] at h₁
    | cons v qs =>
      cases he₁ : aux_bfsAddressReplay g₁ (qs ++ aux_bfsAddressChildren v j₁) with
      | none => simp [aux_bfsAddressReplay,he₁] at h₁
      | some out₁ =>
        rcases out₁ with ⟨a,b⟩
        simp only [aux_bfsAddressReplay, he₁, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h₁
        rcases h₁ with ⟨rfl,rfl⟩
        cases g₂ with
        | nil =>
          simp only [aux_bfsAddressReplay,Option.some.injEq,Prod.mk.injEq] at h₂
          rcases h₂ with ⟨rfl,rfl⟩
          exact ((not_lt_of_ge (hb₂ v List.mem_cons_self)) (ha₁ v List.mem_cons_self)).elim
        | cons j₂ g₂ =>
          cases he₂ : aux_bfsAddressReplay g₂ (qs ++ aux_bfsAddressChildren v j₂) with
          | none => simp [aux_bfsAddressReplay,he₂] at h₂
          | some out₂ =>
            rcases out₂ with ⟨a',b'⟩
            simp only [aux_bfsAddressReplay, he₂, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h₂
            rcases h₂ with ⟨rfl,rfl⟩
            simp only [List.map_cons,List.cons.injEq] at hN₁ hN₂
            obtain ⟨hj₁,hN₁'⟩ := hN₁
            obtain ⟨hj₂,hN₂'⟩ := hN₂
            subst j₁
            subst j₂
            exact congrArg (List.cons (N v)) (ih he₁ he₂ hN₁' hN₂' 
              (fun w hw => ha₁ w (List.mem_cons_of_mem _ hw))
              (fun w hw => ha₂ w (List.mem_cons_of_mem _ hw)) hb₁ hb₂)


lemma aux_bfs_address_children_depths (v : aux_BfsAddress) (n : ℕ) :
    (aux_bfsAddressChildren v n).map (fun a => a.2.length) =
      List.replicate n (v.2.length+1) := by
  simp [aux_bfsAddressChildren, aux_bfsAddressChild, List.map_map, Function.comp_def]


def aux_bfsAddressReach (N : aux_BfsAddress → ℕ) (k : ℕ) : Finset aux_BfsAddress :=
  (aux_poissonTree (fun a => N (false,a)) k).map ⟨fun a => (false,a), fun _ _ h => congrArg Prod.snd h⟩ ∪
  (aux_poissonTree (fun a => N (true,a)) k).map ⟨fun a => (true,a), fun _ _ h => congrArg Prod.snd h⟩


lemma aux_bfs_address_reach_mem (N : aux_BfsAddress → ℕ) (k : ℕ) (a : aux_BfsAddress) :
    a ∈ aux_bfsAddressReach N k ↔
      a.2.length ≤ k ∧ a.2 ∈ aux_poissonGeneration (fun b => N (a.1,b)) a.2.length := by
  rcases a with ⟨b,a⟩
  rw [aux_bfsAddressReach, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  change ((∃ x ∈ aux_poissonTree (fun v => N (false,v)) k, (false,x) = (b,a)) ∨
    (∃ x ∈ aux_poissonTree (fun v => N (true,v)) k, (true,x) = (b,a))) ↔ _
  cases b <;> simp [aux_poisson_tree_mem]


lemma aux_bfs_poisson_replay_exists (N : aux_BfsAddress → ℕ) (k : ℕ)
    (done q : List aux_BfsAddress) (hOK : aux_bfsAddressesOK done q)
    (hR : ∀ v ∈ done ++ q, v ∈ aux_bfsAddressReach N k)
    (hord : aux_bfsDepthOrdered (q.map (fun a => a.2.length))) :
    ∃ g a b, aux_bfsAddressReplay g q = some (a,b) ∧
      a.map N = g ∧ (∀ v ∈ a, v.2.length < k) ∧ (∀ v ∈ b, k ≤ v.2.length) := by
  classical
  let W := aux_bfsAddressReach N k
  generalize hm : W.card-done.length = m
  induction m using Nat.strong_induction_on generalizing done q with
  | ind m ih =>
    cases q with
    | nil => exact ⟨[],[],[],rfl,rfl,by simp,by simp⟩
    | cons v q =>
      by_cases hk : v.2.length < k
      · let j := N v
        let q' := q ++ aux_bfsAddressChildren v j
        have hOK' : aux_bfsAddressesOK (done ++ [v]) q' := aux_bfs_addresses_advance_ok hOK j
        have hR' (u : aux_BfsAddress) (hu : u ∈ (done ++ [v]) ++ q') : u ∈ W := by
          have hu' : u ∈ (done ++ v :: q) ++ aux_bfsAddressChildren v j := by
            simpa [q', List.append_assoc] using hu
          rcases List.mem_append.mp hu' with hu' | hu'
          · exact hR u hu'
          · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu'
            have hv := (aux_bfs_address_reach_mem N k v).mp (hR v (List.mem_append_right _ List.mem_cons_self))
            exact (aux_bfs_address_reach_mem _ _ _).mpr
              ⟨by simpa [aux_bfsAddressChild] using hk,
                by simpa [aux_bfsAddressChild] using
                  (aux_poisson_generation_append_child).mpr ⟨hv.2,List.mem_range.mp hi⟩⟩
        have hq' : aux_bfsDepthOrdered (q'.map (fun a => a.2.length)) := by
          rw [List.map_append, aux_bfs_address_children_depths]
          exact aux_bfs_depth_ordered_advance hord j
        have hle : (done ++ [v]).length ≤ W.card := by
          have hnd : (done ++ [v]).Nodup := (List.nodup_append'.mp hOK'.1).1
          rw [← List.toFinset_card_of_nodup hnd]
          exact Finset.card_le_card (fun u hu => hR' u (List.mem_append_left _ (List.mem_toFinset.mp hu)))
        obtain ⟨g,a,b,hr,hN,ha,hb⟩ := ih (W.card-(done++[v]).length) (by
          rw [← hm]
          simp only [List.length_append,List.length_singleton] at hle ⊢
          omega) (done++[v]) q' hOK' hR' hq' rfl
        refine ⟨j::g,v::a,b,?_,by simp [j,hN], by simpa [hk] using ha,hb⟩
        change (aux_bfsAddressReplay g q').map (fun out => (v::out.1,out.2)) = _
        simp [hr]
      · refine ⟨[],[],v::q,rfl,rfl,by simp,fun u hu => ?_⟩
        exact aux_bfs_depth_ordered_head hord (Nat.le_of_not_lt hk) _ (List.mem_map_of_mem (f := fun a : aux_BfsAddress => a.2.length) hu)


lemma aux_bfs_address_replay_to_shape {k K : ℕ} {g : List ℕ} {q a b : List aux_BfsAddress}
    {s : aux_BfsShapeState} (hq : q.map aux_bfsAddressShape = s.queue)
    (h : aux_bfsAddressReplay g q = some (a,b)) (hdepth : ∀ v ∈ a, v.2.length < k)
    (hK : s.seen true + s.seen false + g.sum ≤ K) :
    ∃ t, aux_bfsReplay k K g s = some t ∧ t.queue = b.map aux_bfsAddressShape := by
  induction g generalizing q a b s with
  | nil =>
    simp only [aux_bfsAddressReplay, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    refine ⟨s,?_,hq.symm⟩
    simpa only [aux_bfsReplay, List.sum_nil, Nat.add_zero, if_pos] using
      (show (if s.seen true + s.seen false ≤ K then some s else none) = some s by
        rw [if_pos (by simpa using hK)])
  | cons j g ih =>
    cases q with
    | nil => simp [aux_bfsAddressReplay] at h
    | cons v q =>
      cases he : aux_bfsAddressReplay g (q ++ aux_bfsAddressChildren v j) with
      | none => simp [aux_bfsAddressReplay,he] at h
      | some u =>
        rcases u with ⟨a',b'⟩
        simp only [aux_bfsAddressReplay,he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        let s' := aux_bfsShapeAdvance s (aux_bfsAddressShape v) (q.map aux_bfsAddressShape) j
        have hs' : (q ++ aux_bfsAddressChildren v j).map aux_bfsAddressShape = s'.queue := by
          simp [s',aux_bfsShapeAdvance,aux_bfs_address_children_shapes]
        have hc : s'.seen true + s'.seen false = s.seen true + s.seen false + j := by
          cases hv : (aux_bfsAddressShape v).1 <;> simp [s', aux_bfsShapeAdvance,hv] <;> omega
        obtain ⟨t,ht,htq⟩ := ih hs' he (fun u hu => hdepth u (List.mem_cons_of_mem _ hu))
          (by rw [hc]; simpa [List.sum_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hK)
        have hc₀ : s.seen true + s.seen false ≤ K := by simp [List.sum_cons] at hK; omega
        have hv : (aux_bfsAddressShape v).2 < k := hdepth v List.mem_cons_self
        exact ⟨t,by simpa [aux_bfsReplay,hc₀,← hq,hv,s'] using ht,htq⟩


def aux_bfsAddressRoots : List aux_BfsAddress := [(true,[]),(false,[])]


structure aux_BfsGoodWord (k : ℕ) where
  word : List ℕ
  processed : List aux_BfsAddress
  frontier : List aux_BfsAddress
  replay : aux_bfsAddressReplay word aux_bfsAddressRoots = some (processed,frontier)
  interior : ∀ v ∈ processed, v.2.length < k
  boundary : ∀ v ∈ frontier, k ≤ v.2.length


lemma aux_bfs_good_word_injective (k : ℕ) : Function.Injective (@aux_BfsGoodWord.word k) := by
  rintro ⟨g,a,b,ha,hi,hb⟩ ⟨g',a',b',ha',hi',hb'⟩ hh
  change g = g' at hh
  subst g'
  rw [ha] at ha'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ha')
  rfl


lemma aux_bfs_address_replay_length {g : List ℕ} {q a b : List aux_BfsAddress}
    (h : aux_bfsAddressReplay g q = some (a,b)) : a.length = g.length := by
  induction g generalizing q a b with
  | nil =>
    simp only [aux_bfsAddressReplay,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  | cons j g ih =>
    cases q with
    | nil => simp [aux_bfsAddressReplay] at h
    | cons v qs =>
      cases he : aux_bfsAddressReplay g (qs ++ aux_bfsAddressChildren v j) with
      | none => simp [aux_bfsAddressReplay,he] at h
      | some res =>
        rcases res with ⟨a',b'⟩
        simp only [aux_bfsAddressReplay,he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        simp [ih he]


def aux_bfsShapeDegrees {k : ℕ} (s : aux_BfsGoodWord k) (a : aux_BfsAddress) : ℕ :=
  (s.word[s.processed.idxOf a]?).getD 0


lemma aux_bfs_good_word_nodup {k : ℕ} (s : aux_BfsGoodWord k) :
    (s.processed ++ s.frontier).Nodup := by
  simpa using (aux_bfs_address_replay_ok aux_bfs_addresses_initial_ok s.replay).1


lemma aux_bfs_shape_degree_map {k : ℕ} (s : aux_BfsGoodWord k) :
    s.processed.map (aux_bfsShapeDegrees s) = s.word := by
  have hlen := aux_bfs_address_replay_length s.replay
  have hn := (List.nodup_append'.mp (aux_bfs_good_word_nodup s)).1
  apply List.ext_getElem (by simpa using hlen)
  intro i hi hj
  rw [List.getElem_map]
  simp only [aux_bfsShapeDegrees, hn.idxOf_getElem]
  rw [List.getElem?_eq_getElem hj]
  rfl


lemma aux_bfs_shape_degrees_eq {k : ℕ} (s : aux_BfsGoodWord k) (N : aux_BfsAddress → ℕ)
    (hN : s.processed.map N = s.word) {a : aux_BfsAddress} (ha : a ∈ s.processed) :
    aux_bfsShapeDegrees s a = N a := by
  simp [aux_bfsShapeDegrees, ← hN, List.getElem?_idxOf ha]


lemma aux_infinite_pi_prod_assemble {I A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : I → Measure A) (ν : I → Measure B)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow A B I).symm
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν))
      (Measure.infinitePi fun i => (μ i).prod (ν i)) := by
  classical
  let e := (MeasurableEquiv.arrowProdEquivProdArrow A B I).symm
  refine ⟨e.measurable, Measure.eq_infinitePi _ ?_⟩
  intro s U hU
  let P (x : I → A) (i : s) := x i
  let Q (x : I → B) (i : s) := x i
  let V : Set (s → A × B) := Set.univ.pi (fun i => U i)
  have hP : MeasurePreserving P (Measure.infinitePi μ) (Measure.pi fun i : s => μ i) := by
    refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,?_⟩
    exact Measure.infinitePi_map_restrict μ
  have hQ : MeasurePreserving Q (Measure.infinitePi ν) (Measure.pi fun i : s => ν i) := by
    refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,?_⟩
    exact Measure.infinitePi_map_restrict ν
  have hF := (MeasurePreserving.symm _
    (measurePreserving_arrowProdEquivProdArrow A B s (fun i => μ i) (fun i => ν i))).comp (hP.prod hQ)
  have hV : MeasurableSet V := MeasurableSet.univ_pi fun i => hU i
  have hS : MeasurableSet (Set.pi (↑s : Set I) U) := MeasurableSet.pi s.countable_toSet (fun i _ => hU i)
  let F (z : (I → A) × (I → B)) (i : s) := (z.1 i,z.2 i)
  have hpre : e ⁻¹' (Set.pi (↑s : Set I) U) = F ⁻¹' V := by
    ext z
    simp [e,F,V,Set.mem_pi,MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow]
  rw [Measure.map_apply e.measurable hS, hpre]
  change MeasurePreserving F _ _ at hF
  rw [hF.measure_preimage hV.nullMeasurableSet, show V = _ from rfl, Measure.pi_pi]
  exact Finset.prod_coe_sort s (fun i => ((μ i).prod (ν i)) (U i))


noncomputable def aux_poissonMarkLaw : Measure (aux_BfsAddress → ℝ × ℝ) :=
  Measure.infinitePi fun _ => aux_unitScore.prod aux_unitScore


noncomputable def aux_poissonAddressLaw (c : NNReal) : Measure (aux_BfsAddress → ℕ) :=
  Measure.infinitePi fun _ => ProbabilityTheory.poissonMeasure c


def aux_poissonAssembleForest (z : (aux_BfsAddress → ℝ × ℝ) × (aux_BfsAddress → ℕ)) :
    aux_BfsAddress → ℝ × ℝ × ℕ := fun a => ((z.1 a).1,(z.1 a).2,z.2 a)


lemma aux_poisson_assemble_forest_law (c : NNReal) :
    MeasurePreserving aux_poissonAssembleForest
      (aux_poissonMarkLaw.prod (aux_poissonAddressLaw c)) (aux_poissonMarkedForest c) := by
  have := aux_unitScore_probability
  let μ := aux_unitScore.prod aux_unitScore
  let ν := ProbabilityTheory.poissonMeasure c
  let e := (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℕ ≃ᵐ ℝ × ℝ × ℕ)
  have he : MeasurePreserving e (μ.prod ν) (aux_poissonNodeLaw c) :=
    measurePreserving_prodAssoc _ _ _
  have ha := aux_infinite_pi_prod_assemble (I := aux_BfsAddress) (fun _ => μ) (fun _ => ν)
  have hb : MeasurePreserving (fun z : aux_BfsAddress → (ℝ × ℝ) × ℕ => fun i => e (z i))
      (Measure.infinitePi fun _ => μ.prod ν) (aux_poissonMarkedForest c) := by
    refine ⟨measurable_pi_iff.mpr fun _ => he.measurable.comp (measurable_pi_apply _),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => he.measurable), he.map_eq]
    rfl
  exact hb.comp ha


def aux_bfsPoissonCell {k : ℕ} (s : aux_BfsGoodWord k) : Set (aux_BfsAddress → ℕ) :=
  {N | s.processed.map N = s.word}


lemma aux_bfs_poisson_cell_measurable {k : ℕ} (s : aux_BfsGoodWord k) :
    MeasurableSet (aux_bfsPoissonCell s) := by
  let : MeasurableSpace (List ℕ) := ⊤
  have hm (a : List aux_BfsAddress) : Measurable (fun (N : aux_BfsAddress → ℕ) => a.map N) := by
    induction a with
    | nil => exact measurable_const
    | cons i a ih =>
      have hc : Measurable (fun w : ℕ × List ℕ => w.1 :: w.2) := Measurable.of_discrete
      exact hc.comp ((measurable_pi_apply i).prodMk ih)
  exact hm s.processed (show MeasurableSet {s.word} by trivial)


lemma aux_bfs_poisson_cell_mass (c : NNReal) {k : ℕ} (s : aux_BfsGoodWord k) :
    aux_poissonAddressLaw c (aux_bfsPoissonCell s) =
      ∏ i ∈ Finset.range s.word.length, ProbabilityTheory.poissonMeasure c {s.word[i]?.getD 0} := by
  let J := Fin s.processed.length
  let f (i : J) : aux_BfsAddress := s.processed[i.val]
  let w (i : J) : ℕ := s.word[i.val]?.getD 0
  let V : Set (J → ℕ) := Set.univ.pi (fun i => {w i})
  have hf : Function.Injective f :=
    List.nodup_iff_injective_getElem.mp ((List.nodup_append'.mp (aux_bfs_good_word_nodup s)).1)
  have hlen := aux_bfs_address_replay_length s.replay
  have he : aux_bfsPoissonCell s = (fun (N : aux_BfsAddress → ℕ) i => N (f i)) ⁻¹' V := by
    ext N
    change s.processed.map N = s.word ↔ _
    simp only [Set.mem_preimage, V, Set.mem_univ_pi, Set.mem_singleton_iff]
    constructor
    · intro h i
      have hh := congrArg (fun l : List ℕ => l[i.val]?) h
      simpa [List.getElem?_map, List.getElem?_eq_getElem i.isLt, f, w] using congrArg (fun x : Option ℕ => x.getD 0) hh
    · intro h
      apply List.ext_getElem (by simpa using hlen)
      intro i hi hj
      have hi' : i < s.processed.length := by simpa using hi
      simpa [f,w,List.getElem?_eq_getElem hj] using h ⟨i,hi'⟩
  have hm : Measurable (fun (N : aux_BfsAddress → ℕ) i => N (f i)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmap := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : aux_BfsAddress => ProbabilityTheory.poissonMeasure c) hf
  rw [Measure.infinitePi_eq_pi (ι := J)] at hmap
  rw [he, ← Measure.map_apply hm (MeasurableSet.univ_pi (fun i => measurableSet_singleton _)),
    aux_poissonAddressLaw, hmap, Measure.pi_pi]
  change (∏ i : Fin s.processed.length, ProbabilityTheory.poissonMeasure c {s.word[i.val]?.getD 0}) = _
  exact (Fin.prod_univ_eq_prod_range
    (fun i : ℕ => ProbabilityTheory.poissonMeasure c {s.word[i]?.getD 0}) s.processed.length).trans (by rw [hlen])


lemma aux_bfs_shape_contains_poisson_tree {k : ℕ} (s : aux_BfsGoodWord k)
    (N : aux_BfsAddress → ℕ) (hN : N ∈ aux_bfsPoissonCell s) (b : Bool)
    {v : List ℕ} (hv : v ∈ aux_poissonTree (fun a => N (b,a)) k) :
    (b,v) ∈ s.processed ++ s.frontier := by
  obtain ⟨hroot,hchild⟩ := aux_bfs_address_replay_children_mem s.replay hN
  induction v using List.reverseRecOn with
  | nil => exact hroot _ (by cases b <;> simp [aux_bfsAddressRoots])
  | append_singleton v j ih =>
    obtain ⟨hl,hgen⟩ := aux_poisson_tree_mem.mp hv
    have ⟨hpar,hj⟩ := aux_poisson_generation_append_child.mp
      (by simpa using hgen : v ++ [j] ∈ aux_poissonGeneration (fun a => N (b,a)) (v.length+1))
    have hlt : v.length < k := by simp at hl; omega
    have hm := ih (aux_poisson_tree_mem.mpr ⟨hlt.le,hpar⟩)
    have hproc : (b,v) ∈ s.processed := (List.mem_append.mp hm).resolve_right
      (fun h => (not_lt_of_ge (s.boundary _ h)) hlt)
    exact hchild _ hproc _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)


abbrev aux_BfsShapeMark (k : ℕ) (s : aux_BfsGoodWord k) (b : Bool) :=
  {a : List ℕ // (b,a) ∈ s.processed ++ s.frontier}


noncomputable def aux_bfsShapeMarked {k : ℕ} (s : aux_BfsGoodWord k) (b : Bool)
    (x : aux_BfsShapeMark k s b → ℝ × ℝ) (a : List ℕ) : ℝ × ℝ × ℕ :=
  let m := if h : (b,a) ∈ s.processed ++ s.frontier then x ⟨a,h⟩ else (0,0)
  (m.1,m.2,aux_bfsShapeDegrees s (b,a))


noncomputable def aux_bfsShapeCode {k : ℕ} (s : aux_BfsGoodWord k) (b : Bool)
    (x : aux_BfsShapeMark k s b → ℝ × ℝ) : Bool × Bool :=
  (aux_poissonTreeMessage (aux_bfsShapeMarked s b x) k false,
    aux_poissonTreeMessage (aux_bfsShapeMarked s b x) k true)


lemma aux_bfs_shape_marked_measurable {k : ℕ} (s : aux_BfsGoodWord k) (b : Bool) :
    Measurable (aux_bfsShapeMarked s b) := by
  refine measurable_pi_iff.mpr fun a => ?_
  by_cases h : (b,a) ∈ s.processed ++ s.frontier
  · change Measurable (fun (x : aux_BfsShapeMark k s b → ℝ × ℝ) =>
      let m := if h : (b,a) ∈ s.processed ++ s.frontier then x ⟨a,h⟩ else (0,0)
      (m.1,m.2,aux_bfsShapeDegrees s (b,a)))
    simp only [dif_pos h]
    exact (measurable_pi_apply _).fst.prodMk ((measurable_pi_apply _).snd.prodMk measurable_const)
  · simp only [aux_bfsShapeMarked, dif_neg h]
    exact measurable_const


lemma aux_bfs_shape_code_measurable {k : ℕ} (s : aux_BfsGoodWord k) (b : Bool) :
    Measurable (aux_bfsShapeCode s b) :=
  ((aux_poisson_tree_message_measurable k false).comp (aux_bfs_shape_marked_measurable s b)).prodMk
    ((aux_poisson_tree_message_measurable k true).comp (aux_bfs_shape_marked_measurable s b))


lemma aux_bfs_poisson_shape_code {k : ℕ} (s : aux_BfsGoodWord k) (b : Bool)
    (N : aux_BfsAddress → ℕ) (hN : N ∈ aux_bfsPoissonCell s)
    (x : aux_BfsAddress → ℝ × ℝ) (bound : Bool) :
    aux_poissonTreeMessage (fun a => ((x (b,a)).1,(x (b,a)).2,N (b,a))) k bound =
      aux_poissonTreeMessage (aux_bfsShapeMarked s b (fun a => x (b,a.val))) k bound := by
  apply aux_poisson_tree_message_local
  intro a ha
  have hm := aux_bfs_shape_contains_poisson_tree s N hN b ha
  simp only [aux_bfsShapeMarked, dif_pos hm, true_and]
  intro hlt
  exact (aux_bfs_shape_degrees_eq s N hN
    ((List.mem_append.mp hm).resolve_right fun hc => (not_lt_of_ge (s.boundary _ hc)) hlt)).symm


lemma aux_bfs_pairs_from_marks_law (J : Type*) :
    MeasurePreserving (fun (x : J × Bool → ℝ) j => (x (j,false), x (j,true)))
      (Measure.infinitePi fun _ : J × Bool => aux_unitScore)
      (Measure.infinitePi fun _ : J => aux_unitScore.prod aux_unitScore) := by
  have := aux_unitScore_probability
  let e := MeasurableEquiv.curry J Bool ℝ
  have he : MeasurePreserving e (Measure.infinitePi fun _ : J × Bool => aux_unitScore)
      (Measure.infinitePi fun _ : J => Measure.infinitePi (fun _ : Bool => aux_unitScore)) :=
    ⟨e.measurable, Measure.infinitePi_map_curry (fun _ _ => aux_unitScore)⟩
  have hm : MeasurePreserving (fun x : Bool → ℝ => (x false,x true))
      (Measure.infinitePi (fun _ : Bool => aux_unitScore)) (aux_unitScore.prod aux_unitScore) :=
    ⟨(measurable_pi_apply false).prodMk (measurable_pi_apply true),Measure.infinitePi_map_eval_prod (by decide)⟩
  have hg : MeasurePreserving (fun z : J → Bool → ℝ => fun i => (z i false,z i true))
      (Measure.infinitePi fun _ => Measure.infinitePi (fun _ : Bool => aux_unitScore))
      (Measure.infinitePi fun _ => aux_unitScore.prod aux_unitScore) := by
    refine ⟨measurable_pi_iff.mpr (fun _ => hm.measurable.comp (measurable_pi_apply _)),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => hm.measurable),hm.map_eq]
  exact hg.comp he


noncomputable def aux_bfsShapeCodeFromScalar {k : ℕ} (s : aux_BfsGoodWord k) (b : Bool)
    (z : aux_BfsShapeMark k s b × Bool → ℝ) : Bool × Bool :=
  aux_bfsShapeCode s b (fun j => (z (j,false),z (j,true)))


def aux_bfsPoissonMarkedCell {k : ℕ} (s : aux_BfsGoodWord k) :
    Set (aux_BfsAddress → ℝ × ℝ × ℕ) :=
  (fun (z : aux_BfsAddress → ℝ × ℝ × ℕ) a => (z a).2.2) ⁻¹' aux_bfsPoissonCell s


noncomputable def aux_bfsPoissonRootCode (k : ℕ) (b : Bool)
    (z : aux_BfsAddress → ℝ × ℝ × ℕ) : Bool × Bool :=
  (aux_poissonTreeMessage (fun a => z (b,a)) k false, aux_poissonTreeMessage (fun a => z (b,a)) k true)


lemma aux_bfs_poisson_marked_cell_measurable {k : ℕ} (s : aux_BfsGoodWord k) :
    MeasurableSet (aux_bfsPoissonMarkedCell s) :=
  (measurable_pi_iff.mpr fun a => (measurable_pi_apply a).snd.snd) (aux_bfs_poisson_cell_measurable s)


lemma aux_bfs_poisson_root_code_measurable (k : ℕ) (b : Bool) :
    Measurable (aux_bfsPoissonRootCode k b) :=
  ((aux_poisson_tree_message_measurable k false).prodMk (aux_poisson_tree_message_measurable k true)).comp
    (measurable_pi_iff.mpr fun a => measurable_pi_apply (b,a))


lemma aux_bfs_poisson_marked_cell_mass (c : NNReal) {k : ℕ} (s : aux_BfsGoodWord k) :
    aux_poissonMarkedForest c (aux_bfsPoissonMarkedCell s) =
      aux_poissonAddressLaw c (aux_bfsPoissonCell s) := by
  rw [← (aux_poisson_assemble_forest_law c).measure_preimage (aux_bfs_poisson_marked_cell_measurable s).nullMeasurableSet]
  have := aux_unitScore_probability
  have : IsProbabilityMeasure aux_poissonMarkLaw := by unfold aux_poissonMarkLaw; infer_instance
  have : IsProbabilityMeasure (aux_poissonAddressLaw c) := by unfold aux_poissonAddressLaw; infer_instance
  rw [show aux_poissonAssembleForest ⁻¹' aux_bfsPoissonMarkedCell s =
    Set.univ ×ˢ aux_bfsPoissonCell s by ext z; simp [aux_poissonAssembleForest,aux_bfsPoissonMarkedCell],
    Measure.prod_prod, measure_univ, one_mul]


lemma aux_bfs_poisson_cell_code_mass (c : NNReal) {k : ℕ} (s : aux_BfsGoodWord k)
    (b : Bool) (v : Bool × Bool) :
    aux_poissonMarkedForest c (aux_bfsPoissonMarkedCell s ∩ aux_bfsPoissonRootCode k b ⁻¹' {v}) =
      aux_poissonAddressLaw c (aux_bfsPoissonCell s) *
      (Measure.infinitePi fun _ : aux_BfsShapeMark k s b × Bool => aux_unitScore)
        (aux_bfsShapeCodeFromScalar s b ⁻¹' {v}) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonAddressLaw c) := by unfold aux_poissonAddressLaw; infer_instance
  let J := aux_BfsShapeMark k s b
  let E := aux_bfsShapeCode s b ⁻¹' {v}
  let proj (x : aux_BfsAddress → ℝ × ℝ) (j : J) := x (b,j.val)
  have hE := aux_bfs_shape_code_measurable s b (measurableSet_singleton v)
  have hp : MeasurePreserving proj aux_poissonMarkLaw
      (Measure.infinitePi (fun _ : J => aux_unitScore.prod aux_unitScore)) := by
    refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj (fun i j he => Subtype.ext (congrArg Prod.snd he))
  have hS := (aux_bfs_poisson_marked_cell_measurable s).inter
    (aux_bfs_poisson_root_code_measurable k b (measurableSet_singleton v))
  rw [← (aux_poisson_assemble_forest_law c).measure_preimage hS.nullMeasurableSet,
    show aux_poissonAssembleForest ⁻¹'
        (aux_bfsPoissonMarkedCell s ∩ aux_bfsPoissonRootCode k b ⁻¹' {v}) =
        (proj ⁻¹' E) ×ˢ aux_bfsPoissonCell s by
      ext ⟨x,N⟩
      change (N ∈ aux_bfsPoissonCell s ∧
        (aux_poissonTreeMessage (fun a => ((x (b,a)).1,(x (b,a)).2,N (b,a))) k false,
         aux_poissonTreeMessage (fun a => ((x (b,a)).1,(x (b,a)).2,N (b,a))) k true) = v) ↔
        (aux_bfsShapeCode s b (proj x) = v ∧ N ∈ aux_bfsPoissonCell s)
      by_cases hn : N ∈ aux_bfsPoissonCell s
      · simp [hn,aux_bfs_poisson_shape_code s b N hn, aux_bfsShapeCode,proj]; rfl
      · simp [hn],
    Measure.prod_prod, hp.measure_preimage hE.nullMeasurableSet, mul_comm,
    ← (aux_bfs_pairs_from_marks_law J).measure_preimage hE.nullMeasurableSet]
  rfl


noncomputable def aux_bfsNamedAt {n : ℕ} (known : List (aux_BfsNamed n)) (fallback : aux_BfsNamed n)
    (a : aux_BfsAddress) : aux_BfsNamed n := by
  classical
  exact if h : ∃ w ∈ known, w.address = a then h.choose else fallback


lemma aux_bfs_named_at_correct {n : ℕ} {known : List (aux_BfsNamed n)}
    (hnd : (known.map aux_BfsNamed.address).Nodup) (fallback : aux_BfsNamed n)
    {w : aux_BfsNamed n} (hw : w ∈ known) (a : aux_BfsAddress) (ha : w.address = a) :
    aux_bfsNamedAt known fallback a = w := by
  classical
  let he : ∃ v ∈ known, v.address = a := ⟨w,hw,ha⟩
  unfold aux_bfsNamedAt
  rw [dif_pos he]
  exact List.inj_on_of_nodup_map hnd he.choose_spec.1 hw (he.choose_spec.2.trans ha.symm)


lemma aux_bfs_named_at_mem {n : ℕ} {known : List (aux_BfsNamed n)} (fallback : aux_BfsNamed n)
    {a : aux_BfsAddress} (ha : a ∈ known.map aux_BfsNamed.address) :
    aux_bfsNamedAt known fallback a ∈ known ∧ (aux_bfsNamedAt known fallback a).address = a := by
  let he := List.mem_map.mp ha
  unfold aux_bfsNamedAt
  rw [dif_pos he]
  exact he.choose_spec


lemma aux_bfs_named_shape_deg {n k : ℕ} (s : aux_BfsGoodWord k)
    (records : List (aux_BfsNamedRecord n))
    (ha : records.map (fun r => r.parent.address) = s.processed)
    (hlabels : records.map (fun r => r.labels.length) = s.word)
    (r : aux_BfsNamedRecord n) (hr : r ∈ records) :
    aux_bfsShapeDegrees s r.parent.address = r.labels.length := by
  have hf : records.map (fun r => aux_bfsShapeDegrees s r.parent.address) =
      records.map (fun r => r.labels.length) := by
    simpa only [Function.comp_def, List.map_map] using
      (show (records.map (fun r => r.parent.address)).map (aux_bfsShapeDegrees s) =
        records.map (fun r => r.labels.length) from by
          rw [ha,aux_bfs_shape_degree_map, hlabels])
  exact List.map_inj_left.mp hf r hr


lemma aux_bfs_named_child_get {n : ℕ} (r : aux_BfsNamedRecord n)
    (i : Fin r.labels.length) :
    let w : aux_BfsNamed n := ⟨aux_bfsAddressChild r.parent.address i,
      ⟨!r.parent.vertex.side,r.labels[i.val],r.parent.vertex.depth+1⟩,r.parent.vertex⟩
    w ∈ aux_bfsNamedChildren r.parent r.labels := by
  exact List.mem_map.mpr ⟨(r.labels[i.val],i.val),
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt),rfl⟩


lemma aux_bfs_shape_children_closed {k : ℕ} (s : aux_BfsGoodWord k) (b : Bool) (a : List ℕ)
    (_ha : (b,a) ∈ s.processed ++ s.frontier) {i : ℕ} (hi : i < aux_bfsShapeDegrees s (b,a)) :
    (b,a++[i]) ∈ s.processed ++ s.frontier := by
  have hproc : (b,a) ∈ s.processed := by
    by_contra hn
    have hindex : s.processed.idxOf (b,a) = s.processed.length := List.idxOf_eq_length hn
    have hzero : aux_bfsShapeDegrees s (b,a) = 0 := by
      rw [aux_bfsShapeDegrees, hindex, aux_bfs_address_replay_length s.replay,
        List.getElem?_eq_none (Nat.le_refl _)]
      rfl
    omega
  exact (aux_bfs_address_replay_children_mem s.replay (aux_bfs_shape_degree_map s)).2 _ hproc _
    (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)


lemma aux_bfs_market_shape_code_of_local {n k : ℕ} (s : aux_BfsGoodWord k) (b : Bool)
    (x : Bool × (Fin n × Fin n) → ℝ) (A : Admissibility n) (r : Fin n × Fin n)
    (F : List ℕ → aux_BfsNamed n)
    (hroot : aux_bfsNamedOutgoing (F []) = (if b then Sum.inl r else Sum.inr r))
    (hchild : ∀ a, (b,a) ∈ s.processed ++ s.frontier → a.length < k →
      ∀ i : Fin (aux_bfsShapeDegrees s (b,a)),
        (F (a++[i.val])).vertex.side = !(F a).vertex.side ∧ (F (a++[i.val])).previous = (F a).vertex)
    (hneigh : ∀ a, (b,a) ∈ s.processed ++ s.frontier → a.length < k → ∀ j,
      A (aux_bfsEdge (F a).vertex j) ↔ j = (F a).previous.label ∨
        ∃ i : Fin (aux_bfsShapeDegrees s (b,a)), (F (a++[i.val])).vertex.label = j) :
    aux_bfsMessageCode (aux_bfsScoreMessageRelation (aux_bfsRowsFromMarks x).1
      (aux_bfsRowsFromMarks x).2 A) k (fun d => if d then Sum.inl r else Sum.inr r) b =
      aux_bfsShapeCode s b (fun a => aux_bfsNamedMark x (F a.val)) := by
  classical
  let R := aux_bfsScoreMessageRelation (aux_bfsRowsFromMarks x).1 (aux_bfsRowsFromMarks x).2 A
  let G := fun a => aux_bfsNamedOutgoing (F a)
  let X := aux_bfsShapeMarked s b (fun a => aux_bfsNamedMark x (F a.val))
  let Q := fun a => (b,a) ∈ s.processed ++ s.frontier
  have hrootQ : Q [] := (aux_bfs_address_replay_children_mem s.replay (aux_bfs_shape_degree_map s)).1 _
    (by cases b <;> simp [aux_bfsAddressRoots])
  have hc (a i) (ha : Q a) (hi : i < (X a).2.2) : Q (a++[i]) :=
    aux_bfs_shape_children_closed s b a ha hi
  have hR (a : List ℕ) (ha : Q a) (hk : a.length < ([] : List ℕ).length+k) (e : aux_BfsDirected n) :
      R (G a) e ↔ ∃ i, i < (X a).2.2 ∧ G (a++[i]) = e ∧ (X (a++[i])).1 < (X a).2.1 := by
    let child (i : Fin (aux_bfsShapeDegrees s (b,a))) := F (a++[i.val])
    have hr := aux_bfs_named_local_message x A (F a) _ child (hchild a ha (by simpa using hk))
      (hneigh a ha (by simpa using hk)) e
    refine hr.trans ?_
    simp only [Fin.exists_iff]
    apply exists_congr
    intro i
    refine ⟨fun ⟨hi,hge,hm⟩ => ⟨hi,hge,?_⟩, fun ⟨hi,hge,hm⟩ => ⟨hi,hge,?_⟩⟩
    · have ha' : (b,a) ∈ s.processed ++ s.frontier := ha
      have hb' : (b,a++[i]) ∈ s.processed ++ s.frontier := hc a i ha hi
      simpa only [X,aux_bfsShapeMarked,dif_pos ha',dif_pos hb',child] using hm
    · have ha' : (b,a) ∈ s.processed ++ s.frontier := ha
      have hb' : (b,a++[i]) ∈ s.processed ++ s.frontier := hc a i ha hi
      simpa only [X,aux_bfsShapeMarked,dif_pos ha',dif_pos hb',child] using hm
  obtain ⟨hl,hu⟩ := aux_poisson_message_eq_local_bounds R G X Q hc k [] hrootQ hR
  unfold aux_bfsMessageCode aux_bfsShapeCode
  simp only [← hroot]
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq,R,G,X,List.nil_append] using hl
  · apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq,R,G,X,List.nil_append] using hu


def aux_bfsMarketCell {n k : ℕ} (root : Fin n × Fin n) (K : ℕ) (s : aux_BfsGoodWord k) :
    Set (Admissibility n) :=
  aux_bfsShapeEvent root k K s.word \ aux_bfsCollision root k K s.word.length


lemma aux_bfs_market_cell_score_code {n k K : ℕ} (s : aux_BfsGoodWord k) (b : Bool)
    (root : Fin n × Fin n) (A : Admissibility n) (hA : A ∈ aux_bfsMarketCell root K s) :
    ∃ e : aux_BfsShapeMark k s b × Bool ↪ Bool × (Fin n × Fin n),
      ∀ x : Bool × (Fin n × Fin n) → ℝ,
        aux_bfsMessageCode (aux_bfsScoreMessageRelation (aux_bfsRowsFromMarks x).1
          (aux_bfsRowsFromMarks x).2 A) k (fun d => if d then Sum.inl root else Sum.inr root) b =
        aux_bfsShapeCodeFromScalar s b (fun j => x (e j)) := by
  classical
  obtain ⟨⟨t,⟨hroot,he⟩,hg⟩,hclean⟩ := hA
  have hg' : t.count = (aux_bfsInitial root).count ++ s.word := by simpa [aux_bfsInitial] using hg
  obtain ⟨recs,hrecords,hcounts⟩ := aux_bfs_explore_records s.word he hg'
  obtain ⟨a,q,hname,herase,hq⟩ := aux_bfs_named_replay_tracks hrecords (aux_bfs_named_initial_vertices root)
  have hnamed := aux_bfs_named_replay_addresses hname
  rw [hcounts, show (aux_bfsNamedInitial root).map aux_BfsNamed.address = aux_bfsAddressRoots from rfl,
    s.replay] at hnamed
  obtain ⟨ha,hqa⟩ := Prod.mk.inj (Option.some.inj hnamed.symm)
  let L := a.map aux_BfsNamedRecord.parent ++ q
  have hL : L.map aux_BfsNamed.address = s.processed ++ s.frontier := by
    simp only [L,List.map_append,List.map_map,Function.comp_def,ha,hqa]
  have hnd : (L.map aux_BfsNamed.address).Nodup := hL.symm ▸ aux_bfs_good_word_nodup s
  have hk : aux_bfsNamedKnown t L := by
    simpa [L] using aux_bfs_named_replay_known hrecords (prior := []) (aux_bfs_named_initial_vertices root)
      (by simpa using aux_bfs_named_known_initial root) hname
  have hvalid := aux_bfs_named_replay_valid hname (fun u hu => by
    simp only [aux_bfsNamedInitial, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp [aux_bfsNamedVertexOK,aux_bfsAddressShape,aux_bfsPathMan])
  have hmem := aux_bfs_named_replay_children_mem hname
  have hlabels : a.map (fun r => r.labels.length) = s.word := by
    rw [← herase, List.map_map] at hcounts
    exact hcounts
  let f₀ : aux_BfsNamed n := ⟨(b,[]),⟨true,root.1,0⟩,⟨false,root.2,0⟩⟩
  let F (u : List ℕ) := aux_bfsNamedAt L f₀ (b,u)
  have hF (u : List ℕ) (hu : (b,u) ∈ s.processed ++ s.frontier) :
      F u ∈ L ∧ (F u).address = (b,u) := aux_bfs_named_at_mem f₀ (hL.symm ▸ hu)
  have hFr : aux_bfsNamedOutgoing (F []) = (if b then Sum.inl root else Sum.inr root) := by
    cases b
    · let v : aux_BfsNamed n := ⟨(false,[]),⟨false,root.2,0⟩,⟨true,root.1,0⟩⟩
      change aux_bfsNamedOutgoing (aux_bfsNamedAt L f₀ (false,[])) = Sum.inr root
      rw [aux_bfs_named_at_correct hnd f₀ (hmem.1 v (by simp [v,aux_bfsNamedInitial])) _ rfl]
      cases root
      rfl
    · let v : aux_BfsNamed n := ⟨(true,[]),⟨true,root.1,0⟩,⟨false,root.2,0⟩⟩
      change aux_bfsNamedOutgoing (aux_bfsNamedAt L f₀ (true,[])) = Sum.inl root
      rw [aux_bfs_named_at_correct hnd f₀ (hmem.1 v (by simp [v,aux_bfsNamedInitial])) _ rfl]
      cases root
      rfl
  have hlocal (u : List ℕ) (hu : (b,u) ∈ s.processed ++ s.frontier) (hdepth : u.length < k) :
      (∀ i : Fin (aux_bfsShapeDegrees s (b,u)),
        (F (u++[i.val])).vertex.side = !(F u).vertex.side ∧ (F (u++[i.val])).previous = (F u).vertex) ∧
      (∀ j, A (aux_bfsEdge (F u).vertex j) ↔ j = (F u).previous.label ∨
        ∃ i : Fin (aux_bfsShapeDegrees s (b,u)), (F (u++[i.val])).vertex.label = j) := by
    have hproc : (b,u) ∈ s.processed := (List.mem_append.mp hu).resolve_right
      (fun h => (not_lt_of_ge (s.boundary _ h)) hdepth)
    obtain ⟨p,hp,haddr⟩ := List.mem_map.mp (ha.symm ▸ hproc)
    have hpL : p.parent ∈ L := List.mem_append_left _ (List.mem_map_of_mem hp)
    have hFu : F u = p.parent := aux_bfs_named_at_correct hnd f₀ hpL _ haddr
    have hdeg : aux_bfsShapeDegrees s (b,u) = p.labels.length := by
      rw [← haddr]
      exact aux_bfs_named_shape_deg s a ha hlabels p hp
    have hc (i : Fin p.labels.length) :
        F (u++[i.val]) = ⟨aux_bfsAddressChild p.parent.address i,
          ⟨!p.parent.vertex.side,p.labels[i.val],p.parent.vertex.depth+1⟩,p.parent.vertex⟩ := by
      apply aux_bfs_named_at_correct hnd f₀ (hmem.2 p hp _ (aux_bfs_named_child_get p i))
      simp [aux_bfsAddressChild,haddr]
    rw [hFu]
    constructor
    · intro i
      have hcast := hc (Fin.cast hdeg i)
      simp only [Fin.val_cast] at hcast
      rw [hcast]
      exact ⟨rfl,rfl⟩
    · intro j
      rw [aux_bfs_named_neighbors hroot he hclean hrecords herase hname hk p hp j]
      apply or_congr_right
      constructor
      · intro hj
        obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hj
        refine ⟨Fin.cast hdeg.symm ⟨i,hi⟩,?_⟩
        simp only [Fin.val_cast]
        rw [hc ⟨i,hi⟩]
        exact heq
      · rintro ⟨i,hi⟩
        have hcast := hc (Fin.cast hdeg i)
        simp only [Fin.val_cast] at hcast
        rw [hcast] at hi
        exact List.mem_iff_getElem.mpr ⟨i.val,(Fin.cast hdeg i).isLt,hi⟩
  let J := aux_BfsShapeMark k s b
  let e (j : J × Bool) :=
    (if j.2 then (F j.1.val).vertex.side else !(F j.1.val).vertex.side, aux_bfsNamedEdge (F j.1.val))
  have hei : Function.Injective e := by
    rintro ⟨i,d⟩ ⟨j,d'⟩ heq
    have hFi := hF i.val i.property
    have hFj := hF j.val j.property
    have heqF := aux_bfs_named_edge_injective_one_root hk.1 hvalid (aux_bfs_named_parent_exists hname)
      hFi.1 hFj.1 (by rw [hFi.2,hFj.2]) (congrArg Prod.snd heq)
    have hij : i = j := Subtype.ext (congrArg Prod.snd (hFi.2.symm.trans
      ((congrArg aux_BfsNamed.address heqF).trans hFj.2)))
    subst j
    have h := congrArg Prod.fst heq
    have hd : d = d' := by cases d <;> cases d' <;> cases hs : (F i.val).vertex.side <;> simp_all [e]
    exact Prod.ext rfl hd
  refine ⟨⟨e,hei⟩,fun x => ?_⟩
  exact aux_bfs_market_shape_code_of_local s b x A root F hFr
    (fun u hu hd => (hlocal u hu hd).1) (fun u hu hd => (hlocal u hu hd).2)


noncomputable def aux_bfsRootMarkLaw {n : ℕ} (p : unitInterval) (r : Fin n × Fin n) :
    Measure ((Bool × (Fin n × Fin n) → ℝ) × Admissibility n) :=
  (Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => aux_unitScore).prod (aux_bfsRootLaw p r)


noncomputable def aux_bfsMarketMarkMap {n : ℕ} (z : (Bool × (Fin n × Fin n) → ℝ) × Admissibility n) :
    Profile n × Admissibility n :=
  (aux_scoreProfile (aux_bfsRowsFromMarks z.1),z.2)


lemma aux_bfs_root_mark_law_market {n : ℕ} (p : unitInterval) (r : Fin n × Fin n) :
    MeasurePreserving aux_bfsMarketMarkMap (aux_bfsRootMarkLaw p r) (aux_marketRootLaw p r) := by
  have := aux_unitScore_probability
  let μ := Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => aux_unitScore
  let ν := Admissibility.law n p
  let C := aux_bfsEdgesPresent {r}
  have hprod : ProbabilityTheory.cond (μ.prod ν) (Set.univ ×ˢ C) =
      μ.prod (ProbabilityTheory.cond ν C) := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_prod, measure_univ, one_mul,
      ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_smul_right]
  rw [show aux_bfsRootMarkLaw p r = μ.prod (ProbabilityTheory.cond ν C) from rfl, ← hprod]
  exact aux_bfs_market_root_marked_law p r


lemma aux_bfs_market_marked_cell_mass {n k : ℕ} (p : unitInterval) (r : Fin n × Fin n)
    (K : ℕ) (s : aux_BfsGoodWord k) :
    aux_bfsRootMarkLaw p r (Prod.snd ⁻¹' aux_bfsMarketCell r K s) =
      aux_bfsRootLaw p r (aux_bfsMarketCell r K s) := by
  have := aux_unitScore_probability
  rw [aux_bfsRootMarkLaw,show Prod.snd ⁻¹' aux_bfsMarketCell r K s = Set.univ ×ˢ aux_bfsMarketCell r K s by
    ext z; simp, Measure.prod_prod, measure_univ, one_mul]


lemma aux_bfs_market_cell_code_mass {n k : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (K : ℕ) (s : aux_BfsGoodWord k) (b : Bool) (v : Bool × Bool) :
    aux_bfsRootMarkLaw p r
      (Prod.snd ⁻¹' aux_bfsMarketCell r K s ∩ {z | aux_marketDirectedBounds k (aux_bfsMarketMarkMap z) r b = v}) =
    aux_bfsRootLaw p r (aux_bfsMarketCell r K s) *
      (Measure.infinitePi fun _ : aux_BfsShapeMark k s b × Bool => aux_unitScore)
        (aux_bfsShapeCodeFromScalar s b ⁻¹' {v}) := by
  classical
  have := aux_unitScore_probability
  let ν := aux_bfsRootLaw p r
  have : IsProbabilityMeasure ν := aux_bfs_root_probability p hp r
  let C := aux_bfsMarketCell r K s
  let J := aux_BfsShapeMark k s b × Bool
  let I := Bool × (Fin n × Fin n)
  let μ := Measure.infinitePi fun _ : I => aux_unitScore
  let Y (z : (I → ℝ) × Admissibility n) := aux_marketDirectedBounds k (aux_bfsMarketMarkMap z) r b
  let f := aux_bfsShapeCodeFromScalar s b
  by_cases hc : C.Nonempty
  · obtain ⟨A₀,hA₀⟩ := hc
    obtain ⟨e₀,_⟩ := aux_bfs_market_cell_score_code s b r A₀ hA₀
    let e (A : Admissibility n) : J ↪ I :=
      if hA : A ∈ C then (aux_bfs_market_cell_score_code s b r A hA).choose else e₀
    have hY : Measurable Y := (Measurable.of_discrete (f := fun ω : Profile n × Admissibility n =>
      aux_marketDirectedBounds k ω r b)).comp (aux_bfs_root_mark_law_market p r).measurable
    have hf : Measurable f := (aux_bfs_shape_code_measurable s b).comp
      (aux_bfs_pairs_from_marks_law _).measurable
    have hlocal (A : Admissibility n) (hA : A ∈ C) :
        ∀ᵐ x ∂μ, Y (x,A) = f (fun j => x (e A j)) := by
      filter_upwards [(aux_bfs_rows_from_marks_law n).quasiMeasurePreserving.ae
          (aux_bfs_market_score_messages_ae n A)] with x hx
      change aux_bfsMessageCode (aux_marketMessageRelation (aux_scoreProfile (aux_bfsRowsFromMarks x)) A)
        k (fun d => if d then Sum.inl r else Sum.inr r) b = _
      rw [hx]
      simpa only [e,dif_pos hA,f] using (aux_bfs_market_cell_score_code s b r A hA).choose_spec x
    exact aux_bfs_marked_shape_mass ν C MeasurableSet.of_discrete {v} (measurableSet_singleton v) e Y f hY hf hlocal
  · have he : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hc
    change (μ.prod ν) (Prod.snd ⁻¹' C ∩ {z | Y z = v}) = ν C * _
    simp [he]


lemma aux_bfs_partition_compl_tendsto {Ω : ℕ → Type*} {Z J : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Z]
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Z) [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (T : Finset J) (A : (n : ℕ) → J → Set (Ω n)) (B : J → Set Z)
    (hA : ∀ n j, j ∈ T → MeasurableSet (A n j)) (hB : ∀ j ∈ T, MeasurableSet (B j))
    (hAd : ∀ n, (↑T : Set J).PairwiseDisjoint (A n)) (hBd : (↑T : Set J).PairwiseDisjoint B)
    (hμ : Tendsto (fun n => (μ n).real Set.univ) atTop (𝓝 (ν.real Set.univ)))
    (h : ∀ j ∈ T, Tendsto (fun n => (μ n).real (A n j)) atTop (𝓝 (ν.real (B j)))) :
    Tendsto (fun n => (μ n).real (⋃ j ∈ T, A n j)ᶜ) atTop (𝓝 (ν.real (⋃ j ∈ T, B j)ᶜ)) := by
  have h1 (n : ℕ) : (μ n).real (⋃ j ∈ T, A n j)ᶜ = (μ n).real Set.univ -
      ∑ j ∈ T, (μ n).real (A n j) := by
    rw [measureReal_compl (Finset.measurableSet_biUnion T (hA n)), measureReal_biUnion_finset (hAd n) (hA n)]
  have h2 : ν.real (⋃ j ∈ T, B j)ᶜ = ν.real Set.univ - ∑ j ∈ T, ν.real (B j) := by
    rw [measureReal_compl (Finset.measurableSet_biUnion T hB), measureReal_biUnion_finset hBd hB]
  simp only [h1, h2]
  exact hμ.sub (tendsto_finsetSum _ h)


lemma aux_bfs_market_cell_terminal {n k K : ℕ} (r : Fin n × Fin n) (s : aux_BfsGoodWord k)
    {A : Admissibility n} {t : aux_BfsFrontier n}
    (ht : aux_bfsExplore k K A s.word.length (aux_bfsInitial r) = some t) (hc : t.count = s.word) :
    ∀ v ∈ t.queue, k ≤ v.depth := by
  have hr := aux_bfs_explore_replay s.word ht (by simpa [aux_bfsInitial] using hc)
  rw [aux_bfs_initial_erase_labels] at hr
  obtain ⟨a,b,hab,hq,_⟩ := aux_bfs_address_replay_erase (q := aux_bfsAddressRoots) rfl hr
  have hb : b = s.frontier := (Prod.mk.inj (Option.some.inj (hab.symm.trans s.replay))).2
  subst b
  intro v hv
  have hm : (v.side,v.depth) ∈ s.frontier.map aux_bfsAddressShape := by
    rw [hq]
    exact List.mem_map_of_mem hv
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hm
  have hdepth : w.2.length = v.depth := congrArg Prod.snd he
  rw [← hdepth]
  exact s.boundary w hw


lemma aux_bfs_terminal_extend {n k K j l : ℕ} {A : Admissibility n} {s t : aux_BfsFrontier n}
    (ht : aux_bfsExplore k K A j s = some t) (hterm : ∀ v ∈ t.queue, k ≤ v.depth)
    (hle : j ≤ l) :
    aux_bfsExplore k K A l s = some t := by
  have hK := aux_bfs_explore_cap ht
  have hstay : aux_bfsExplore k K A 1 t = some t := by
    cases hq : t.queue with
    | nil => simp [aux_bfsExplore,hK,hq]
    | cons v vs =>
      have hv : ¬ v.depth < k := not_lt_of_ge (hterm v (hq ▸ List.mem_cons_self))
      simp [aux_bfsExplore,hK,hq,hv]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hle
  induction a with
  | zero => simpa using ht
  | succ a ih =>
    rw [Nat.add_succ, aux_bfs_explore_succ_right, ih (Nat.le_add_right _ _)]
    exact hstay


lemma aux_bfs_market_cells_disjoint {n k K : ℕ} (r : Fin n × Fin n) :
    Pairwise (fun s t : aux_BfsGoodWord k => Disjoint (aux_bfsMarketCell (K := K) r s)
      (aux_bfsMarketCell (K := K) r t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro A hA hB
  obtain ⟨⟨u,⟨_,hu⟩,hs⟩,_⟩ := hA
  obtain ⟨⟨v,⟨_,hv⟩,ht⟩,_⟩ := hB
  apply hst
  apply aux_bfs_good_word_injective k
  rcases le_total s.word.length t.word.length with hlen | hlen
  · have h := aux_bfs_terminal_extend hu (aux_bfs_market_cell_terminal r s hu hs) hlen
    rw [hv] at h
    exact hs.symm.trans ((congrArg aux_BfsFrontier.count (Option.some.inj h).symm).trans ht)
  · have h := aux_bfs_terminal_extend hv (aux_bfs_market_cell_terminal r t hv ht) hlen
    rw [hu] at h
    exact hs.symm.trans ((congrArg aux_BfsFrontier.count (Option.some.inj h)).trans ht)


lemma aux_bfs_poisson_cells_cover (k : ℕ) :
    (⋃ s : aux_BfsGoodWord k, aux_bfsPoissonMarkedCell s) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro X
  let N (a : aux_BfsAddress) := (X a).2.2
  have hr (a : aux_BfsAddress) (ha : a ∈ [] ++ aux_bfsAddressRoots) : a ∈ aux_bfsAddressReach N k := by
    simp only [List.nil_append,aux_bfsAddressRoots,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> simp [aux_bfs_address_reach_mem,aux_poissonGeneration]
  obtain ⟨g,a,b,h,hN,hi,hb⟩ := aux_bfs_poisson_replay_exists N k [] aux_bfsAddressRoots
    aux_bfs_addresses_initial_ok hr (by simp [aux_bfsAddressRoots,aux_bfsDepthOrdered])
  exact Set.mem_iUnion.mpr ⟨⟨g,a,b,h,hi,hb⟩,hN⟩


lemma aux_bfs_poisson_cells_disjoint (k : ℕ) :
    Pairwise (fun s t : aux_BfsGoodWord k => Disjoint (aux_bfsPoissonMarkedCell s)
      (aux_bfsPoissonMarkedCell t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro X hs ht
  apply hst
  exact aux_bfs_good_word_injective k
    (aux_bfs_address_replay_deterministic s.replay t.replay hs ht s.interior t.interior s.boundary t.boundary)


lemma aux_bfs_poisson_cells_finite_cover (c : NNReal) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ T : Finset (aux_BfsGoodWord k), (aux_poissonMarkedForest c).real
      (⋃ s ∈ T, aux_bfsPoissonMarkedCell s)ᶜ < η := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonNodeLaw c) := by unfold aux_poissonNodeLaw; infer_instance
  let ν := aux_poissonMarkedForest c
  have : IsProbabilityMeasure ν := by unfold ν aux_poissonMarkedForest; infer_instance
  let : Countable (aux_BfsGoodWord k) := (aux_bfs_good_word_injective k).countable
  let : Encodable (aux_BfsGoodWord k) := Encodable.ofCountable _
  let T (i : ℕ) := ((Finset.range i).image (Encodable.decode (α := aux_BfsGoodWord k))).eraseNone
  let B (i : ℕ) := ⋃ s ∈ T i, aux_bfsPoissonMarkedCell s
  have hmono : Monotone B := by
    intro i j hij
    refine Set.biUnion_mono (fun s hs => ?_) fun _ _ => Set.Subset.rfl
    exact Finset.eraseNone.monotone (Finset.image_subset_image (Finset.range_mono hij)) hs
  have hB : (⋃ i, B i) = Set.univ := by
    rw [← aux_bfs_poisson_cells_cover k]
    apply le_antisymm
    · exact Set.iUnion_subset fun i => Set.iUnion_subset fun s => Set.iUnion_subset fun _ => Set.subset_iUnion _ s
    · apply Set.iUnion_subset
      intro s X hX
      let i := Encodable.encode s + 1
      have hs : s ∈ T i := Finset.mem_eraseNone.mpr (Finset.mem_image.mpr
        ⟨Encodable.encode s,Finset.mem_range.mpr (Nat.lt_succ_self _),Encodable.encodek s⟩)
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs,hX⟩⟩⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hB,measure_univ] at hlim
  have hl : Tendsto (fun i => ν.real (B i)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Measure.real, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim
  obtain ⟨i,hi⟩ := (hl.eventually_const_lt (show 1-η < 1 by linarith)).exists
  refine ⟨T i,?_⟩
  have hm : MeasurableSet (B i) := Finset.measurableSet_biUnion (T i) fun s _ => aux_bfs_poisson_marked_cell_measurable s
  change ν.real (B i)ᶜ < η
  rw [measureReal_compl hm,probReal_univ]
  linarith


lemma aux_bfs_market_marked_limit {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) (c : NNReal) (hc : 0 < c)
    (hp : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 (c : ℝ)))
    (r : ∀ i, Fin (ns i) × Fin (ns i)) (k : ℕ) (b : Bool) (v : Bool × Bool) :
    Tendsto (fun i => aux_bfsRootMarkLaw (p i) (r i)
        {z | aux_marketDirectedBounds k (aux_bfsMarketMarkMap z) (r i) b = v}) atTop
      (𝓝 (aux_poissonMarkedForest c (aux_bfsPoissonRootCode k b ⁻¹' {v}))) := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonNodeLaw c) := by unfold aux_poissonNodeLaw; infer_instance
  let ν := aux_poissonMarkedForest c
  have : IsProbabilityMeasure ν := by unfold ν aux_poissonMarkedForest; infer_instance
  let μ i := aux_bfsRootMarkLaw (p i) (r i)
  have hpos : ∀ᶠ i in atTop, 0 < (p i : ℝ) := by
    filter_upwards [(tendsto_order.mp hp).1 0 (show (0 : ℝ) < (c : ℝ) from hc)] with i hi
    exact pos_of_mul_pos_left hi (Nat.cast_nonneg _)
  have hfinite : ∀ i, IsFiniteMeasure (aux_bfsLaw (p i) (ι := Fin (ns i) × Fin (ns i))) := by
    intro i
    unfold aux_bfsLaw
    infer_instance
  have hμfinite : ∀ i, IsFiniteMeasure (μ i) := by
    intro i
    unfold μ aux_bfsRootMarkLaw aux_bfsRootLaw
    infer_instance
  let Q (i : ℕ) := {z | aux_marketDirectedBounds k (aux_bfsMarketMarkMap z) (r i) b = v}
  let R := aux_bfsPoissonRootCode k b ⁻¹' {v}
  have hQ (i : ℕ) : MeasurableSet (Q i) :=
    (aux_bfs_root_mark_law_market (p i) (r i)).measurable
      (MeasurableSet.of_discrete : MeasurableSet {ω : Profile (ns i) × Admissibility (ns i) |
        aux_marketDirectedBounds k ω (r i) b = v})
  have hR : MeasurableSet R := aux_bfs_poisson_root_code_measurable k b (measurableSet_singleton v)
  have hreal : Tendsto (fun i => (μ i).real (Q i)) atTop (𝓝 (ν.real R)) := by
    apply aux_bfs_fixed_depth_of_shape_partition μ ν Q R hQ hR
    intro η hη
    obtain ⟨T,hT⟩ := aux_bfs_poisson_cells_finite_cover c k (half_pos hη)
    let K := 2 + ∑ s ∈ T, s.word.sum
    have hK : 2 ≤ K := Nat.le_add_right 2 _
    let A (i : ℕ) (s : aux_BfsGoodWord k) :
        Set ((Bool × (Fin (ns i) × Fin (ns i)) → ℝ) × Admissibility (ns i)) :=
      Prod.snd ⁻¹' aux_bfsMarketCell (r i) K s
    let B (s : aux_BfsGoodWord k) := aux_bfsPoissonMarkedCell s
    have hmA (i : ℕ) (s : aux_BfsGoodWord k) (_ : s ∈ T) : MeasurableSet (A i s) :=
      measurable_snd MeasurableSet.of_discrete
    have hmB (s : aux_BfsGoodWord k) (_ : s ∈ T) : MeasurableSet (B s) :=
      aux_bfs_poisson_marked_cell_measurable s
    have hdA (i : ℕ) : (↑T : Set (aux_BfsGoodWord k)).PairwiseDisjoint (A i) := by
      intro s _ t _ hst
      exact Disjoint.preimage Prod.snd (aux_bfs_market_cells_disjoint (K := K) (r i) hst)
    have hdB : (↑T : Set (aux_BfsGoodWord k)).PairwiseDisjoint B :=
      fun _ _ _ _ hst => aux_bfs_poisson_cells_disjoint k hst
    have hmass (s : aux_BfsGoodWord k) (hs : s ∈ T) :
        Tendsto (fun i => aux_bfsRootLaw (p i) (r i) (aux_bfsMarketCell (r i) K s))
          atTop (𝓝 (aux_poissonAddressLaw c (aux_bfsPoissonCell s))) := by
      have hsub : s.word.sum ≤ ∑ t ∈ T, t.word.sum :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (aux_BfsGoodWord.word j).sum) hs
      obtain ⟨t,ht,_⟩ := aux_bfs_address_replay_to_shape (s := aux_bfsInitialShape) rfl s.replay
        s.interior (by change 1+1+s.word.sum ≤ K; omega)
      rw [aux_bfs_poisson_cell_mass, ← aux_poisson_bfs_shape_mass c k K s.word]
      exact aux_bfs_truncated_law_seq hns k K s.word ht hK p r c hc (by simpa [mul_comm] using hp)
    have hmassR (s : aux_BfsGoodWord k) (hs : s ∈ T) :
        Tendsto (fun i => (μ i).real (A i s)) atTop (𝓝 (ν.real (B s))) := by
      simp only [A,B,μ,ν,Measure.real,aux_bfs_market_marked_cell_mass,aux_bfs_poisson_marked_cell_mass]
      have : IsProbabilityMeasure (aux_poissonAddressLaw c) := by unfold aux_poissonAddressLaw; infer_instance
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp (hmass s hs)
    have huniv : Tendsto (fun i => (μ i).real Set.univ) atTop (𝓝 (ν.real Set.univ)) := by
      rw [probReal_univ]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpos] with i hi
      have : IsProbabilityMeasure (aux_bfsRootLaw (p i) (r i)) := aux_bfs_root_probability _ hi _
      have : IsProbabilityMeasure (μ i) := by unfold μ aux_bfsRootMarkLaw; infer_instance
      exact probReal_univ.symm
    have hcompl := aux_bfs_partition_compl_tendsto μ ν T A B hmA hmB hdA hdB huniv hmassR
    have hl : ν.real (⋃ s ∈ T, B s)ᶜ < η := hT.trans (half_lt_self hη)
    refine ⟨T,A,B,hmA,hmB,hdA,hdB,(hcompl.eventually_lt_const hl).mono (fun _ hi => hi.le),hl.le,?_⟩
    intro s hs
    let W := (Measure.infinitePi fun _ : aux_BfsShapeMark k s b × Bool => aux_unitScore)
          (aux_bfsShapeCodeFromScalar s b ⁻¹' {v})
    have : IsProbabilityMeasure (aux_poissonAddressLaw c) := by unfold aux_poissonAddressLaw; infer_instance
    have hm := ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp (hmass s hs)).mul_const W.toReal
    rw [show ν.real (B s ∩ R) =
        (aux_poissonAddressLaw c (aux_bfsPoissonCell s)).toReal * W.toReal by
      rw [Measure.real,aux_bfs_poisson_cell_code_mass,ENNReal.toReal_mul]]
    refine hm.congr' ?_
    filter_upwards [hpos] with i hi
    change (aux_bfsRootLaw (p i) (r i) (aux_bfsMarketCell (r i) K s)).toReal * W.toReal =
      (μ i).real (A i s ∩ Q i)
    rw [Measure.real,aux_bfs_market_cell_code_mass (p i) hi (r i) K s b v,ENNReal.toReal_mul]
  have ht := ENNReal.tendsto_ofReal hreal
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht
  exact ht.congr fun i => ENNReal.ofReal_toReal (measure_ne_top _ _)


lemma aux_bfs_fixed_depth : aux_sparseFixedDepthLaw := by
  intro ns hns p c hc hp r k b v
  have h := aux_bfs_market_marked_limit hns p c hc hp r k b v
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_poissonNodeLaw c) := by unfold aux_poissonNodeLaw; infer_instance
  have : IsProbabilityMeasure (aux_poissonMarkedTree c) := by unfold aux_poissonMarkedTree; infer_instance
  have htree : MeasurePreserving (fun (z : aux_BfsAddress → ℝ × ℝ × ℕ) a => z (b,a))
      (aux_poissonMarkedForest c) (aux_poissonMarkedTree c) :=
    (measurePreserving_eval (fun _ : Bool => aux_poissonMarkedTree c) b).comp (aux_poisson_marked_forest_law c)
  let R : Set (List ℕ → ℝ × ℝ × ℕ) :=
    {X | (aux_poissonTreeMessage X k false, aux_poissonTreeMessage X k true) = v}
  have hR : MeasurableSet R :=
    ((aux_poisson_tree_message_measurable k false).prodMk
      (aux_poisson_tree_message_measurable k true)) (measurableSet_singleton v)
  rw [show aux_bfsPoissonRootCode k b ⁻¹' {v} =
    (fun (z : aux_BfsAddress → ℝ × ℝ × ℕ) a => z (b,a)) ⁻¹' R from rfl, htree.measure_preimage hR.nullMeasurableSet] at h
  exact h.congr fun i => (aux_bfs_root_mark_law_market (p i) (r i)).measure_preimage
    MeasurableSet.of_discrete.nullMeasurableSet



lemma aux_ambiguous_expectation : aux_ambiguousExpectationLimit :=
  aux_ambiguous_expectation_of aux_bfs_fixed_depth



lemma aux_sparse_rank_diameter : aux_SparseDiameterLimit :=
  aux_sparse_rank_diameter_of aux_ambiguous_expectation



lemma aux_lower_sequence {C : ℝ} (hC : 0 < C) (hC' : C < 9/4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ (p : ∀ i, unitInterval),
      (∀ᶠ i in atTop, (p i : ℝ)*(ns i : ℝ) ≤ C*(Real.log (ns i))^2) →
      Tendsto (fun i => marketLaw (ns i) (p i) (hyperbolaEvent (ns i) (p i) ε)) atTop (𝓝 0) :=
  aux_lower_sequence_of aux_sparse_rank_diameter hC hC'



lemma aux_threshold_final_witness :
    ∃ pStar : ℕ → Set.Ioo (0 : ℝ) 1,
      let d (n : ℕ) := min (pStar n : ℝ) (1 - (pStar n : ℝ))
      (∀ᶠ (n : ℕ) in atTop, (9 / 4 : ℝ) * (Real.log n) ^ 2 / n < (pStar n : ℝ)) ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        (∀ ε > 0, Tendsto (fun n ↦
          ⨆ p : {p : unitInterval // (pStar n : ℝ) + δ * d n ≤ (p : ℝ)},
            marketLaw n p.1 (hyperbolaEvent n p.1 ε)ᶜ) atTop (𝓝 0)) ∧
        ∃ ε > 0, Tendsto (fun n ↦
          ⨆ p : {p : unitInterval // (p : ℝ) ≤ (pStar n : ℝ) - δ * d n},
            marketLaw n p.1 (hyperbolaEvent n p.1 ε)) atTop (𝓝 0) :=
  aux_main_of aux_upper_sequence aux_sparse_rank_diameter

end Arxiv.«2406.10319»
