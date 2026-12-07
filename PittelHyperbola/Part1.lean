module

public import PittelHyperbola.Defs

@[expose] public section

open Filter MeasureTheory StableMarriage

open scoped Topology

namespace Arxiv.«2406.10319»

noncomputable def aux_uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

lemma aux_uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    aux_uniformPMF α a = (Fintype.card α : ENNReal)⁻¹ := rfl

lemma aux_model_finite (n : ℕ) (p : unitInterval) (ε : ℝ) :
    Finite (Profile n × Admissibility n) ∧ Finite (PartialMatching n) ∧
      MeasurableSet (hyperbolaEvent n p ε) ∧
      MeasurableSet (hyperbolaEvent n p ε)ᶜ ∧ IsProbabilityMeasure (marketLaw n p) := by
  classical
  have hmatching : Finite (PartialMatching n) :=
    Finite.of_injective PartialMatching.pairs (fun _ _ h => PartialMatching.ext h)
  have hevent : MeasurableSet (hyperbolaEvent n p ε) := MeasurableSet.of_discrete
  exact ⟨inferInstance, hmatching, hevent, hevent.compl, by unfold marketLaw; infer_instance⟩

lemma aux_count_first_moment {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ I, MeasurableSet (E i)) :
    (∫⁻ ω, ∑ i ∈ I, (E i).indicator (1 : Ω → ENNReal) ω ∂μ) =
        ∑ i ∈ I, μ (E i) ∧
      μ (⋃ i ∈ I, E i) ≤ ∫⁻ ω, ∑ i ∈ I, (E i).indicator (1 : Ω → ENNReal) ω ∂μ := by
  have hsum : (∫⁻ ω, ∑ i ∈ I, (E i).indicator (1 : Ω → ENNReal) ω ∂μ) =
      ∑ i ∈ I, μ (E i) := by
    have hm (i : ι) (hi : i ∈ I) : Measurable ((E i).indicator (1 : Ω → ENNReal)) :=
      (show Measurable (1 : Ω → ENNReal) from measurable_const).indicator (hE i hi)
    rw [lintegral_finsetSum I hm]
    exact Finset.sum_congr rfl fun i hi => lintegral_indicator_one (hE i hi)
  exact ⟨hsum, hsum.symm ▸ measure_biUnion_finset_le I E⟩

lemma aux_below_constants {C : ℝ} (hC : 0 < C) (hC' : C < 9 / 4) :
    ∃ h v : ℝ, 0 < h ∧ 0 < v ∧ h < (3 / 2 : ℝ)⁻¹ ∧
      (1 + v) / (3 / 2 - h) < (3 / 2 + (3 / 2 : ℝ)⁻¹ - 2 * h) / 2 ∧
      (1 + v) / (3 / 2 - h) * Real.sqrt C < 1 := by
  have hs : Real.sqrt C < 3 / 2 := by
    have hsq := Real.sq_sqrt hC.le
    nlinarith [Real.sqrt_nonneg C, sq_nonneg (Real.sqrt C - 3 / 2)]
  let h := min (1 / 12 : ℝ) ((3 / 2 - Real.sqrt C) / (2 * (1 + Real.sqrt C)))
  have hh : 0 < h := lt_min (by norm_num) (div_pos (sub_pos.mpr hs) (by positivity))
  have h12 : h ≤ 1 / 12 := min_le_left _ _
  have hd : (0 : ℝ) < 3 / 2 - h := by linarith
  refine ⟨h, h, hh, hh, by norm_num; linarith, ?_, ?_⟩
  · have hα : (1 + h) / (3 / 2 - h) < 1 := (div_lt_iff₀ hd).mpr (by linarith)
    have hβ : 1 ≤ (3 / 2 + (3 / 2 : ℝ)⁻¹ - 2 * h) / 2 := by norm_num; linarith
    exact hα.trans_le hβ
  · have hb := (le_div_iff₀ (show 0 < 2 * (1 + Real.sqrt C) by positivity)).mp
      (min_le_right (1 / 12 : ℝ) ((3 / 2 - Real.sqrt C) / (2 * (1 + Real.sqrt C))))
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hd).mpr (by linarith)

lemma aux_sequence_to_isup {S : ℕ → Type*} (f : ∀ n, S n → ENNReal)
    (h : ∀ (ns : ℕ → ℕ), StrictMono ns → ∀ p : ∀ i, S (ns i),
      Tendsto (fun i => f (ns i) (p i)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ p : S n, f n p) atTop (𝓝 0) := by
  classical
  refine tendsto_order.2 ⟨fun a ha => (not_lt_bot ha).elim, ?_⟩
  intro b hb
  by_contra he
  have hfreq : ∃ᶠ n : ℕ in atTop, b ≤ ⨆ p : S n, f n p := by
    simpa only [Filter.Frequently, not_le] using he
  obtain ⟨a, ha, hab⟩ := exists_between hb
  obtain ⟨ns, hns, hnsb⟩ : ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ i, b ≤ ⨆ p : S (ns i), f (ns i) p := by
    choose u hu hub using frequently_atTop.mp hfreq
    obtain ⟨v, hv, huv⟩ := strictMono_subseq_of_id_le hu
    exact ⟨u ∘ v, huv, fun i => hub (v i)⟩
  have hp (i : ℕ) : ∃ p : S (ns i), a < f (ns i) p := by
    by_contra! hevery
    exact (not_lt_of_ge (iSup_le hevery)) (hab.trans_le (hnsb i))
  choose p hp using hp
  obtain ⟨i, hi⟩ := ((tendsto_order.mp (h ns hns p)).2 a ha).exists
  exact (not_lt_of_ge (hp i).le) hi

noncomputable def aux_threshold_base (n : ℕ) : ℝ := (9 / 4 : ℝ) * (Real.log n) ^ 2 / n

noncomputable def aux_threshold_raw (n : ℕ) : ℝ :=
  aux_threshold_base n * (1 + (Real.log n)⁻¹)

noncomputable def aux_pStar (n : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  if h : 2 ≤ n ∧ aux_threshold_raw n < 1 / 2 then
    ⟨aux_threshold_raw n, by
      have hn : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have hl := Real.log_pos hn
      exact ⟨by unfold aux_threshold_raw aux_threshold_base; positivity, h.2.trans (by norm_num)⟩⟩
  else ⟨1 / 2, by norm_num⟩

lemma aux_threshold_raw_tendsto : Tendsto aux_threshold_raw atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ => (Real.log x)^2 / x) atTop (𝓝 0) := by
    have h := Asymptotics.IsLittleO.tendsto_div_nhds_zero
      (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num))
    simpa only [Real.rpow_one, ← Real.rpow_natCast, Nat.cast_ofNat] using h
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbase : Tendsto aux_threshold_base atTop (𝓝 0) := by
    unfold aux_threshold_base
    simp_rw [mul_div_assoc]
    simpa only [mul_zero, Function.comp_apply] using!
      (tendsto_const_nhds (x := (9 / 4 : ℝ))).mul (hsq.comp hn)
  have hinv := (Real.tendsto_log_atTop.comp hn).inv_tendsto_atTop
  have hterm : Tendsto (fun n : ℕ => 1 + (Real.log n)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_apply] using! (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  unfold aux_threshold_raw
  simpa only [zero_mul] using! hbase.mul hterm

lemma aux_threshold_choice :
    ∀ᶠ n : ℕ in atTop,
      (aux_pStar n : ℝ) = aux_threshold_raw n ∧
      aux_threshold_base n < (aux_pStar n : ℝ) ∧
      min (aux_pStar n : ℝ) (1 - (aux_pStar n : ℝ)) = (aux_pStar n : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    aux_threshold_raw_tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn hb
  have hchoice : (aux_pStar n : ℝ) = aux_threshold_raw n := by
    unfold aux_pStar
    rw [dif_pos ⟨hn, hb⟩]
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn'
  refine ⟨hchoice, ?_, min_eq_left (by rw [hchoice]; linarith)⟩
  rw [hchoice, aux_threshold_raw]
  have hbase : 0 < aux_threshold_base n := by unfold aux_threshold_base; positivity
  exact lt_mul_of_one_lt_right hbase (lt_add_of_pos_right _ (inv_pos.mpr hl))

lemma aux_threshold_regions {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let C := (9 / 4 : ℝ) * (1 - δ / 2)
    0 < C ∧ C < 9 / 4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ p : unitInterval,
        let d := min (aux_pStar n : ℝ) (1 - (aux_pStar n : ℝ))
        ((aux_pStar n : ℝ) + δ * d ≤ (p : ℝ) →
          (9 / 4 : ℝ) * (1 + δ) * (Real.log n)^2 ≤ (p : ℝ) * n) ∧
        ((p : ℝ) ≤ (aux_pStar n : ℝ) - δ * d →
          (p : ℝ) * n ≤ C * (Real.log n)^2) := by
  dsimp only
  obtain ⟨hδ₀, hδ₁⟩ := hδ
  refine ⟨by linarith, by linarith, ?_⟩
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hn
  have hbound : 0 < δ / 2 := by positivity
  have hsmall := hlog.inv_tendsto_atTop.eventually_lt_const hbound
  filter_upwards [aux_threshold_choice, eventually_ge_atTop (2 : ℕ), hsmall] with n ht hn hr
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn₀ : (0 : ℝ) < n := by linarith
  have hlog' := Real.log_pos hn'
  have hinv := inv_pos.mpr hlog'
  change (Real.log (n : ℝ))⁻¹ < δ / 2 at hr
  have hraw : aux_threshold_raw n * n = (9 / 4 : ℝ) * (Real.log n)^2 *
      (1 + (Real.log n)⁻¹) := by
    unfold aux_threshold_raw aux_threshold_base
    field_simp
  intro p
  rw [ht.2.2, ht.1]
  constructor
  · intro hp
    calc
      _ = ((9 / 4 : ℝ) * (Real.log n)^2) * (1 + δ) := by ring
      _ ≤ (aux_threshold_raw n * n) * (1 + δ) := by
        rw [hraw]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) (by linarith)) (by linarith)
      _ = (aux_threshold_raw n + δ * aux_threshold_raw n) * n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp hn₀.le
  · intro hp
    have hs : (1 - δ) * (1 + (Real.log (n : ℝ))⁻¹) ≤ 1 - δ / 2 := by
      nlinarith [mul_nonneg (show 0 ≤ (Real.log (n : ℝ))⁻¹ by positivity) hδ₀.le]
    calc
      _ ≤ (aux_threshold_raw n - δ * aux_threshold_raw n) * n :=
        mul_le_mul_of_nonneg_right hp hn₀.le
      _ = (1 - δ) * (aux_threshold_raw n * n) := by ring
      _ = ((9 / 4 : ℝ) * (Real.log n)^2) * ((1 - δ) * (1 + (Real.log n)⁻¹)) := by rw [hraw]; ring
      _ ≤ ((9 / 4 : ℝ) * (Real.log n)^2) * (1 - δ / 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring

def aux_manMessage {n : ℕ} (p : Profile n) (M : PartialMatching n) (m w : Fin n) : Prop :=
  ∀ v, (m, v) ∈ M.pairs → p.manRank m w ≤ p.manRank m v

def aux_womanMessage {n : ℕ} (p : Profile n) (M : PartialMatching n) (m w : Fin n) : Prop :=
  ∀ u, (u, w) ∈ M.pairs → p.womanRank w m ≤ p.womanRank w u

lemma aux_message_fixed {n : ℕ} {p : Profile n} {A : Admissibility n}
    {M : PartialMatching n} (hM : IsPartialStable p A M) (m w : Fin n) :
    (aux_manMessage p M m w ↔
      ∀ v, A (m, v) → p.manRank m v < p.manRank m w → ¬ aux_womanMessage p M m v) ∧
    (aux_womanMessage p M m w ↔
      ∀ u, A (u, w) → p.womanRank w u < p.womanRank w m → ¬ aux_manMessage p M u w) ∧
    (A (m, w) → ((m, w) ∈ M.pairs ↔ aux_manMessage p M m w ∧ aux_womanMessage p M m w)) := by
  classical
  have hm : ∀ {u v}, ¬ (u, v) ∈ M.pairs → aux_manMessage p M u v →
      ∀ v', (u, v') ∈ M.pairs → p.manRank u v < p.manRank u v' := by
    intro u v huv h v' hv'
    apply lt_of_le_of_ne (h v' hv')
    intro heq
    exact huv ((p.manRank u).injective heq ▸ hv')
  have hw : ∀ {u v}, ¬ (u, v) ∈ M.pairs → aux_womanMessage p M u v →
      ∀ u', (u', v) ∈ M.pairs → p.womanRank v u < p.womanRank v u' := by
    intro u v huv h u' hu'
    apply lt_of_le_of_ne (h u' hu')
    intro heq
    exact huv ((p.womanRank v).injective heq ▸ hu')
  have hselfM {u v} (h : (u, v) ∈ M.pairs) : aux_manMessage p M u v := by
    intro v' hv'
    have he := congrArg Prod.snd (M.left_inj h hv' rfl)
    change v = v' at he
    rw [he]
  have hselfW {u v} (h : (u, v) ∈ M.pairs) : aux_womanMessage p M u v := by
    intro u' hu'
    have he := congrArg Prod.fst (M.right_inj h hu' rfl)
    change u = u' at he
    rw [he]
  refine ⟨?_, ?_, fun ha => ⟨fun h => ⟨hselfM h, hselfW h⟩, ?_⟩⟩
  · constructor
    · intro h v ha hlt hb
      have hnot : (m, v) ∉ M.pairs := fun hv => (not_lt_of_ge (h v hv)) hlt
      have hyes : aux_manMessage p M m v := fun v' hv' => hlt.le.trans (h v' hv')
      exact hM.2 m v ⟨ha, hm hnot hyes, hw hnot hb⟩
    · intro h v hv
      exact le_of_not_gt fun hlt => h v (hM.1 _ hv) hlt (hselfW hv)
  · constructor
    · intro h u ha hlt hb
      have hnot : (u, w) ∉ M.pairs := fun hu => (not_lt_of_ge (h u hu)) hlt
      have hyes : aux_womanMessage p M u w := fun u' hu' => hlt.le.trans (h u' hu')
      exact hM.2 u w ⟨ha, hm hnot hb, hw hnot hyes⟩
    · intro h u hu
      exact le_of_not_gt fun hlt => h u (hM.1 _ hu) hlt (hselfM hu)
  · rintro ⟨h₁, h₂⟩
    by_contra hnot
    exact hM.2 m w ⟨ha, hm hnot h₁, hw hnot h₂⟩

def aux_messageUpdate {E : Type*} (better : E → E → Prop) (a : E → Prop) (e : E) : Prop :=
  ∀ f, better e f → ¬ a f

def aux_messageBounds {E : Type*} (better : E → E → Prop) : ℕ → (E → Prop) × (E → Prop)
  | 0 => (fun _ => False, fun _ => True)
  | k + 1 => (aux_messageUpdate better (aux_messageBounds better k).2,
      aux_messageUpdate better (aux_messageBounds better k).1)

lemma aux_message_antitone {E : Type*} (better : E → E → Prop) :
    Antitone (aux_messageUpdate better) :=
  fun _ _ hab _ h f hf haf => h f hf (hab f haf)

lemma aux_message_bounds {E : Type*} (better : E → E → Prop) {a : E → Prop}
    (ha : aux_messageUpdate better a = a) :
    Monotone (fun k => (aux_messageBounds better k).1) ∧
    Antitone (fun k => (aux_messageBounds better k).2) ∧
    ∀ k, (aux_messageBounds better k).1 ≤ a ∧ a ≤ (aux_messageBounds better k).2 := by
  have hanti := aux_message_antitone better
  have hstep (k : ℕ) :
      (aux_messageBounds better k).1 ≤ (aux_messageBounds better (k + 1)).1 ∧
      (aux_messageBounds better (k + 1)).2 ≤ (aux_messageBounds better k).2 := by
    induction k with
    | zero => exact ⟨fun _ h => h.elim, fun _ _ => trivial⟩
    | succ k ih => exact ⟨hanti ih.2, hanti ih.1⟩
  refine ⟨monotone_nat_of_le_succ fun k => (hstep k).1,
    antitone_nat_of_succ_le fun k => (hstep k).2, ?_⟩
  intro k
  induction k with
  | zero => exact ⟨fun _ h => h.elim, fun _ _ => trivial⟩
  | succ k ih =>
    change aux_messageUpdate better (aux_messageBounds better k).2 ≤ a ∧
      a ≤ aux_messageUpdate better (aux_messageBounds better k).1
    exact ⟨by simpa [ha] using hanti ih.2, by simpa [ha] using hanti ih.1⟩

def aux_messageReach {E : Type*} (better : E → E → Prop) (e : E) : ℕ → Set E
  | 0 => {e}
  | k + 1 => {e} ∪ ⋃ f : {f // better e f}, aux_messageReach better f.1 k

lemma aux_message_bounds_local {E : Type*} {better better' : E → E → Prop}
    (k : ℕ) (e : E)
    (h : ∀ u ∈ aux_messageReach better e k, ∀ v, better u v ↔ better' u v) :
    ((aux_messageBounds better k).1 e ↔ (aux_messageBounds better' k).1 e) ∧
    ((aux_messageBounds better k).2 e ↔ (aux_messageBounds better' k).2 e) := by
  induction k generalizing e with
  | zero => exact ⟨Iff.rfl, Iff.rfl⟩
  | succ k ih =>
    have he := h e (Or.inl rfl)
    have hf (f : E) (hf : better e f) :=
      ih f fun u hu => h u (Or.inr (Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hu⟩))
    simp only [aux_messageBounds, aux_messageUpdate]
    constructor
    · constructor
      · intro h₁ f h₂
        have hf' := (he f).mpr h₂
        exact fun h₃ => h₁ f hf' ((hf f hf').2.mpr h₃)
      · intro h₁ f h₂ h₃
        exact h₁ f ((he f).mp h₂) ((hf f h₂).2.mp h₃)
    · constructor
      · intro h₁ f h₂
        have hf' := (he f).mpr h₂
        exact fun h₃ => h₁ f hf' ((hf f hf').1.mpr h₃)
      · intro h₁ f h₂ h₃
        exact h₁ f ((he f).mp h₂) ((hf f h₂).1.mp h₃)

def aux_marketMessageRelation {n : ℕ} (p : Profile n) (A : Admissibility n) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → Prop
  | .inl (m, w), .inr (m', v) => m = m' ∧ A (m, v) ∧ p.manRank m v < p.manRank m w
  | .inr (m, w), .inl (u, w') => w = w' ∧ A (u, w) ∧ p.womanRank w u < p.womanRank w m
  | _, _ => False

def aux_marketMessage {n : ℕ} (p : Profile n) (M : PartialMatching n) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → Prop
  | .inl (m, w) => aux_manMessage p M m w
  | .inr (m, w) => aux_womanMessage p M m w

lemma aux_marketMessage_fixed {n : ℕ} {p : Profile n} {A : Admissibility n}
    {M : PartialMatching n} (hM : IsPartialStable p A M) :
    aux_messageUpdate (aux_marketMessageRelation p A) (aux_marketMessage p M) =
      aux_marketMessage p M := by
  funext e
  apply propext
  rcases e with ⟨m, w⟩ | ⟨m, w⟩
  · constructor
    · intro h
      exact (aux_message_fixed hM m w).1.mpr fun v ha hv => h (.inr (m, v)) ⟨rfl, ha, hv⟩
    · intro h f hf
      rcases f with ⟨u, v⟩ | ⟨u, v⟩
      · exact hf.elim
      · obtain ⟨rfl, ha, hv⟩ := hf
        exact (aux_message_fixed hM m w).1.mp h v ha hv
  · constructor
    · intro h
      exact (aux_message_fixed hM m w).2.1.mpr fun u ha hu => h (.inl (u, w)) ⟨rfl, ha, hu⟩
    · intro h f hf
      rcases f with ⟨u, v⟩ | ⟨u, v⟩
      · obtain ⟨rfl, ha, hu⟩ := hf
        exact (aux_message_fixed hM m w).2.1.mp h u ha hu
      · exact hf.elim

def aux_rotationCandidate {n : ℕ} (p : Profile n) (A : Admissibility n) (M : Matching n)
    (m w : Fin n) : Prop :=
  A (m, w) ∧ p.manRank m (M m) < p.manRank m w ∧
    p.womanRank w m < p.womanRank w (M.symm w)


noncomputable def aux_rotationSuccessor {n : ℕ} (p : Profile n) (A : Admissibility n)
    (M : Matching n) (m : Fin n) : Option (Fin n) := by
  classical
  let I := (Finset.univ.filter fun w => aux_rotationCandidate p A M m w).map
    (p.manRank m).toEmbedding
  exact if h : I.Nonempty then some (M.symm ((p.manRank m).symm (I.min' h))) else none

lemma aux_rotation_successor {n : ℕ} (p : Profile n) (A : Admissibility n)
    (M : Matching n) (m : Fin n) :
    (aux_rotationSuccessor p A M m = none ↔ ∀ w, ¬ aux_rotationCandidate p A M m w) ∧
    ∀ j, aux_rotationSuccessor p A M m = some j ↔
      aux_rotationCandidate p A M m (M j) ∧
        ∀ w, aux_rotationCandidate p A M m w → p.manRank m (M j) ≤ p.manRank m w := by
  classical
  let I := (Finset.univ.filter fun w => aux_rotationCandidate p A M m w).map
    (p.manRank m).toEmbedding
  have hI (w : Fin n) : p.manRank m w ∈ I ↔ aux_rotationCandidate p A M m w := by
    simp [I]
  have hIl (r : Fin n) : r ∈ I ↔ aux_rotationCandidate p A M m ((p.manRank m).symm r) := by
    simpa using hI ((p.manRank m).symm r)
  unfold aux_rotationSuccessor
  change ((if h : I.Nonempty then some (M.symm ((p.manRank m).symm (I.min' h))) else none)
    = none ↔ _) ∧
    ∀ j, (if h : I.Nonempty then some (M.symm ((p.manRank m).symm (I.min' h))) else none)
      = some j ↔ _
  by_cases hi : I.Nonempty
  · rw [dif_pos hi]
    constructor
    · obtain ⟨r, hr⟩ := hi
      exact ⟨(fun h => by cases h), fun h => (h _ ((hIl r).mp hr)).elim⟩
    · intro j
      simp only [Option.some.injEq]
      have he : M.symm ((p.manRank m).symm (I.min' hi)) = j ↔
          I.min' hi = p.manRank m (M j) := by
        constructor
        · intro h
          rw [← h]
          simp
        · intro h
          rw [h]
          simp
      rw [he]
      constructor
      · intro hh
        refine ⟨(hI _).mp (hh ▸ I.min'_mem hi), ?_⟩
        intro w hw
        rw [← hh]
        exact I.min'_le _ ((hI w).mpr hw)
      · rintro ⟨hj, hmin⟩
        refine le_antisymm (I.min'_le _ ((hI _).mpr hj)) ?_
        simpa using hmin _ ((hIl _).mp (I.min'_mem hi))
  · rw [dif_neg hi]
    have hn (w : Fin n) : ¬ aux_rotationCandidate p A M m w :=
      fun h => hi ⟨_, (hI w).mpr h⟩
    exact ⟨⟨fun _ => hn, fun _ => rfl⟩, fun j =>
      ⟨(fun h => by cases h), fun h => (hn _ h.1).elim⟩⟩

noncomputable def aux_gamma_density (m : ℕ) (z : ℝ) : ℝ :=
  z ^ (m - 1) * Real.exp (-z) / ((m - 1).factorial : ℝ)

lemma aux_gamma_mgf (m : ℕ) (hm : 1 ≤ m) {l : ℝ} (hl : l < 1) :
    (∫ z : ℝ in Set.Ioi 0, Real.exp (l * z) * aux_gamma_density m z) =
      (1 - l)⁻¹ ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hr : 0 < 1 - l := by linarith
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr
  rw [Real.Gamma_nat_eq_factorial, one_div] at h
  have hleft (t : ℝ) : t ^ ((k : ℝ) + 1 - 1) = t ^ k := by
    rw [show (k : ℝ) + 1 - 1 = k by ring, Real.rpow_natCast]
  have hright : (1 - l)⁻¹ ^ ((k : ℝ) + 1) = (1 - l)⁻¹ ^ k.succ := by
    rw [← Nat.cast_succ, Real.rpow_natCast]
  simp_rw [hleft, hright] at h
  have heq : ∀ z : ℝ, Real.exp (l * z) * aux_gamma_density k.succ z =
      (z^k * Real.exp (-((1 - l) * z))) / (k.factorial : ℝ) := by
    intro z
    rw [aux_gamma_density, Nat.succ_sub_one, ← mul_div_assoc,
      mul_left_comm, ← Real.exp_add]
    congr 4
    ring
  simp_rw [heq]
  rw [integral_div, h]
  field_simp


lemma aux_gamma_tilt (m : ℕ) (hm : 1 ≤ m) (b z : ℝ) (hr : 1 - b / (m : ℝ) ≠ 0) :
    Real.exp (b / m * z) * aux_gamma_density m z =
      (1 - b / m)⁻¹ ^ m * ((1 - b / m) * aux_gamma_density m ((1 - b / m) * z)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  set r : ℝ := 1 - b / (k.succ : ℝ) with hre
  have har : b / (k.succ : ℝ) * z + -z = -(r * z) := by rw [hre]; ring
  have hpow : r⁻¹ ^ k * r ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr, one_pow]
  have hrpow : r⁻¹ ^ (k + 1) * (r * r ^ k) = 1 := by
    rw [pow_succ, show r⁻¹ ^ k * r⁻¹ * (r * r ^ k) =
      (r⁻¹ * r) * (r⁻¹ ^ k * r ^ k) by ring, inv_mul_cancel₀ hr, hpow, one_mul]
  simp only [aux_gamma_density, Nat.succ_sub_one, mul_pow]
  calc
    Real.exp (b / (k.succ : ℝ) * z) * (z^k * Real.exp (-z) / (k.factorial : ℝ)) =
        z^k * Real.exp (-(r * z)) / (k.factorial : ℝ) := by
          rw [← har, Real.exp_add]; ring
    _ = r⁻¹ ^ k.succ * (r * (r ^ k * z ^ k * Real.exp (-(r * z)) / (k.factorial : ℝ))) := by
      calc
        _ = (r⁻¹ ^ (k+1) * (r * r ^ k)) *
            (z^k * Real.exp (-(r * z)) / (k.factorial : ℝ)) := by rw [hrpow, one_mul]
        _ = _ := by rw [Nat.succ_eq_add_one, pow_succ]; ring

lemma aux_gamma_weight_mass (m : ℕ) (hm : 2 ≤ m) :
    (∫ z : ℝ in Set.Ioi 0, Real.exp ((Real.exp 1 - 1) / m * z) * aux_gamma_density m z) =
      (1 - (Real.exp 1 - 1) / m)⁻¹ ^ m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h := Real.exp_one_lt_three
  exact aux_gamma_mgf m (by omega) ((div_lt_one (by positivity)).mpr (by linarith))

lemma aux_gamma_weight_mass_bound (m : ℕ) (hm : 2 ≤ m)
    (hlarge : 2 * (Real.exp 1 - 1) ≤ m) :
    (∫ z : ℝ in Set.Ioi 0, Real.exp ((Real.exp 1 - 1) / m * z) * aux_gamma_density m z) ≤
      Real.exp (2 * (Real.exp 1 - 1)) := by
  rw [aux_gamma_weight_mass m hm]
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set b := Real.exp 1 - 1
  have hb : 0 ≤ b := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have hx : b / (m : ℝ) ≤ 1 / 2 := (div_le_iff₀ hm').mpr (by linarith)
  have hr : 0 < 1 - b / (m : ℝ) := by linarith
  have he : -Real.log (1 - b / (m : ℝ)) ≤ 2 * (b / m) := by
    have hl := Real.one_sub_inv_le_log_of_pos hr
    have hi : (1 - b / (m : ℝ))⁻¹ - 1 ≤ 2 * (b / m) := by
      rw [sub_le_iff_le_add]
      rw [← one_div]
      apply (div_le_iff₀ hr).2
      nlinarith [mul_nonneg (div_nonneg hb hm'.le) (show 0 ≤ 1 - 2 * (b / m) by linarith)]
    linarith
  calc
    _ = Real.exp ((m : ℝ) * (-Real.log (1 - b / (m : ℝ)))) := by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hr]
    _ ≤ Real.exp (2 * b) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (m : ℝ) * (2 * (b / m)) := mul_le_mul_of_nonneg_left he hm'.le
        _ = _ := by field_simp

lemma aux_binomial_shifted_sub_limit {p : ℕ → unitInterval} {c : ℝ} {N : ℕ → ℕ}
    (K : ℕ) (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 c))
    (hN : ∀ᶠ n in atTop, n - K ≤ N n ∧ N n ≤ n) :
    Tendsto (fun n => (N n : ℝ) * (p n : ℝ)) atTop (𝓝 c) := by
  have hp' := ProbabilityTheory.tendsto_zero_of_tendsto_mul_atTop hp
  have hgap : Tendsto (fun n : ℕ => ((n : ℝ) - (N n : ℝ)) * (p n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ => (K : ℝ) * (p n : ℝ)) atTop (𝓝 0) by simpa using hp'.const_mul (K : ℝ)) ?_ ?_
    · filter_upwards [hN] with n hn
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn.2)) (p n).2.1
    · filter_upwards [hN] with n hn
      have h : n ≤ N n + K := by omega
      have h' : (n : ℝ) ≤ (N n : ℝ) + (K : ℝ) := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_right (by linarith) (p n).2.1
  convert hp.sub hgap using 1
  · funext n
    ring
  · rw [sub_zero]

open Asymptotics in
lemma aux_binomial_shifted_limit {p : ℕ → unitInterval} {c : ℝ} {N : ℕ → ℕ}
    (K j : ℕ) (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 c))
    (hN : ∀ᶠ n in atTop, n - K ≤ N n ∧ N n ≤ n) :
    Tendsto (fun n => (N n).choose j * (p n : ℝ)^j * (1 - (p n : ℝ))^(N n - j))
      atTop (𝓝 (Real.exp (-c) * c^j / j.factorial)) := by
  have hp' := ProbabilityTheory.tendsto_zero_of_tendsto_mul_atTop hp
  have hNp := aux_binomial_shifted_sub_limit K hp hN
  have hNtop : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hN, eventually_ge_atTop (a + K)] with n hn ha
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
    aux_binomial_shifted_sub_limit (K + j) hp (by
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

lemma aux_poisson_bin_limit {p : ℕ → unitInterval} {c : ℝ} (K j : ℕ)
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ N : ℕ, n - K ≤ N → N ≤ n →
      |N.choose j * (p n : ℝ)^j * (1 - (p n : ℝ))^(N - j) -
        Real.exp (-c) * c^j / j.factorial| < ε := by
  classical
  intro ε hε
  let bad (n N : ℕ) : Prop := n - K ≤ N ∧ N ≤ n ∧
    ε ≤ |N.choose j * (p n : ℝ)^j * (1 - (p n : ℝ))^(N - j) -
      Real.exp (-c) * c^j / j.factorial|
  let pick (n : ℕ) : ℕ := if h : ∃ N, bad n N then h.choose else n
  have hN : ∀ᶠ n in atTop, n - K ≤ pick n ∧ pick n ≤ n := .of_forall fun n => by
    by_cases h : ∃ N, bad n N
    · rw [show pick n = h.choose by simp [pick, h]]
      exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
    · simp [pick, h]
  have hlim := aux_binomial_shifted_limit K j hp hN
  have hdist := (Metric.tendsto_nhds.mp hlim) ε hε
  filter_upwards [hdist] with n hn N h₁ h₂
  by_contra! h₃
  have h : ∃ N, bad n N := ⟨N, h₁, h₂, h₃⟩
  rw [show pick n = h.choose by simp [pick, h], Real.dist_eq] at hn
  exact (not_lt_of_ge h.choose_spec.2.2) hn

lemma aux_esymm_cons {R : Type*} [CommSemiring R] (x : R) (s : Multiset R) (k : ℕ) :
    (x ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + x * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, ← Multiset.sum_map_mul_left]

lemma aux_esymm_nonneg {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) (k : ℕ) :
    0 ≤ s.esymm k := by
  unfold Multiset.esymm
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  exact Multiset.prod_nonneg fun a ha => hs a (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 ha)

lemma aux_esymm_pair_le (a b : ℝ) {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) (k : ℕ) :
    (a ::ₘ b ::ₘ s).esymm k ≤ (((a + b) / 2) ::ₘ ((a + b) / 2) ::ₘ s).esymm k := by
  rcases k with _ | _ | k
  · simp [Multiset.esymm]
  · have hzero (t : Multiset ℝ) : t.esymm 0 = 1 := by simp [Multiset.esymm]
    simp only [aux_esymm_cons, hzero, mul_one]
    linarith
  · simp only [aux_esymm_cons]
    have h := mul_nonneg (sq_nonneg (a - b)) (aux_esymm_nonneg hs k)
    nlinarith only [h]

noncomputable def aux_esymmEval {ι : Type*} [Fintype ι] (k : ℕ) (v : ι → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ s, v i

lemma aux_esymmEval_pair_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (i j : ι) (hij : i ≠ j) (k : ℕ) :
    let u := (v i + v j) / 2
    let w := Function.update (Function.update v i u) j u
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = (∑ a, v a) ∧
      aux_esymmEval k v ≤ aux_esymmEval k w ∧
      (v i ≠ v j → (∑ a, (w a)^2) < (∑ a, (v a)^2)) := by
  dsimp only
  let u := (v i + v j) / 2
  let w := Function.update (Function.update v i u) j u
  let s := (Finset.univ.erase j).erase i
  have his : i ∉ s := Finset.notMem_erase _ _
  have hjs : j ∉ s := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
  have hji : j ∉ Finset.cons i s his := by simp [hij.symm, hjs]
  have hu : (Finset.univ : Finset ι) = Finset.cons j (Finset.cons i s his) hji := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_cons, true_iff]
    by_cases h₁ : a = j
    · exact Or.inl h₁
    by_cases h₂ : a = i
    · exact Or.inr (Or.inl h₂)
    exact Or.inr (Or.inr (by simp [s, h₁, h₂]))
  have hwi : w i = u := by simp [w, hij]
  have hwj : w j = u := by simp [w]
  have hwother (a : ι) (ha : a ∈ s) : w a = v a := by
    have h₁ := (Finset.mem_erase.mp ha).1
    have h₂ := (Finset.mem_erase.mp ((Finset.mem_erase.mp ha).2)).1
    simp [w, Function.update_of_ne h₁, Function.update_of_ne h₂]
  have hsum (g : ℝ → ℝ) :
      (∑ a, g (w a)) = g u + g u + ∑ a ∈ s, g (v a) := by
    conv_lhs => rw [show (Finset.univ : Finset ι) = _ from hu]
    simp only [Finset.sum_cons, hwi, hwj]
    rw [Finset.sum_congr rfl (fun a ha => congrArg g (hwother a ha))]
    ring
  have hsum' (g : ℝ → ℝ) :
      (∑ a, g (v a)) = g (v j) + g (v i) + ∑ a ∈ s, g (v a) := by
    conv_lhs => rw [show (Finset.univ : Finset ι) = _ from hu]
    simp only [Finset.sum_cons]
    ring
  have hval (f : ι → ℝ) : aux_esymmEval k f =
      (f j ::ₘ f i ::ₘ s.val.map f).esymm k := by
    unfold aux_esymmEval
    rw [← Finset.esymm_map_val, hu]
    simp only [Finset.cons_val, Multiset.map_cons]
  have hmap : s.val.map w = s.val.map v :=
    Multiset.map_congr rfl fun a ha => hwother a (Finset.mem_def.mpr ha)
  change (∀ a, 0 ≤ w a) ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    by_cases h₁ : a = j
    · rw [h₁, hwj]; exact div_nonneg (add_nonneg (hv i) (hv j)) (by norm_num)
    by_cases h₂ : a = i
    · rw [h₂, hwi]; exact div_nonneg (add_nonneg (hv i) (hv j)) (by norm_num)
    rw [hwother a (by simp [s, h₁, h₂])]
    exact hv a
  · have h₁ := hsum id
    have h₂ := hsum' id
    dsimp [id] at h₁ h₂
    rw [h₁, h₂]
    dsimp [u]
    ring
  · rw [hval v, hval w, hmap, hwi, hwj]
    have h := aux_esymm_pair_le (v j) (v i) (s := s.val.map v)
      (fun a ha => by obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact hv b) k
    simpa only [add_comm (v j) (v i)] using h
  · intro hne
    rw [hsum (fun x => x^2), hsum' (fun x => x^2)]
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    dsimp [u]
    nlinarith only [hp]

lemma aux_esymm {m : ℕ} (hm : 0 < m) (k : ℕ) (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    aux_esymmEval k v ≤ (m.choose k : ℝ) * ((∑ i, v i) / m)^k := by
  classical
  let T := ∑ i, v i
  let S : Set (Fin m → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = T}
  have hSv : v ∈ S := ⟨hv, rfl⟩
  have hcSum : Continuous (fun w : Fin m → ℝ => ∑ i, w i) := by fun_prop
  have hcE : Continuous (aux_esymmEval (ι := Fin m) k) := by
    unfold aux_esymmEval
    fun_prop
  have hScompact : IsCompact S := by
    have he : S = Set.univ.pi (fun _ => Set.Icc 0 T) ∩ {w | (∑ i, w i) = T} := by
      ext w
      constructor
      · rintro ⟨hw, ht⟩
        exact ⟨fun i _ => ⟨hw i, ht ▸ Finset.single_le_sum (f := w)
          (fun a _ => hw a) (Finset.mem_univ i)⟩, ht⟩
      · rintro ⟨hw, ht⟩
        exact ⟨fun i => (hw i (Set.mem_univ _)).1, ht⟩
    rw [he]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq hcSum continuous_const)
  obtain ⟨v₀, hv₀, hmax₀⟩ := hScompact.exists_isMaxOn ⟨v, hSv⟩ hcE.continuousOn
  let Smax := S ∩ {w | aux_esymmEval k w = aux_esymmEval k v₀}
  have hSc : IsCompact Smax := hScompact.inter_right (isClosed_eq hcE continuous_const)
  have hcont : Continuous (fun w : Fin m → ℝ => ∑ i, (w i)^2) := by fun_prop
  obtain ⟨z, hz, hzmin⟩ := hSc.exists_isMinOn ⟨v₀, hv₀, rfl⟩ hcont.continuousOn
  have hzS : z ∈ S := hz.1
  have hzmax : aux_esymmEval k z = aux_esymmEval k v₀ := hz.2
  have hzconst (i j : Fin m) : z i = z j := by
    by_contra hne
    have hij : i ≠ j := fun he => hne (congrArg z he)
    obtain ⟨hp, hsum, he, hsq⟩ := aux_esymmEval_pair_average z hzS.1 i j hij k
    let w := Function.update (Function.update z i ((z i + z j) / 2)) j ((z i + z j) / 2)
    have hwS : w ∈ S := ⟨hp, hsum.trans hzS.2⟩
    have hwMax : w ∈ Smax := ⟨hwS, le_antisymm (isMaxOn_iff.mp hmax₀ w hwS)
      (hzmax ▸ he)⟩
    exact (not_lt_of_ge (isMinOn_iff.mp hzmin w hwMax)) (hsq hne)
  have hzavg (j : Fin m) : z j = T / m := by
    have hs : (∑ i, z i) = (m : ℝ) * z j := by
      rw [Finset.sum_congr rfl (fun i _ => hzconst i j)]
      simp
    apply (eq_div_iff (by exact_mod_cast hm.ne')).2
    rw [mul_comm, ← hs]
    exact hzS.2
  calc
    _ ≤ aux_esymmEval k v₀ := isMaxOn_iff.mp hmax₀ _ hSv
    _ = aux_esymmEval k z := hzmax.symm
    _ = _ := by
      unfold aux_esymmEval
      have hprod (s : Finset (Fin m)) : (∏ i ∈ s, z i) = (T / m) ^ s.card := by
        simp_rw [hzavg, Finset.prod_const]
      rw [Finset.sum_congr rfl (fun s hs => by
        rw [hprod, (Finset.mem_powersetCard.mp hs).2])]
      simp [T]

/-- A recipient holds the highest-ranked of the proposals she has received. -/
def aux_daHeld {n : ℕ} (p : Profile n) (s : Finset (Fin n × Fin n)) (m w : Fin n) : Prop :=
  (m, w) ∈ s ∧ ∀ u, (u, w) ∈ s → p.womanRank w m ≤ p.womanRank w u

/-- The proposer is free and proposes to his best untried admissible recipient. -/
def aux_daEligible {n : ℕ} (p : Profile n) (A : Admissibility n)
    (s : Finset (Fin n × Fin n)) (m w : Fin n) : Prop :=
  (∀ z, ¬ aux_daHeld p s m z) ∧ A (m, w) ∧ (m, w) ∉ s ∧
    ∀ z, A (m, z) → (m, z) ∉ s → p.manRank m w ≤ p.manRank m z

def aux_daStep {n : ℕ} (p : Profile n) (A : Admissibility n)
    (s t : Finset (Fin n × Fin n)) : Prop :=
  ∃ m w, aux_daEligible p A s m w ∧ t = insert (m, w) s

def aux_daReachable {n : ℕ} (p : Profile n) (A : Admissibility n) :
    Finset (Fin n × Fin n) → Prop :=
  Relation.ReflTransGen (aux_daStep p A) ∅

lemma aux_da_held_exists {n : ℕ} {p : Profile n} {s : Finset (Fin n × Fin n)} {m w : Fin n}
    (h : (m, w) ∈ s) : ∃ u, aux_daHeld p s u w := by
  classical
  let I := (Finset.univ.filter (fun u => (u, w) ∈ s)).map (p.womanRank w).toEmbedding
  have hI (v : Fin n) : p.womanRank w v ∈ I ↔ (v, w) ∈ s := by simp [I]
  have hne : I.Nonempty := ⟨_, (hI m).mpr h⟩
  let u := (p.womanRank w).symm (I.min' hne)
  have hu : p.womanRank w u = I.min' hne := (p.womanRank w).apply_symm_apply _
  refine ⟨u, (hI u).mp (hu.symm ▸ I.min'_mem hne), ?_⟩
  intro v hv
  rw [hu]
  exact I.min'_le _ ((hI v).mpr hv)

lemma aux_da_held_antitone {n : ℕ} (p : Profile n) {s t : Finset (Fin n × Fin n)}
    (hst : s ⊆ t) {m w : Fin n} (h : aux_daHeld p s m w) :
    ∃ u, aux_daHeld p t u w ∧ p.womanRank w u ≤ p.womanRank w m := by
  obtain ⟨u, hu⟩ := aux_da_held_exists (p := p) (hst h.1)
  exact ⟨u, hu, hu.2 m (hst h.1)⟩

lemma aux_da_held_backward {n : ℕ} {p : Profile n} {s t : Finset (Fin n × Fin n)}
    (hst : s ⊆ t) {m w : Fin n} (h : aux_daHeld p t m w) (hs : (m, w) ∈ s) :
    aux_daHeld p s m w := ⟨hs, fun u hu => h.2 u (hst hu)⟩

lemma aux_da_invariants {n : ℕ} {p : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : aux_daReachable p A s) :
    (∀ e ∈ s, A e) ∧
    (∀ m w v, aux_daHeld p s m w → aux_daHeld p s m v → w = v) ∧
    (∀ m w z, (m, w) ∈ s → A (m, z) → p.manRank m z < p.manRank m w → (m, z) ∈ s) := by
  classical
  induction hs with
  | refl => simp [aux_daHeld]
  | @tail s t hs ht ih =>
    obtain ⟨m, w, hs₁, rfl⟩ := ht
    have hsub : s ⊆ insert (m, w) s := Finset.subset_insert _ _
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hs₁.2.1
      · exact ih.1 _ he
    · intro u z v hz hv
      rcases Finset.mem_insert.mp hz.1 with he | he
      · have hm : u = m := congrArg Prod.fst he
        have hw : z = w := congrArg Prod.snd he
        subst u
        subst z
        rcases Finset.mem_insert.mp hv.1 with hv' | hv'
        · exact (congrArg Prod.snd hv').symm
        · exact (hs₁.1 v (aux_da_held_backward hsub hv hv')).elim
      · rcases Finset.mem_insert.mp hv.1 with he' | he'
        · have hm : u = m := congrArg Prod.fst he'
          subst u
          exact (hs₁.1 z (aux_da_held_backward hsub hz he)).elim
        · exact ih.2.1 u z v (aux_da_held_backward hsub hz he)
            (aux_da_held_backward hsub hv he')
    · intro u v z huv hz hlt
      rcases Finset.mem_insert.mp huv with he | he
      · have hm : u = m := congrArg Prod.fst he
        have hw : v = w := congrArg Prod.snd he
        subst u
        subst v
        by_cases h : (m, z) ∈ s
        · exact hsub h
        · exact (not_lt_of_ge (hs₁.2.2.2 z hz h) hlt).elim
      · exact hsub (ih.2.2 u v z he hz hlt)

noncomputable def aux_daMatching {n : ℕ} (p : Profile n) (A : Admissibility n)
    (s : Finset (Fin n × Fin n)) (hs : aux_daReachable p A s) : PartialMatching n := by
  classical
  refine ⟨s.filter (fun e => aux_daHeld p s e.1 e.2), ?_, ?_⟩
  · rintro ⟨u, w⟩ hu ⟨v, z⟩ hv h
    change u = v at h
    subst v
    exact Prod.ext rfl ((aux_da_invariants hs).2.1 _ _ _
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
  · rintro ⟨u, w⟩ hu ⟨v, z⟩ hv h
    change w = z at h
    subst z
    have hu' : aux_daHeld p s u w := (Finset.mem_filter.mp hu).2
    have hv' : aux_daHeld p s v w := (Finset.mem_filter.mp hv).2
    exact Prod.ext ((p.womanRank w).injective (le_antisymm (hu'.2 v hv'.1) (hv'.2 u hu'.1))) rfl

lemma aux_da_mem_matching {n : ℕ} {p : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : aux_daReachable p A s) (m w : Fin n) :
    (m, w) ∈ (aux_daMatching p A s hs).pairs ↔ aux_daHeld p s m w := by
  classical
  change (m, w) ∈ s.filter (fun e => aux_daHeld p s e.1 e.2) ↔ _
  exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma aux_da_terminate {n : ℕ} (p : Profile n) (A : Admissibility n)
    (s : Finset (Fin n × Fin n)) :
    ∃ t, Relation.ReflTransGen (aux_daStep p A) s t ∧ ∀ u, ¬ aux_daStep p A t u := by
  classical
  let budget (s : Finset (Fin n × Fin n)) := Fintype.card (Fin n × Fin n) - s.card
  induction s using (InvImage.wf budget Nat.lt_wfRel.wf).induction with
  | h s ih =>
    by_cases h : ∃ u, aux_daStep p A s u
    · obtain ⟨u, hu⟩ := h
      have hsize : u.card = s.card + 1 := by
        obtain ⟨m, w, he, rfl⟩ := hu
        exact Finset.card_insert_of_notMem he.2.2.1
      have hle := Finset.card_le_univ u
      have hdecr : budget u < budget s := by dsimp [budget]; omega
      obtain ⟨t, ht, hend⟩ := ih u hdecr
      exact ⟨t, (Relation.ReflTransGen.single hu).trans ht, hend⟩
    · exact ⟨s, .refl, fun u hu => h ⟨u, hu⟩⟩

lemma aux_da_stable {n : ℕ} {p : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : aux_daReachable p A s)
    (hterminal : ∀ t, ¬ aux_daStep p A s t) :
    IsPartialStable p A (aux_daMatching p A s hs) := by
  classical
  have hinv := aux_da_invariants hs
  refine ⟨?_, ?_⟩
  · rintro ⟨m, w⟩ he
    exact hinv.1 _ ((aux_da_mem_matching hs m w).mp he).1
  · rintro m w ⟨ha, hm, hw⟩
    have hproposed : (m, w) ∈ s := by
      by_contra hno
      have hfree : ∀ z, ¬ aux_daHeld p s m z := by
        intro z hz
        exact hno (hinv.2.2 m z w hz.1 ha (hm z ((aux_da_mem_matching hs m z).mpr hz)))
      let I := (Finset.univ.filter (fun z => A (m, z) ∧ (m, z) ∉ s)).map
        (p.manRank m).toEmbedding
      have hI (z : Fin n) : p.manRank m z ∈ I ↔ A (m, z) ∧ (m, z) ∉ s := by simp [I]
      have hi : I.Nonempty := ⟨_, (hI w).mpr ⟨ha, hno⟩⟩
      let z := (p.manRank m).symm (I.min' hi)
      have hz : p.manRank m z = I.min' hi := (p.manRank m).apply_symm_apply _
      have hz' := (hI z).mp (hz.symm ▸ I.min'_mem hi)
      apply hterminal (insert (m, z) s)
      refine ⟨m, z, ⟨hfree, hz'.1, hz'.2, ?_⟩, rfl⟩
      intro v hv hv'
      rw [hz]
      exact I.min'_le _ ((hI v).mpr ⟨hv, hv'⟩)
    obtain ⟨u, hu⟩ := aux_da_held_exists (p := p) hproposed
    exact (not_lt_of_ge (hu.2 _ hproposed)) (hw u ((aux_da_mem_matching hs u w).mpr hu))

lemma aux_da_stable_exists (n : ℕ) (p : Profile n) (A : Admissibility n) :
    ∃ s, ∃ hs : aux_daReachable p A s, IsPartialStable p A (aux_daMatching p A s hs) := by
  obtain ⟨s, hs, hend⟩ := aux_da_terminate p A ∅
  exact ⟨s, hs, aux_da_stable hs hend⟩

lemma aux_da_no_reject {n : ℕ} {p : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : aux_daReachable p A s)
    {N : PartialMatching n} (hN : IsPartialStable p A N) :
    (∀ m w, (m, w) ∈ s → ∀ v, (m, v) ∈ N.pairs →
      p.manRank m w ≤ p.manRank m v) ∧
    ∀ m w, (m, w) ∈ s → (m, w) ∈ N.pairs → aux_daHeld p s m w := by
  classical
  have held {t : Finset (Fin n × Fin n)} (hA : ∀ e ∈ t, A e)
      (hgood : ∀ m w, (m, w) ∈ t → ∀ v, (m, v) ∈ N.pairs →
        p.manRank m w ≤ p.manRank m v)
      (m w : Fin n) (ht : (m, w) ∈ t) (hmw : (m, w) ∈ N.pairs) : aux_daHeld p t m w := by
    refine ⟨ht, fun u hu => le_of_not_gt fun hbetter => ?_⟩
    apply hN.2 u w
    refine ⟨hA _ hu, ?_, ?_⟩
    · intro v hv
      apply lt_of_le_of_ne (hgood _ _ hu _ hv)
      intro he
      have h : w = v := (p.manRank u).injective he
      subst v
      have h' : u = m := congrArg Prod.fst (N.right_inj hv hmw rfl)
      subst u
      exact (lt_irrefl _) hbetter
    · intro v hv
      have h : v = m := congrArg Prod.fst (N.right_inj hv hmw rfl)
      rwa [h]
  induction hs with
  | refl => simp
  | @tail s t hst hstep ih =>
    have hi := aux_da_invariants (show aux_daReachable p A t from hst.tail hstep)
    obtain ⟨m, w, he, rfl⟩ := hstep
    have hgood (u v : Fin n) (hu : (u, v) ∈ insert (m, w) s) (z : Fin n)
        (hz : (u, z) ∈ N.pairs) : p.manRank u v ≤ p.manRank u z := by
      rcases Finset.mem_insert.mp hu with heq | hu
      · have h₁ : u = m := congrArg Prod.fst heq
        have h₂ : v = w := congrArg Prod.snd heq
        subst u
        subst v
        by_cases hpast : (m, z) ∈ s
        · exact (he.1 z (ih.2 m z hpast hz)).elim
        · exact he.2.2.2 _ (hN.1 _ hz) hpast
      · exact ih.1 _ _ hu _ hz
    exact ⟨hgood, held hi.1 hgood⟩

lemma aux_da_optimal {n : ℕ} {p : Profile n} {A : Admissibility n}
    {s : Finset (Fin n × Fin n)} (hs : aux_daReachable p A s)
    (hterminal : ∀ t, ¬ aux_daStep p A s t)
    {N : PartialMatching n} (hN : IsPartialStable p A N)
    (m w : Fin n) (h : (m, w) ∈ N.pairs) :
    ∃ v, (m, v) ∈ (aux_daMatching p A s hs).pairs ∧ p.manRank m v ≤ p.manRank m w := by
  classical
  have hadm := hN.1 _ h
  have hgood := aux_da_no_reject hs hN
  by_cases hs' : (m, w) ∈ s
  · exact ⟨w, (aux_da_mem_matching hs m w).mpr (hgood.2 _ _ hs' h), le_rfl⟩
  · have hfree : ¬ (∀ v, ¬ aux_daHeld p s m v) := by
      intro hf
      let I := (Finset.univ.filter (fun z => A (m, z) ∧ (m, z) ∉ s)).map
        (p.manRank m).toEmbedding
      have hI (z : Fin n) : p.manRank m z ∈ I ↔ A (m, z) ∧ (m, z) ∉ s := by simp [I]
      have hi : I.Nonempty := ⟨_, (hI w).mpr ⟨hadm, hs'⟩⟩
      let z := (p.manRank m).symm (I.min' hi)
      have hz : p.manRank m z = I.min' hi := (p.manRank m).apply_symm_apply _
      have hz' := (hI z).mp (hz.symm ▸ I.min'_mem hi)
      apply hterminal (insert (m, z) s)
      refine ⟨m, z, ⟨hf, hz'.1, hz'.2, ?_⟩, rfl⟩
      intro v hv hv'
      rw [hz]
      exact I.min'_le _ ((hI v).mpr ⟨hv, hv'⟩)
    push Not at hfree
    obtain ⟨v, hv⟩ := hfree
    exact ⟨v, (aux_da_mem_matching hs m v).mpr hv, hgood.1 _ _ hv.1 _ h⟩

lemma aux_complete_blocking {n : ℕ} (p : Profile n) (A : Admissibility n)
    (M : Matching n) (m w : Fin n) :
    IsPartialBlockingPair p A M.toPartialMatching m w ↔
      A (m, w) ∧ p.manRank m w < p.manRank m (M m) ∧
        p.womanRank w m < p.womanRank w (M.symm w) := by
  unfold IsPartialBlockingPair
  simp only [mem_toPartialMatching_pairs]
  exact ⟨fun h => ⟨h.1, h.2.1 _ rfl, h.2.2 _ (M.apply_symm_apply w)⟩,
    fun h => ⟨h.1, fun v hv => hv ▸ h.2.1,
      fun u hu => (M.eq_symm_apply.mpr hu) ▸ h.2.2⟩⟩

lemma aux_wifeRank_lt {n : ℕ} (p : Profile n) (A : Admissibility n) (m u v : Fin n)
    (hu : A (m, u)) (h : p.manRank m u < p.manRank m v) :
    wifeRank p A m u < wifeRank p A m v := by
  classical
  unfold wifeRank
  apply Nat.add_lt_add_left
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact ⟨hz'.1, hz'.2.trans h⟩
  · intro he
    have hin : u ∈ Finset.univ.filter (fun z => A (m, z) ∧ p.manRank m z < p.manRank m v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, h⟩
    have hbad := (Finset.mem_filter.mp (he.symm ▸ hin)).2.2
    exact (lt_irrefl _) hbad

lemma aux_rotation_stable {n : ℕ} {p : Profile n} {A : Admissibility n} {M : Matching n}
    (hM : IsPartialStable p A M.toPartialMatching) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ m, σ m ≠ m → aux_rotationSuccessor p A M m = some (σ m))
    (hne : σ ≠ Equiv.refl _) :
    IsPartialStable p A (Matching.toPartialMatching (σ.trans M)) ∧
      totalWifeRank p A M.toPartialMatching < totalWifeRank p A (Matching.toPartialMatching (σ.trans M)) := by
  classical
  let N := σ.trans M
  have hnew (m : Fin n) : N m = M (σ m) := rfl
  have hnewInv (w : Fin n) : N.symm w = σ.symm (M.symm w) := rfl
  have hOld (m : Fin n) : A (m, M m) := hM.1 _ (mem_toPartialMatching_pairs _ _ _ |>.mpr rfl)
  have hmove (m : Fin n) (hm : σ m ≠ m) :
      aux_rotationCandidate p A M m (N m) ∧
      ∀ w, aux_rotationCandidate p A M m w → p.manRank m (N m) ≤ p.manRank m w :=
    ((aux_rotation_successor p A M m).2 (σ m)).mp (hσ m hm)
  have hwomen (w : Fin n) : p.womanRank w (N.symm w) ≤ p.womanRank w (M.symm w) := by
    by_cases hw : N.symm w = M.symm w
    · rw [hw]
    have h : σ (N.symm w) = M.symm w := by rw [hnewInv, σ.apply_symm_apply]
    have hc := (hmove _ (h ▸ Ne.symm hw)).1.2.2
    simpa only [N.apply_symm_apply] using hc.le
  have hwife (m : Fin n) (hm : σ m ≠ m) :
      p.womanRank (M m) (N.symm (M m)) < p.womanRank (M m) m := by
    have he : σ (N.symm (M m)) = m := by rw [hnewInv, σ.apply_symm_apply, M.symm_apply_apply]
    have hn : σ (N.symm (M m)) ≠ N.symm (M m) := by
      rw [he]
      intro h
      exact hm ((congrArg σ h).trans he)
    have hc := (hmove _ hn).1.2.2
    simpa only [N.apply_symm_apply, M.symm_apply_apply] using hc
  have hold_block {m w : Fin n} (ha : A (m, w))
      (h : p.manRank m w < p.manRank m (M m)) :
      p.womanRank w (M.symm w) ≤ p.womanRank w m := by
    apply le_of_not_gt
    intro hw
    exact hM.2 m w ((aux_complete_blocking p A M m w).mpr ⟨ha, h, hw⟩)
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨m, w⟩ hw
      rw [← (mem_toPartialMatching_pairs N m w).mp hw]
      by_cases hm : σ m = m
      · rw [hnew, hm]
        exact hOld m
      · exact (hmove m hm).1.1
    · intro m w hb
      obtain ⟨ha, hm, hw⟩ := (aux_complete_blocking p A N m w).mp hb
      have hw' := hw.trans_le (hwomen w)
      by_cases hfix : σ m = m
      · have hm' : p.manRank m w < p.manRank m (M m) := by simpa only [hnew, hfix] using hm
        exact (not_lt_of_ge (hold_block ha hm')) hw'
      · rcases lt_trichotomy (p.manRank m w) (p.manRank m (M m)) with h | h | h
        · exact (not_lt_of_ge (hold_block ha h)) hw'
        · have he := (p.manRank m).injective h
          subst w
          exact (not_lt_of_ge (hwife m hfix).le) hw
        · exact (not_lt_of_ge ((hmove m hfix).2 w ⟨ha, h, hw'⟩)) hm
  · simp only [totalWifeRank, Matching.toPartialMatching, Finset.sum_map]
    change (∑ m, wifeRank p A m (M m)) < ∑ m, wifeRank p A m (N m)
    have hrank (m : Fin n) (hm : σ m ≠ m) :
        wifeRank p A m (M m) < wifeRank p A m (N m) :=
      aux_wifeRank_lt p A m _ _ (hOld m) (hmove m hm).1.2.1
    have hsome : ∃ m, σ m ≠ m := by
      by_contra! h
      exact hne (Equiv.ext h)
    obtain ⟨m, hm⟩ := hsome
    refine Finset.sum_lt_sum (fun u _ => ?_) ⟨m, Finset.mem_univ _, hrank m hm⟩
    by_cases hu : σ u = u
    · rw [hnew, hu]
    · exact (hrank u hu).le

def aux_simplex (d : ℕ) (T : ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ T}

lemma aux_simplex_measurable (d : ℕ) (T : ℝ) : MeasurableSet (aux_simplex d T) := by
  change MeasurableSet ({x : Fin d → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ T})
  apply MeasurableSet.inter
  · rw [show {x : Fin d → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} by ext; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  · apply measurableSet_le _ measurable_const
    fun_prop

lemma aux_simplex_empty_of_neg (d : ℕ) {T : ℝ} (hT : T < 0) : aux_simplex d T = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hs⟩
  exact (not_lt_of_ge ((Finset.sum_nonneg fun i _ => hx i).trans hs)) hT

lemma aux_simplex_volume (d : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    volume (aux_simplex d T) = ENNReal.ofReal (T^d / d.factorial) := by
  classical
  induction d generalizing T with
  | zero =>
    have h : aux_simplex 0 T = Set.univ := by
      ext x
      simp [aux_simplex, hT]
    rw [h, Measure.volume_pi_eq_dirac]
    simp
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
    have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    let S : Set (ℝ × (Fin d → ℝ)) :=
      {y | 0 ≤ y.1 ∧ y.2 ∈ aux_simplex d (T - y.1)}
    have hS : S = e.symm ⁻¹' aux_simplex (d + 1) T := by
      ext ⟨t, x⟩
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, aux_simplex,
        MeasurableEquiv.piFinSuccAbove_symm_apply, e, Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rw [Fin.forall_fin_succ, Fin.sum_univ_succ]
      simp only [Fin.insertNth_apply_same, ← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
      constructor
      · rintro ⟨ht, hx, hs⟩
        exact ⟨⟨ht, hx⟩, by linarith⟩
      · rintro ⟨⟨ht, hx⟩, hs⟩
        exact ⟨ht, hx, by linarith⟩
    have hSm : MeasurableSet S := hS ▸ (e.symm.measurable (aux_simplex_measurable _ _))
    have hvol : volume (aux_simplex (d + 1) T) =
        ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) S := by
      rw [hS]
      exact ((he.symm e).measure_preimage (aux_simplex_measurable _ _).nullMeasurableSet).symm
    rw [hvol, Measure.prod_apply hSm]
    have hf (t : ℝ) : (volume : Measure (Fin d → ℝ)) (Prod.mk t ⁻¹' S) =
        (Set.Icc 0 T).indicator (fun y => ENNReal.ofReal ((T - y)^d / d.factorial)) t := by
      by_cases ht : t ∈ Set.Icc 0 T
      · rw [Set.indicator_of_mem ht, ← ih _ (sub_nonneg.mpr ht.2)]
        congr 1
        ext y
        simp [S, ht.1]
      · rw [Set.indicator_of_notMem ht]
        have hE : Prod.mk t ⁻¹' S = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
          obtain ⟨h₁, h₂⟩ := hy
          have h₃ : t ≤ T := by
            have hsum := h₂.2
            have hsum₀ : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => h₂.1 i
            linarith
          exact ht ⟨h₁, h₃⟩
        rw [hE, measure_empty]
    simp_rw [hf]
    rw [lintegral_indicator measurableSet_Icc]
    have hc : Continuous (fun y : ℝ => (T - y)^d / (d.factorial : ℝ)) := by fun_prop
    have hi : IntegrableOn (fun y : ℝ => (T - y)^d / (d.factorial : ℝ)) (Set.Icc 0 T) :=
      hc.continuousOn.integrableOn_compact isCompact_Icc
    have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Icc 0 T)]
        (fun y : ℝ => (T - y)^d / (d.factorial : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr hy.2) _) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le hT, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^d) T,
      sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    norm_cast
    rw [Nat.factorial_succ, Nat.cast_mul, ← div_div]

def aux_unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Icc 0 1

def aux_simplexSlice (d : ℕ) (T : ℝ) : Set (Fin d → ℝ) :=
  aux_unitCube d ∩ {x | T - ∑ i, x i ∈ Set.Icc (0 : ℝ) 1}

lemma aux_simplex_slice_measurable (d : ℕ) (T : ℝ) : MeasurableSet (aux_simplexSlice d T) := by
  apply MeasurableSet.inter (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  exact measurableSet_Icc.preimage (show Measurable (fun x : Fin d → ℝ => T - ∑ i, x i)
    by fun_prop)

lemma aux_simplex_slice_subset (d : ℕ) (T : ℝ) :
    aux_simplexSlice d T ⊆ aux_simplex d T := by
  rintro x ⟨hx, hT⟩
  refine ⟨fun i => (hx i (Set.mem_univ i)).1, ?_⟩
  exact sub_nonneg.mp hT.1

noncomputable def aux_simplexCap (d : ℕ) (T : ℝ) : ENNReal :=
  if T = 0 then 1 else volume (aux_simplexSlice d T) / volume (aux_simplex d T)

lemma aux_simplex_slice_volume (d : ℕ) {T : ℝ} (hT : 0 < T) :
    volume (aux_simplexSlice d T) =
      ENNReal.ofReal (T^d / d.factorial) * aux_simplexCap d T := by
  rw [aux_simplexCap, if_neg hT.ne', ← aux_simplex_volume d T hT.le, mul_comm,
    ENNReal.div_mul_cancel]
  · rw [aux_simplex_volume d T hT.le]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [aux_simplex_volume d T hT.le]
    exact ENNReal.ofReal_ne_top


lemma aux_simplex_slice_change (d : ℕ) :
    MeasurePreserving (fun y : ℝ × (Fin d → ℝ) => (y.1 + ∑ i, y.2 i, y.2)) := by
  let f (x : Fin d → ℝ) := ∑ i, x i
  have hf : Measurable f := by unfold f; fun_prop
  let g := fun y : ℝ × (Fin d → ℝ) => (y.1 + f y.2, y.2)
  have hg : Measurable g := (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hg, ?_⟩
  change (Measure.prod volume volume).map g = Measure.prod volume volume
  ext E hE
  rw [Measure.map_apply hg hE, Measure.prod_apply_symm (hg hE), Measure.prod_apply_symm hE]
  apply lintegral_congr
  intro x
  have he : (fun t : ℝ => (t, x)) ⁻¹' (g ⁻¹' E) =
      (fun t : ℝ => t + f x) ⁻¹' ((fun t : ℝ => (t, x)) ⁻¹' E) := rfl
  rw [he, measure_preimage_add_right]

lemma aux_simplex_slice_mass (d : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    ((volume : Measure (Fin (d + 1) → ℝ)).restrict (aux_unitCube (d + 1))).map
        (fun x => ∑ i, x i) B =
      ∫⁻ T in B, volume (aux_simplexSlice d T) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
  let g := fun y : ℝ × (Fin d → ℝ) => (y.1 + ∑ i, y.2 i, y.2)
  let S : Set (ℝ × (Fin d → ℝ)) := {y | y.1 ∈ B ∧ y.2 ∈ aux_simplexSlice d y.1}
  have hS : MeasurableSet S := by
    have hsum : Measurable (fun y : ℝ × (Fin d → ℝ) => y.1 - ∑ i, y.2 i) := by fun_prop
    have hcube : MeasurableSet (aux_unitCube d) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    exact (measurable_fst hB).inter ((measurable_snd hcube).inter (hsum measurableSet_Icc))
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
  have hg : MeasurePreserving g volume volume := aux_simplex_slice_change d
  have hcomp := hg.comp he
  have hr : (fun x : Fin (d + 1) → ℝ => ∑ i, x i) ⁻¹' B ∩ aux_unitCube (d + 1) =
      (g ∘ e) ⁻¹' S := by
    ext x
    simp only [g, e, Function.comp_apply, Set.mem_preimage, Set.mem_inter_iff, S,
      Set.mem_ofPred_eq, aux_simplexSlice, aux_unitCube, Set.mem_pi, Set.mem_univ, true_implies,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_succ, Fin.forall_fin_succ]
    simp only [add_sub_cancel_right]
    tauto
  have hsum : Measurable (fun x : Fin (d + 1) → ℝ => ∑ i, x i) := by fun_prop
  rw [Measure.map_apply hsum hB, Measure.restrict_apply (hsum hB), hr,
    hcomp.measure_preimage hS.nullMeasurableSet]
  change ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) S = _
  rw [Measure.prod_apply hS, ← lintegral_indicator hB]
  apply lintegral_congr
  intro T
  by_cases h : T ∈ B <;> simp [S, h]

lemma aux_simplex_slice_support (d : ℕ) (T : ℝ)
    (h : ¬ T ∈ Set.Icc (0 : ℝ) (d + 1)) :
    aux_simplexSlice d T = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have h₁ : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hx.1 i (Set.mem_univ i)).1
  have h₂ : (∑ i, x i) ≤ d := by
    calc
      _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hx.1 i (Set.mem_univ i)).2
      _ = _ := by simp
  have h₃ : T - ∑ i, x i ∈ Set.Icc (0 : ℝ) 1 := hx.2
  exact h ⟨by linarith [h₃.1], by linarith [h₃.2]⟩

lemma aux_simplex_slice (d : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    ((volume : Measure (Fin (d + 1) → ℝ)).restrict (aux_unitCube (d + 1))).map
        (fun x => ∑ i, x i) B =
      ∫⁻ T in B ∩ Set.Ioc 0 ((d : ℝ) + 1),
        ENNReal.ofReal (T^d / d.factorial) * aux_simplexCap d T := by
  rw [aux_simplex_slice_mass d B hB, Set.inter_comm B, ← Measure.restrict_restrict measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  have hz : ∀ᵐ T : ℝ ∂(volume : Measure ℝ).restrict B, T ≠ 0 := by
    apply ae_iff.mpr
    simpa using (measure_singleton (μ := (volume : Measure ℝ).restrict B) (0 : ℝ))
  filter_upwards [hz] with T hT
  by_cases h : T ∈ Set.Ioc (0 : ℝ) (d + 1)
  · rw [Set.indicator_of_mem h, aux_simplex_slice_volume d h.1]
  · rw [Set.indicator_of_notMem h, aux_simplex_slice_support d T, measure_empty]
    intro h'
    exact h ⟨lt_of_le_of_ne h'.1 (Ne.symm hT), h'.2⟩

/-- Specifying a legal history fixes only the values inspected along that history. -/
def aux_revealHistory {ι α : Type*} (policy : List (ι × α) → Option ι)
    (history : List (ι × α)) : Set (ι → α) :=
  {x | (∀ k (hk : k < history.length), policy (history.take k) = some (history[k].1)) ∧
    ∀ e ∈ history, x e.1 = e.2}

lemma aux_condition_unseen {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (seen : ι → Prop) [DecidablePred seen] (H : Set ((i : {i // seen i}) → α))
    (hH : MeasurableSet H)
    (hpos : Measure.pi (fun i : {i // seen i} => μ i) H ≠ 0) :
    (ProbabilityTheory.cond (Measure.pi μ) ((fun x i => x i.1) ⁻¹' H)).map
      (fun x (i : {i // ¬ seen i}) => x i.1) = Measure.pi (fun i : {i // ¬ seen i} => μ i.1) := by
  let α₁ := (i : {i // seen i}) → α
  let α₂ := (i : {i // ¬ seen i}) → α
  let μ₁ : Measure α₁ := Measure.pi (fun i => μ i)
  let μ₂ : Measure α₂ := Measure.pi (fun i => μ i)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) seen
  have he : MeasurePreserving e (Measure.pi μ) (μ₁.prod μ₂) :=
    measurePreserving_piEquivPiSubtypeProd μ seen
  have hfinite : μ₁ H ≠ ⊤ := measure_ne_top _ _
  have hpre : (fun x : ι → α => fun i : {i // seen i} => x i.1) ⁻¹' H =
      e ⁻¹' (H ×ˢ (Set.univ : Set α₂)) := by ext x; simp [e]
  have hproj (E : Set α₂) : (fun x : ι → α => fun i : {i // ¬ seen i} => x i.1) ⁻¹' E =
      e ⁻¹' ((Set.univ : Set α₁) ×ˢ E) := by ext x; simp [e]
  have hm : Measurable (fun x : ι → α => fun i : {i // ¬ seen i} => x i.1) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  ext E hE
  rw [Measure.map_apply hm hE, hpre, hproj,
    ProbabilityTheory.cond_apply (he.measurable (hH.prod MeasurableSet.univ)),
    ← Set.preimage_inter,
    show (H ×ˢ Set.univ) ∩ (Set.univ ×ˢ E) = H ×ˢ E by ext x; simp,
    he.measure_preimage (hH.prod MeasurableSet.univ).nullMeasurableSet,
    he.measure_preimage (hH.prod hE).nullMeasurableSet, Measure.prod_prod, Measure.prod_prod]
  change (μ₁ H * μ₂ Set.univ)⁻¹ * (μ₁ H * μ₂ E) = μ₂ E
  rw [measure_univ, mul_one, ← mul_assoc, ENNReal.inv_mul_cancel hpos hfinite, one_mul]

lemma aux_adaptive_fresh {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (policy : List (ι × α) → Option ι) (h : List (ι × α))
    (hpos : Measure.pi μ (aux_revealHistory policy h) ≠ 0) :
    (ProbabilityTheory.cond (Measure.pi μ) (aux_revealHistory policy h)).map
      (fun x (i : {i // i ∉ h.map Prod.fst}) => x i.1) =
      Measure.pi (fun i : {i // i ∉ h.map Prod.fst} => μ i.1) := by
  classical
  let seen (i : ι) : Prop := i ∈ h.map Prod.fst
  let idx (k : Fin h.length) : {i // seen i} :=
    ⟨h[k].1, List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩⟩
  let H : Set ({i // seen i} → α) :=
    {x | ∀ k : Fin h.length, x (idx k) = h[k].2}
  have hH : MeasurableSet H := by
    rw [show H = ⋂ k : Fin h.length, (fun x => x (idx k)) ⁻¹' {h[k].2} by
      ext x
      simp [H]]
    exact MeasurableSet.iInter fun k => (measurable_pi_apply _)
      (measurableSet_singleton _)
  have hlegal : ∀ k (hk : k < h.length), policy (h.take k) = some (h[k].1) := by
    have hne : aux_revealHistory policy h ≠ ∅ := fun he => hpos (by rw [he, measure_empty])
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact hx.1
  have hsame : aux_revealHistory policy h = (fun x i => x i.1) ⁻¹' H := by
    ext x
    constructor
    · intro hx k
      exact hx.2 _ (List.getElem_mem _)
    · intro hx
      refine ⟨hlegal, ?_⟩
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      exact hx ⟨k, hk⟩
  rw [hsame]
  apply aux_condition_unseen μ seen H hH
  intro he
  apply hpos
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) seen
  have hp := measurePreserving_piEquivPiSubtypeProd μ seen
  rw [hsame]
  rw [show (fun x : ι → α => fun i : {i // seen i} => x i.1) ⁻¹' H =
      e ⁻¹' (H ×ˢ Set.univ) by ext x; simp [e]]
  rw [hp.measure_preimage (hH.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, he, zero_mul]

lemma aux_restrict_product {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (E : ∀ i, Set (α i)) (hE : ∀ i, MeasurableSet (E i)) :
    ProbabilityTheory.cond (Measure.pi μ) (Set.univ.pi E) =
      Measure.pi (fun i => ProbabilityTheory.cond (μ i) (E i)) := by
  classical
  have (i : ι) : IsFiniteMeasure (ProbabilityTheory.cond (μ i) (E i)) := by
    refine ⟨?_⟩
    rw [ProbabilityTheory.cond_apply (hE i), Set.inter_univ]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top
  symm
  apply Measure.pi_eq
  intro G hG
  rw [ProbabilityTheory.cond_apply (MeasurableSet.univ_pi hE), ← Set.pi_inter_distrib,
    Measure.pi_pi, Measure.pi_pi, ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inr (measure_ne_top _ _)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (ProbabilityTheory.cond_apply (hE i) (μ i) (G i)).symm

lemma aux_choose_small_bound (n u : ℕ) (hu : 0 < u) (hun : u ≤ n) :
    (n.choose u : ℝ) ≤ (Real.exp 1 * n / u)^u := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (hu.trans_le hun)
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  let x := (u : ℝ) / n
  have hx : 0 < x := div_pos hu' hn
  have hterm : (n.choose u : ℝ) * x^u ≤ (x + 1)^n := by
    rw [add_pow]
    have hs := Finset.single_le_sum (f := fun j : ℕ =>
      x ^ j * (1 : ℝ) ^ (n - j) * ↑(n.choose j))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hun))
    simpa [mul_comm] using hs
  have hpow : (x + 1)^n ≤ Real.exp u := by
    calc
      (x + 1)^n ≤ (Real.exp x)^n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) _
      _ = Real.exp u := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [x]
        field_simp
  have h := (le_div_iff₀ (pow_pos hx u)).mpr (hterm.trans hpow)
  rw [← Real.exp_one_pow, ← div_pow] at h
  rwa [show Real.exp 1 / x = Real.exp 1 * n / u by dsimp [x]; field_simp] at h

lemma aux_choose_small {uBound : ℕ → ℝ}
    (hbound : Tendsto uBound atTop (𝓝 0)) :
    ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, u ≤ n →
      (u : ℝ) / n ≤ uBound n → (n.choose u : ℝ)^2 ≤ Real.exp (a * n) := by
  intro a ha
  let g := fun v : ℝ => 2 * (v - v * Real.log v)
  have hg : Continuous g := by
    exact continuous_const.mul (continuous_id.sub Real.continuous_mul_log)
  have hg0 : g 0 = 0 := by simp [g]
  obtain ⟨ε, hε, hεg⟩ := Metric.continuousAt_iff.mp hg.continuousAt a ha
  filter_upwards [eventually_ge_atTop (1 : ℕ), hbound.eventually_lt_const hε] with n hn hb
  intro u hu hsmall
  by_cases h0 : u = 0
  · simp [h0]
    positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu' : 0 < (u : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
  let v := (u : ℝ) / n
  have hv : 0 < v := div_pos hu' hn'
  have hvsmall : dist v 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hv]; exact hsmall.trans_lt hb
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

lemma aux_choose_small_c {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, u ≤ n →
      (u : ℝ) / n ≤ c n ^ (-(1 / 4 : ℝ)) →
      (n.choose u : ℝ)^2 ≤ Real.exp (a * n) :=
  aux_choose_small ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hc)

lemma aux_sort_measurable (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measurable (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) := by
  apply measurable_to_countable'
  intro σ
  have hm : MeasurableSet {x : Fin n → ℝ | Monotone (x ∘ σ)} := by
    rw [show {x : Fin n → ℝ | Monotone (x ∘ σ)} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x | x (σ i) ≤ x (σ j)} by
        ext x
        simp [Monotone]]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
      fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  have ht : MeasurableSet {x : Fin n → ℝ |
      ∀ i j, i < j → x (σ i) = x (σ j) → σ i < σ j} := by
    rw [show {x : Fin n → ℝ | ∀ i j, i < j → x (σ i) = x (σ j) → σ i < σ j} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), ⋂ (_ : ¬ σ i < σ j),
        {x | x (σ i) ≠ x (σ j)} by
          ext x
          simp only [Set.mem_iInter, Set.mem_ofPred_eq]
          exact ⟨fun h i j hij hn he => hn (h i j hij he),
            fun h i j hij he => by by_contra hn; exact h i j hij hn he⟩]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
      fun _ => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl
  convert hm.inter ht using 1
  ext x
  exact (eq_comm.trans (Tuple.eq_sort_iff.trans (and_congr_right fun _ =>
    ⟨fun h i j hij he => (h hij.le he).lt_of_ne (σ.injective.ne hij.ne),
      fun h i j hij he => hij.lt_or_eq.elim (fun hl => (h i j hl he).le)
        (fun e => (congrArg σ e).le)⟩)))

lemma aux_scores_no_ties {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∀ᵐ x : ι → ℝ ∂Measure.pi (fun _ : ι => ν), Function.Injective x := by
  let μ : Measure (ι → ℝ) := Measure.pi (fun _ : ι => ν)
  have hpair (i j : ι) (hij : i ≠ j) : ∀ᵐ x ∂μ, x i ≠ x j := by
    have hi := measurable_pi_apply (X := fun _ : ι => ℝ) i
    have hj := measurable_pi_apply (X := fun _ : ι => ℝ) j
    have hind : ProbabilityTheory.iIndepFun (fun i (x : ι → ℝ) => x i) μ :=
      ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
    have hmap := (hind.indepFun hij).map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable
    have heval (i : ι) : μ.map (fun x => x i) = ν := (measurePreserving_eval _ i).map_eq
    rw [heval i, heval j] at hmap
    let D := {xy : ℝ × ℝ | xy.1 = xy.2}
    have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    have hzero : (ν.prod ν) D = 0 := by
      rw [Measure.prod_apply hD]
      have hf (x : ℝ) : ν (Prod.mk x ⁻¹' D) = 0 := by
        rw [show Prod.mk x ⁻¹' D = {x} by ext y; exact eq_comm, measure_singleton]
      simp_rw [hf, lintegral_zero]
    apply ae_iff.mpr
    rw [show {x : ι → ℝ | ¬ x i ≠ x j} = (fun x => (x i, x j)) ⁻¹' D by ext x; simp [D]]
    rw [← Measure.map_apply (hi.prodMk hj) hD, hmap, hzero]
  refine (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_)
  by_cases hij : i = j
  · exact .of_forall fun x _ => hij
  · exact (hpair i j hij).mono fun x hx he => (hx he).elim

lemma aux_score_order (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (Measure.pi (fun _ : Fin n => ν)).map (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) =
      (aux_uniformPMF (Equiv.Perm (Fin n))).toMeasure := by
  classical
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ν)
  let Q : Measure (Equiv.Perm (Fin n)) := μ.map (Tuple.sort : (Fin n → ℝ) → _)
  have hsort := aux_sort_measurable n
  have : IsProbabilityMeasure Q := (inferInstance)
  have hsame (σ : Equiv.Perm (Fin n)) : Q {σ} = Q {Equiv.refl _} := by
    have hpres : MeasurePreserving (fun x : Fin n → ℝ => x ∘ σ) μ μ := by
      convert measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ) (fun _ => ν) σ.symm using 1
      funext x i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hE : μ (Tuple.sort ⁻¹' {Equiv.refl (Fin n)}) =
        μ ((fun x : Fin n → ℝ => x ∘ σ) ⁻¹' (Tuple.sort ⁻¹' {Equiv.refl (Fin n)})) :=
      (hpres.measure_preimage (hsort (measurableSet_singleton _)).nullMeasurableSet).symm
    change μ.map Tuple.sort {σ} = μ.map Tuple.sort {Equiv.refl _}
    rw [Measure.map_apply hsort (measurableSet_singleton _),
      Measure.map_apply hsort (measurableSet_singleton _), hE]
    apply measure_congr
    filter_upwards [aux_scores_no_ties (ι := Fin n) ν] with x hx
    change Tuple.sort x = σ ↔ Tuple.sort (x ∘ σ) = Equiv.refl _
    rw [Tuple.sort_eq_refl_iff_monotone, eq_comm, Tuple.eq_sort_iff]
    refine ⟨And.left, fun hm => ⟨hm, ?_⟩⟩
    intro i j _ he
    exact (hx he).le
  apply Measure.ext_of_singleton
  intro σ
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), aux_uniformPMF_apply]
  change Q {σ} = _
  have hsum : (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) * Q {Equiv.refl _} = 1 := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin n), Q {Equiv.refl _} := by simp
      _ = ∑ σ : Equiv.Perm (Fin n), Q {σ} := Finset.sum_congr rfl fun τ _ => (hsame τ).symm
      _ = 1 := by simp
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) ≠ 0 := by positivity
  rw [hsame σ, ← one_mul (Q {Equiv.refl _}), ← ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _),
    mul_assoc, hsum, mul_one]

noncomputable def aux_unitScore : Measure ℝ := volume.restrict (Set.Icc 0 1)

lemma aux_unitScore_probability : IsProbabilityMeasure aux_unitScore := by
  constructor
  simp [aux_unitScore, Real.volume_Icc]

noncomputable def aux_scoreRows (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => aux_unitScore))

noncomputable def aux_scoreProfile {n : ℕ} (xy : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    Profile n :=
  ⟨fun m => (Tuple.sort (xy.1 m)).symm, fun w => (Tuple.sort (xy.2 w)).symm⟩

lemma aux_score_profile_measurable (n : ℕ) : Measurable (@aux_scoreProfile n) := by
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  apply measurable_to_countable'
  intro v
  have hm (m : Fin n) : Measurable (fun xy : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) =>
      Tuple.sort (xy.1 m)) := (aux_sort_measurable n).comp ((measurable_pi_apply m).comp measurable_fst)
  have hw (w : Fin n) : Measurable (fun xy : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) =>
      Tuple.sort (xy.2 w)) := (aux_sort_measurable n).comp ((measurable_pi_apply w).comp measurable_snd)
  have hs (σ : Equiv.Perm (Fin n)) : MeasurableSet ({σ} : Set (Equiv.Perm (Fin n))) := trivial
  change MeasurableSet (aux_scoreProfile ⁻¹' {v})
  have h : aux_scoreProfile ⁻¹' {v} =
      (⋂ i : Fin n, {xy | Tuple.sort (xy.1 i) = (v.manRank i).symm}) ∩
        ⋂ i : Fin n, {xy | Tuple.sort (xy.2 i) = (v.womanRank i).symm} := by
    ext xy
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    rcases xy with ⟨x, y⟩
    rcases v with ⟨a, b⟩
    simp only [aux_scoreProfile, Profile.mk.injEq, funext_iff]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨fun i => by rw [← h i]; simp, fun i => by rw [← h' i]; simp⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun i => by rw [h i]; simp, fun i => by rw [h' i]; simp⟩
  rw [h]
  exact (MeasurableSet.iInter fun i => hm i (hs _)).inter
    (MeasurableSet.iInter fun i => hw i (hs _))

lemma aux_score_profile_law (n : ℕ) :
    ((aux_scoreRows n).prod (aux_scoreRows n)).map aux_scoreProfile = (uniformProfile n).toMeasure := by
  classical
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
  have := aux_unitScore_probability
  have : NullSingletonClass aux_unitScore := by unfold aux_unitScore; infer_instance
  have : IsProbabilityMeasure (aux_scoreRows n) := by unfold aux_scoreRows; infer_instance
  let P := Equiv.Perm (Fin n)
  have hsort (σ : P) : (Measure.pi (fun _ : Fin n => aux_unitScore))
      (Tuple.sort ⁻¹' {σ}) = (Fintype.card P : ENNReal)⁻¹ := by
    rw [← Measure.map_apply (aux_sort_measurable n) (measurableSet_singleton _),
      aux_score_order, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      aux_uniformPMF_apply]
  have hrow (r : Fin n → P) : aux_scoreRows n (Set.univ.pi fun i => Tuple.sort ⁻¹' {(r i).symm}) =
      ((Fintype.card P : ENNReal)⁻¹)^n := by
    rw [aux_scoreRows, Measure.pi_pi]
    simp only [hsort, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e : Profile n ≃ (Fin n → P) × (Fin n → P) :=
    ⟨fun v => (v.manRank, v.womanRank), fun v => ⟨v.1, v.2⟩, by intro v; cases v; rfl,
      by intro v; cases v; rfl⟩
  have hcard : Fintype.card (Profile n) = (Fintype.card P)^n * (Fintype.card P)^n := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply (aux_score_profile_measurable n) (measurableSet_singleton _),
    uniformProfile, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.ofFintype_apply, hcard]
  have h : aux_scoreProfile ⁻¹' {v} =
      (Set.univ.pi fun i => Tuple.sort ⁻¹' {(v.manRank i).symm}) ×ˢ
        (Set.univ.pi fun i => Tuple.sort ⁻¹' {(v.womanRank i).symm}) := by
    ext ⟨x, y⟩
    rcases v with ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ_pi,
      aux_scoreProfile, Profile.mk.injEq, funext_iff]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨fun i => by rw [← h i]; simp, fun i => by rw [← h' i]; simp⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun i => by rw [h i]; simp, fun i => by rw [h' i]; simp⟩
  rw [h, Measure.prod_prod, hrow, hrow, Nat.cast_mul, Nat.cast_pow]
  have hp : (Fintype.card P : ENNReal) ≠ 0 := by positivity
  have hp' : (Fintype.card P : ENNReal)^n ≠ 0 := pow_ne_zero _ hp
  rw [ENNReal.mul_inv (Or.inl hp') (Or.inr hp'), ENNReal.inv_pow]

lemma aux_score_market (n : ℕ) (p : unitInterval) :
    (((aux_scoreRows n).prod (aux_scoreRows n)).prod (Admissibility.law n p)).map
      (fun z => (aux_scoreProfile z.1, z.2)) = marketLaw n p := by
  have := aux_unitScore_probability
  have hprob : IsProbabilityMeasure (aux_scoreRows n) := by unfold aux_scoreRows; infer_instance
  change Measure.map (Prod.map aux_scoreProfile id)
    (((aux_scoreRows n).prod (aux_scoreRows n)).prod (Admissibility.law n p)) = _
  unfold marketLaw
  rw [← Measure.map_prod_map _ _ (aux_score_profile_measurable n) measurable_id,
    aux_score_profile_law, Measure.map_id]

def aux_rotationPathEvent {Ω ι : Type*} {k : ℕ} (dest : ι → Ω → Option ι)
    (path : Fin (k + 1) → ι) : Set Ω :=
  {ω | ∀ i : Fin k, dest (path i.castSucc) ω = some (path i.succ)}

lemma aux_rotation_path_mass {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]
    {k : ℕ} {dest : ι → Ω → Option ι} {μ : Measure Ω}
    (hind : ProbabilityTheory.iIndepFun dest μ)
    (path : Fin (k + 1) → ι) (hpath : Function.Injective path) :
    μ (aux_rotationPathEvent dest path) =
      ∏ i : Fin k, μ (dest (path i.castSucc) ⁻¹' {some (path i.succ)}) := by
  have hi := ProbabilityTheory.iIndepFun.precomp
    (show Function.Injective (fun i : Fin k => path i.castSucc) from
      hpath.comp (Fin.castSucc_injective k)) hind
  have h := hi.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun i : Fin k => {some (path i.succ)})
    (fun i _ => measurableSet_singleton _)
  convert h using 1
  congr 1
  ext ω
  simp [aux_rotationPathEvent]

lemma aux_cycle_path_compare {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (Option ι)] [MeasurableSingletonClass (Option ι)]
    {μ : Measure Ω} {ν : Measure Ω'} {dest : ι → Ω → Option ι} {ref : ι → Ω' → Option ι}
    (hind : ProbabilityTheory.iIndepFun dest μ) (href : ProbabilityTheory.iIndepFun ref ν)
    (bad : Set ι) (C : ENNReal) (hC : 1 ≤ C)
    (match_bad : ∀ i ∈ bad, ∀ j, μ (dest i ⁻¹' {some j}) = ν (ref i ⁻¹' {some j}))
    (compare_good : ∀ i ∉ bad, ∀ j, μ (dest i ⁻¹' {some j}) ≤ C * ν (ref i ⁻¹' {some j}))
    {k : ℕ} (path : Fin (k + 1) → ι) (hpath : Function.Injective path) :
    μ (aux_rotationPathEvent dest path) ≤ C^k * ν (aux_rotationPathEvent ref path) := by
  classical
  have hpow : C^k = ∏ _ : Fin k, C := by simp
  rw [aux_rotation_path_mass hind path hpath, aux_rotation_path_mass href path hpath,
    hpow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod' 
  intro a _
  by_cases hb : path a.castSucc ∈ bad
  · rw [match_bad _ hb]
    exact le_mul_of_one_le_left' hC
  · exact compare_good _ hb _

lemma aux_chain_interpolation (N : ℕ) (q r : ℕ → ℝ) (a η : ℝ)
    (hq₀ : q 0 < 2 / 3) (hqN : 3 / 2 < q N)
    (hstep : ∀ i < N, q i ≤ 2 → q (i + 1) - q i ≤ a)
    (hprod : ∀ i ≤ N, |q i * r i - 1| ≤ η) :
    ∀ t ∈ Set.Icc (2 / 3 : ℝ) (3 / 2), ∃ i ≤ N,
      t ≤ q i ∧ q i ≤ t + a ∧ |r i - t⁻¹| ≤ (3 / 2) * η + (9 / 4) * a := by
  intro t ht
  have hhit : ∃ i, t ≤ q i := ⟨N, ht.2.trans hqN.le⟩
  let j := Nat.find hhit
  have hj : t ≤ q j := Nat.find_spec hhit
  have hjN : j ≤ N := Nat.find_min' hhit (ht.2.trans hqN.le)
  have hj₀ : j ≠ 0 := fun h => (not_lt_of_ge (h ▸ hj)) (hq₀.trans_le ht.1)
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hprev : q i < t := lt_of_not_ge (Nat.find_min hhit (by omega : i < j))
  have hqi₂ : q i ≤ 2 := hprev.le.trans (ht.2.trans (by norm_num))
  have hdiff := hstep i (by omega) hqi₂
  rw [← hi] at hdiff
  have hu : q j ≤ t + a := by linarith
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  have hqpos : 0 < q j := htpos.trans_le hj
  have hqinv : (q j)⁻¹ ≤ 3 / 2 := by
    rw [← one_div]
    exact (div_le_iff₀ hqpos).mpr (by linarith [ht.1.trans hj])
  have htinv : t⁻¹ ≤ 3 / 2 := by
    rw [← one_div]
    exact (div_le_iff₀ htpos).mpr (by linarith [ht.1])
  have hp : (q j * t)⁻¹ ≤ 9 / 4 := by
    rw [mul_comm (q j) t, mul_inv]
    exact (mul_le_mul htinv hqinv (inv_nonneg.mpr hqpos.le) (by norm_num)).trans_eq (by norm_num)
  refine ⟨j, hjN, hj, hu, ?_⟩
  have he : r j - t⁻¹ = (q j * r j - 1) * (q j)⁻¹ + (t - q j) * (q j * t)⁻¹ := by
    field_simp
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hqpos),
    abs_of_pos (inv_pos.mpr (mul_pos hqpos htpos)), abs_of_nonpos (sub_nonpos.mpr hj)]
  have ha : 0 ≤ a := by linarith
  have hη : 0 ≤ η := (abs_nonneg _).trans (hprod j hjN)
  have h₁ := mul_le_mul (hprod j hjN) hqinv (inv_nonneg.mpr hqpos.le) hη
  have h₂ := mul_le_mul (show -(t - q j) ≤ a by linarith) hp
    (inv_nonneg.mpr (mul_nonneg hqpos.le htpos.le)) ha
  linarith

lemma aux_below_score_region {p n m X Y W H h : ℝ}
    (hp : 0 < p) (hn : 0 < n) (_hm : 0 ≤ m) (hmn : m ≤ n)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hW : |W - p * m * X| ≤ h / 2 * (n * Real.sqrt (p * n)))
    (hH : |H - p * m * Y| ≤ h / 2 * (n * Real.sqrt (p * n)))
    (hend : max |W / (n * Real.sqrt (p * n)) - 3 / 2|
      |H / (n * Real.sqrt (p * n)) - (3 / 2 : ℝ)⁻¹| ≤ h / 2) :
    (3 / 2 - h) * n / Real.sqrt (p * n) ≤ X ∧
      ((3 / 2 : ℝ)⁻¹ - h) * n / Real.sqrt (p * n) ≤ Y := by
  have hs : 0 < Real.sqrt (p * n) := Real.sqrt_pos.mpr (mul_pos hp hn)
  have hs' := Real.sq_sqrt (mul_nonneg hp.le hn.le)
  have hscale : 0 < n * Real.sqrt (p * n) := mul_pos hn hs
  have lower (V Z t : ℝ) (hZ : 0 ≤ Z)
      (hV : |V - p * m * Z| ≤ h / 2 * (n * Real.sqrt (p * n)))
      (ht : |V / (n * Real.sqrt (p * n)) - t| ≤ h / 2) :
      (t - h) * n / Real.sqrt (p * n) ≤ Z := by
    have h₁ := (abs_le.mp ht).1
    have h₂ := (le_div_iff₀ hscale).mp (show t - h / 2 ≤ V / (n * Real.sqrt (p * n)) by linarith)
    have h₃ := (abs_le.mp hV).2
    have h₄ : p * m * Z ≤ p * n * Z := by gcongr
    have h₅ : (t - h) * (n * Real.sqrt (p * n)) ≤ p * n * Z := by linarith
    have h₆ : ((t - h) * n) * Real.sqrt (p * n) ≤
        (Z * Real.sqrt (p * n)) * Real.sqrt (p * n) := by
      rw [show (Z * Real.sqrt (p * n)) * Real.sqrt (p * n) = p * n * Z by
        rw [mul_assoc, ← pow_two, hs']; ring]
      simpa only [mul_assoc] using h₅
    exact (div_le_iff₀ hs).mpr (le_of_mul_le_mul_right h₆ hs)
  exact ⟨lower W X (3 / 2) hX hW ((le_max_left _ _).trans hend),
    lower H Y ((3 / 2 : ℝ)⁻¹) hY hH ((le_max_right _ _).trans hend)⟩

lemma aux_cycle_score_region {c n X Y W : ℝ} (hc : 0 < c) (hn : 0 < n)
    (hX : 0 < X)
    (hq : W / (n * Real.sqrt c) ≤ 2)
    (hW : 2 / 3 ≤ W / (c * X))
    (hXY : n / 2 ≤ (c / n) * X * Y) :
    X ≤ 3 * n / Real.sqrt c ∧ n / (6 * Real.sqrt c) ≤ Y := by
  have hs := Real.sqrt_pos.mpr hc
  have hsq := Real.sq_sqrt hc.le
  have h₁ := (le_div_iff₀ (mul_pos hc hX)).mp hW
  have h₂ := (div_le_iff₀ (mul_pos hn hs)).mp hq
  have ha : c * X ≤ 3 * n * Real.sqrt c := by linarith
  have h₃ : (X * Real.sqrt c) * Real.sqrt c ≤ (3 * n) * Real.sqrt c := by
    rw [mul_assoc, ← pow_two, hsq, mul_comm X c]
    exact ha
  have hX' := le_of_mul_le_mul_right h₃ hs
  have hh : 0 < c / n * X := mul_pos (div_pos hc hn) hX
  have hY : 0 ≤ Y := by
    by_contra! h
    exact (not_le_of_gt (half_pos hn)) (hXY.trans (mul_neg_of_pos_of_neg hh h).le)
  have h₄ : c / n * X ≤ 3 * Real.sqrt c := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hn).mpr (by linarith only [ha])
  have h₅ := hXY.trans (mul_le_mul_of_nonneg_right h₄ hY)
  exact ⟨(le_div_iff₀ hs).mpr hX', (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

noncomputable def aux_poissonResponse (c b : ℝ) : ℝ :=
  ∫ x : ℝ in Set.Icc 0 1, Real.exp (-c * x * b)

lemma aux_poisson_response_continuous (c : ℝ) : Continuous (aux_poissonResponse c) := by
  unfold aux_poissonResponse
  refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
  fun_prop

lemma aux_poisson_response_pos (c b : ℝ) : 0 < aux_poissonResponse c b := by
  have hcont : Continuous (fun x : ℝ => Real.exp (-c*x*b)) := by fun_prop
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-c*x*b)) (Set.Icc 0 1) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  apply lt_of_le_of_ne (integral_nonneg_of_ae (ae_of_all _ fun x => (Real.exp_pos _).le))
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos (-c*x*b)).le) hi).mp hz.symm
  have hall : ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), False :=
    he.mono (fun x hx => (Real.exp_ne_zero _) hx)
  have hz' : (volume.restrict (Set.Icc (0 : ℝ) 1) : Measure ℝ) Set.univ = 0 := by
    exact (show {x : ℝ | ¬False} = Set.univ by simp) ▸ ae_iff.mp hall
  simp [Real.volume_Icc] at hz'

lemma aux_poisson_response_eval {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    aux_poissonResponse c b = (1 - Real.exp (-(c*b))) / (c*b) := by
  have hmul : -c*b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc.ne') hb.ne'
  unfold aux_poissonResponse
  rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp_rw [show ∀ x : ℝ, -c*x*b = (-c*b)*x by intro x; ring]
  rw [intervalIntegral.integral_comp_mul_left Real.exp hmul, integral_exp]
  simp only [mul_one, mul_zero, Real.exp_zero, smul_eq_mul, neg_mul, inv_neg]
  ring

lemma aux_poisson_message_coalesce {c : ℝ} (hc : 0 < c) (L B : ℕ → ℝ)
    (hL : Monotone L) (hB : Antitone B)
    (hunit : ∀ k, 0 ≤ L k ∧ L k ≤ B k ∧ B k ≤ 1)
    (hstep : ∀ k, L (k+1) = aux_poissonResponse c (B k) ∧ B (k+1) = aux_poissonResponse c (L k)) :
    Tendsto (fun k => B k - L k) atTop (𝓝 0) := by
  have hbdL : BddAbove (Set.range L) := ⟨1, fun x ⟨k, hk⟩ => hk ▸ (hunit k).2.1.trans (hunit k).2.2⟩
  have hbdB : BddBelow (Set.range B) := ⟨0, fun x ⟨k, hk⟩ => hk ▸ (hunit k).1.trans (hunit k).2.1⟩
  let l := ⨆ k, L k
  let b := ⨅ k, B k
  have hl : Tendsto L atTop (𝓝 l) := tendsto_atTop_ciSup hL hbdL
  have hb : Tendsto B atTop (𝓝 b) := tendsto_atTop_ciInf hB hbdB
  have hcont := aux_poisson_response_continuous c
  have hlimL : l = aux_poissonResponse c b := by
    apply tendsto_nhds_unique (hl.comp (tendsto_add_atTop_nat 1))
    exact (hcont.continuousAt.tendsto.comp hb).congr fun k => (hstep k).1.symm
  have hlimB : b = aux_poissonResponse c l := by
    apply tendsto_nhds_unique (hb.comp (tendsto_add_atTop_nat 1))
    exact (hcont.continuousAt.tendsto.comp hl).congr fun k => (hstep k).2.symm
  have hlpos : 0 < l := hlimL ▸ aux_poisson_response_pos _ _
  have hbpos : 0 < b := hlimB ▸ aux_poisson_response_pos _ _
  rw [aux_poisson_response_eval hc hbpos] at hlimL
  rw [aux_poisson_response_eval hc hlpos] at hlimB
  have he := (eq_div_iff (mul_ne_zero hc.ne' hbpos.ne')).mp hlimL
  have he' := (eq_div_iff (mul_ne_zero hc.ne' hlpos.ne')).mp hlimB
  have hEq : Real.exp (-(c*b)) = Real.exp (-(c*l)) := by linarith [he, he']
  have hEq' : b = l := by
    have h := Real.exp_injective hEq
    exact mul_left_cancel₀ hc.ne' (neg_injective h)
  simpa only [hEq', sub_self] using hb.sub hl

abbrev aux_partialDomains (n m : ℕ) := {s : Finset (Fin n) // s.card = m}

lemma aux_card_partialDomains (n m : ℕ) :
    Fintype.card (aux_partialDomains n m) = n.choose m := by
  classical
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin n)).powersetCard m)]
  · simp [Finset.card_powersetCard]
  · simp

noncomputable def aux_matchingGraph {n : ℕ} (s t : Finset (Fin n)) (e : s ≃ t) :
    PartialMatching n := by
  classical
  let f : s ↪ Fin n × Fin n := ⟨fun i => (i.val, (e i).val),
    fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩
  refine ⟨Finset.univ.map f, ?_, ?_⟩
  · intro a ha b hb h
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg f (Subtype.ext h)
  · intro a ha b hb h
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg f (e.injective (Subtype.ext h))

lemma aux_matchingGraph_mem {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) (a b : Fin n) :
    (a, b) ∈ (aux_matchingGraph s t e).pairs ↔ ∃ i : s, i.val = a ∧ (e i).val = b := by
  classical
  unfold aux_matchingGraph
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, congrArg Prod.fst hi, congrArg Prod.snd hi⟩
  · rintro ⟨i, ha, hb⟩
    exact ⟨i, Finset.mem_univ _, Prod.ext ha hb⟩

lemma aux_matchingGraph_card {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) :
    (aux_matchingGraph s t e).pairs.card = s.card := by
  classical
  simp [aux_matchingGraph]

lemma aux_matchingGraph_images {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) :
    (aux_matchingGraph s t e).pairs.image Prod.fst = s ∧
      (aux_matchingGraph s t e).pairs.image Prod.snd = t := by
  classical
  constructor
  · ext a
    constructor
    · intro ha
      obtain ⟨⟨m, w⟩, he, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i, rfl, _⟩ := (aux_matchingGraph_mem e m w).mp he
      exact i.2
    · intro ha
      let i : s := ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨(a, (e i).val), (aux_matchingGraph_mem e _ _).mpr ⟨i, rfl, rfl⟩, rfl⟩
  · ext b
    constructor
    · intro hb
      obtain ⟨⟨m, w⟩, he, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨i, _, rfl⟩ := (aux_matchingGraph_mem e m w).mp he
      exact (e i).2
    · intro hb
      let i := e.symm ⟨b, hb⟩
      have hi : (e i).val = b := by simp [i]
      exact Finset.mem_image.mpr ⟨(i.val, b), (aux_matchingGraph_mem e _ _).mpr ⟨i, rfl, hi⟩, rfl⟩

noncomputable def aux_matchingProjection {n : ℕ} (M : PartialMatching n)
    (f : Fin n × Fin n → Fin n) (hf : Set.InjOn f (M.pairs : Set (Fin n × Fin n))) :
    (M.pairs : Type) ≃ (M.pairs.image f : Finset (Fin n)) := by
  classical
  let g (i : M.pairs) : M.pairs.image f := ⟨f i.val, Finset.mem_image_of_mem _ i.2⟩
  apply Equiv.ofBijective g
  refine ⟨fun a b h => Subtype.ext (hf a.2 b.2 (congrArg Subtype.val h)), ?_⟩
  intro v
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp v.2
  exact ⟨⟨i, hi⟩, Subtype.ext he⟩

lemma aux_matching_count (n m : ℕ) [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = m)] :
    Fintype.card {M : PartialMatching n // M.pairs.card = m} =
      n.choose m * n.choose m * m.factorial := by
  classical
  let D := aux_partialDomains n m
  let G := Σ st : D × D, (st.1.1 : Type) ≃ (st.2.1 : Type)
  let encode (g : G) : {M : PartialMatching n // M.pairs.card = m} :=
    ⟨aux_matchingGraph g.1.1.1 g.1.2.1 g.2, (aux_matchingGraph_card g.2).trans g.1.1.2⟩
  have hInj : Function.Injective encode := by
    rintro ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, e⟩ ⟨⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩, e'⟩ he
    have heq : aux_matchingGraph s t e = aux_matchingGraph s' t' e' := congrArg Subtype.val he
    have hi := aux_matchingGraph_images e
    have hi' := aux_matchingGraph_images e'
    rw [heq] at hi
    have heS := hi.1.symm.trans hi'.1
    have heT := hi.2.symm.trans hi'.2
    change s = s' at heS
    change t = t' at heT
    subst s'
    subst t'
    have hE : e = e' := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      have h : (i.val, (e i).val) ∈ (aux_matchingGraph s t e).pairs :=
        (aux_matchingGraph_mem e _ _).mpr ⟨i, rfl, rfl⟩
      rw [heq] at h
      obtain ⟨j, hij, hj⟩ := (aux_matchingGraph_mem e' _ _).mp h
      have hji : j = i := Subtype.ext hij
      simpa only [hji] using hj.symm
    subst e'
    rfl
  have hSurj : Function.Surjective encode := by
    rintro ⟨M, hM⟩
    let left := aux_matchingProjection M Prod.fst M.left_inj
    let right := aux_matchingProjection M Prod.snd M.right_inj
    let e := left.symm.trans right
    let s : D := ⟨M.pairs.image Prod.fst, (Finset.card_image_of_injOn M.left_inj).trans hM⟩
    let t : D := ⟨M.pairs.image Prod.snd, (Finset.card_image_of_injOn M.right_inj).trans hM⟩
    refine ⟨⟨⟨s, t⟩, e⟩, Subtype.ext (PartialMatching.ext ?_)⟩
    ext ⟨a, b⟩
    rw [aux_matchingGraph_mem e]
    constructor
    · rintro ⟨i, rfl, hb⟩
      have h₁ : (left.symm i).val.1 = i.val := congrArg Subtype.val (left.apply_symm_apply i)
      have h₂ : (left.symm i).val.2 = b := hb
      have hpair := (left.symm i).2
      rwa [show (left.symm i).val = (i.val, b) from Prod.ext h₁ h₂] at hpair
    · intro h
      let x : M.pairs := ⟨(a, b), h⟩
      refine ⟨left x, rfl, ?_⟩
      change (right (left.symm (left x))).val = b
      rw [left.symm_apply_apply]
      rfl
  have hc (st : D × D) : Fintype.card ((st.1.1 : Type) ≃ (st.2.1 : Type)) = m.factorial := by
    have h₁ : Fintype.card (st.1.1 : Type) = m := (Fintype.card_coe _).trans st.1.2
    have h₂ : Fintype.card (st.2.1 : Type) = m := (Fintype.card_coe _).trans st.2.2
    obtain ⟨e⟩ := Fintype.card_eq.mp (h₁.trans h₂.symm)
    rw [Fintype.card_equiv e, h₁]
  rw [← Fintype.card_congr (Equiv.ofBijective encode ⟨hInj, hSurj⟩), Fintype.card_sigma]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
  change Fintype.card (aux_partialDomains n m) * Fintype.card (aux_partialDomains n m) * _ = _
  rw [aux_card_partialDomains]

lemma aux_matching_reindex {n : ℕ} (M : PartialMatching n) :
    ∃ (f g : Equiv.Perm (Fin n)) (i : Fin M.pairs.card ↪ Fin n),
      ∀ a b, (a, b) ∈ M.pairs ↔ ∃ j, f a = i j ∧ g b = i j := by
  classical
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe M.pairs)
  have hcard : M.pairs.card ≤ n := by
    have h := Finset.card_le_univ (M.pairs.image Prod.fst)
    simpa [Finset.card_image_of_injOn M.left_inj] using h
  let i : Fin M.pairs.card ↪ Fin n := Fin.castLEEmb hcard
  have hleft : Function.Injective (fun j : M.pairs => j.val.1) :=
    fun a b h => Subtype.ext (M.left_inj a.2 b.2 h)
  have hright : Function.Injective (fun j : M.pairs => j.val.2) :=
    fun a b h => Subtype.ext (M.right_inj a.2 b.2 h)
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair _ _ hleft (i.injective.comp e.injective)
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair _ _ hright (i.injective.comp e.injective)
  refine ⟨f, g, i, fun a b => ?_⟩
  constructor
  · intro h
    exact ⟨e ⟨(a, b), h⟩, hf ⟨(a, b), h⟩, hg ⟨(a, b), h⟩⟩
  · rintro ⟨j, ha, hb⟩
    have hf' := hf (e.symm j)
    have hg' := hg (e.symm j)
    change f _ = i (e (e.symm j)) at hf'
    change g _ = i (e (e.symm j)) at hg'
    rw [e.apply_symm_apply] at hf' hg'
    have hp : (e.symm j).val = (a, b) :=
      Prod.ext (f.injective (hf'.trans ha.symm)) (g.injective (hg'.trans hb.symm))
    exact hp ▸ (e.symm j).2

def aux_admissibleDegree {n : ℕ} (A : Admissibility n) (m : Fin n) : ℕ :=
  (Finset.univ.filter fun w => A (m, w)).card

def aux_edgeCount {n : ℕ} (A : Admissibility n) : ℕ :=
  ∑ m, aux_admissibleDegree A m

lemma aux_wifeRank_le_degree {n : ℕ} (P : Profile n) (A : Admissibility n) {m w : Fin n}
    (h : A (m, w)) : wifeRank P A m w ≤ aux_admissibleDegree A m := by
  classical
  unfold wifeRank aux_admissibleDegree
  have hs : (Finset.univ.filter fun v => A (m, v) ∧ P.manRank m v < P.manRank m w) ⊂
      (Finset.univ.filter fun v => A (m, v)) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩, ?_⟩
    intro he
    have hw : w ∈ Finset.univ.filter (fun z => A (m, z)) := Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩
    have hh := (Finset.mem_filter.mp (he.symm ▸ hw)).2.2
    exact (lt_irrefl _) hh
  have hh := Finset.card_lt_card hs
  omega

lemma aux_wifeRank_le_edgeCount {n : ℕ} {P : Profile n} {A : Admissibility n} {M : PartialMatching n}
    (hM : IsPartialStable P A M) : totalWifeRank P A M ≤ aux_edgeCount A := by
  classical
  unfold totalWifeRank aux_edgeCount
  calc
    _ ≤ ∑ e ∈ M.pairs, aux_admissibleDegree A e.1 :=
      Finset.sum_le_sum fun e he => aux_wifeRank_le_degree P A (hM.1 e he)
    _ = ∑ m ∈ M.pairs.image Prod.fst, aux_admissibleDegree A m := by
      rw [Finset.sum_image M.left_inj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

lemma aux_market_edge_marginal (n : ℕ) (p : unitInterval) (m w : Fin n) :
    marketLaw n p {ω | ω.2 (m, w)} = ENNReal.ofReal (p : ℝ) := by
  have hE : {ω : Profile n × Admissibility n | ω.2 (m, w)} =
      Set.univ ×ˢ ((fun A : Admissibility n => A (m, w)) ⁻¹' {true}) := by ext ω; simp
  rw [hE, marketLaw, Measure.prod_prod, measure_univ, one_mul]
  have h₁ : (Admissibility.law n p).map (fun A : Admissibility n => A (m, w)) =
     ProbabilityTheory.bernoulliMeasure true false p :=
    (measurePreserving_eval (fun _ : Fin n × Fin n => ProbabilityTheory.bernoulliMeasure true false p)
      (m, w)).map_eq
  rw [← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _), h₁]
  simp [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal_of_nonneg p.2.1]; rfl

lemma aux_market_edge_count (n : ℕ) (p : unitInterval) :
    (∫⁻ ω : Profile n × Admissibility n, (aux_edgeCount ω.2 : ENNReal) ∂marketLaw n p) =
      ENNReal.ofReal ((n : ℝ)^2 * (p : ℝ)) := by
  classical
  have hd (A : Admissibility n) (m : Fin n) : (aux_admissibleDegree A m : ENNReal) =
      ∑ w : Fin n, if A (m, w) then 1 else 0 := by
    simp [aux_admissibleDegree]
  let E (e : Fin n × Fin n) := {ω : Profile n × Admissibility n | ω.2 e}
  have hm (ω : Profile n × Admissibility n) : (aux_edgeCount ω.2 : ENNReal) =
      ∑ e : Fin n × Fin n, (E e).indicator (1 : (Profile n × Admissibility n) → ENNReal) ω := by
    simp only [aux_edgeCount, Nat.cast_sum, hd, Fintype.sum_prod_type, E, Set.indicator_apply,
      Set.mem_ofPred_eq, Pi.one_apply]
  simp_rw [hm]
  rw [(aux_count_first_moment (marketLaw n p) Finset.univ E (fun i _ => MeasurableSet.of_discrete)).1]
  simp only [E, aux_market_edge_marginal, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  norm_cast
  ring

lemma aux_hyperbola_zero (n : ℕ) (p : unitInterval) (h : (p : ℝ) = 0) (a : ℝ) :
    hyperbolaEvent n p a = ∅ := by
  ext ω
  simp [hyperbolaEvent, h]

lemma aux_sparse_zero_bound (n : ℕ) (p : unitInterval) {a : ℝ} (ha : a < 3 / 2) :
    marketLaw n p (hyperbolaEvent n p a) ≤
      ENNReal.ofReal (Real.sqrt ((p : ℝ) * n) / (3 / 2 - a)) := by
  by_cases hn : n = 0
  · subst n
    simp [hyperbolaEvent]
  by_cases hp : (p : ℝ) = 0
  · rw [aux_hyperbola_zero n p hp a, measure_empty]
    exact bot_le
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp' : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp)
  have hs := Real.sqrt_pos.mpr (mul_pos hp' hn')
  have hnorm : Real.sqrt ((p : ℝ) * (n : ℝ)^3) = n * Real.sqrt ((p : ℝ) * n) := by
    rw [show (p : ℝ) * (n : ℝ)^3 = (n : ℝ)^2 * ((p : ℝ)*n) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]
  let v := (3 / 2 - a) * ((n : ℝ) * Real.sqrt ((p : ℝ)*n))
  have hv : 0 < v := mul_pos (sub_pos.mpr ha) (mul_pos hn' hs)
  have hin : hyperbolaEvent n p a ⊆ {ω | ENNReal.ofReal v ≤ (aux_edgeCount ω.2 : ENNReal)} := by
    intro ω h
    obtain ⟨_, _, _, hx⟩ := h
    obtain ⟨M, hM, hm⟩ := hx (3 / 2) ⟨by norm_num, le_rfl⟩
    have hq := (abs_le.mp ((le_max_left _ _).trans hm)).1
    rw [hnorm] at hq
    have hw : v ≤ (totalWifeRank ω.1 ω.2 M : ℝ) := (le_div_iff₀ (mul_pos hn' hs)).mp (by
      change (3 / 2 - a : ℝ) ≤ _
      linarith)
    have he : (totalWifeRank ω.1 ω.2 M : ℝ) ≤ aux_edgeCount ω.2 := by
      exact_mod_cast aux_wifeRank_le_edgeCount hM
    change ENNReal.ofReal v ≤ _
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hw.trans he)
  refine (measure_mono hin).trans ((meas_ge_le_lintegral_div
    ((show Measurable (fun ω : Profile n × Admissibility n => (aux_edgeCount ω.2 : ENNReal))
      from Measurable.of_discrete).aemeasurable)
      (ENNReal.ofReal_pos.mpr hv).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [aux_market_edge_count, ← ENNReal.ofReal_div_of_pos hv]
  apply ENNReal.ofReal_le_ofReal
  have hs₂ := Real.sq_sqrt (mul_nonneg hp'.le hn'.le)
  dsimp [v]
  apply (div_le_iff₀ (mul_pos (sub_pos.mpr ha) (mul_pos hn' hs))).mpr
  have h : Real.sqrt ((p : ℝ) * n) / (3 / 2 - a) *
      ((3 / 2 - a) * ((n : ℝ) * Real.sqrt ((p : ℝ)*n))) =
      (n : ℝ) * Real.sqrt ((p : ℝ) * n)^2 := by
    rw [← mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
    ring
  rw [h, hs₂]
  exact le_of_eq (by ring)

lemma aux_sparse_zero {p : ℕ → unitInterval} (hc : Tendsto (fun n : ℕ => (p n : ℝ) * n) atTop (𝓝 0))
    {a : ℝ} (ha : a < 3 / 2) :
    Tendsto (fun n => marketLaw n (p n) (hyperbolaEvent n (p n) a)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hc).div_const (3 / 2 - a)
  have h' : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.sqrt ((p n : ℝ) * n) / (3 / 2 - a)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => bot_le) (fun n => aux_sparse_zero_bound n (p n) ha)

noncomputable def aux_edgeLaw (p : unitInterval) : Measure (Bool × ℝ × ℝ) :=
  (ProbabilityTheory.bernoulliMeasure true false p).prod (aux_unitScore.prod aux_unitScore)

def aux_scoreAcceptable (x : Option unitInterval) : Set ℝ :=
  match x with
  | none => Set.univ
  | some a => Set.Iio (a : ℝ)

def aux_effectiveScore (x : Option unitInterval) : ℝ :=
  match x with
  | none => 1
  | some a => a

lemma aux_score_singleton_null (x : ℝ) : aux_unitScore {x} = 0 := by
  unfold aux_unitScore
  exact measure_singleton x

lemma aux_score_acceptable_mass (x : Option unitInterval) :
    aux_unitScore (aux_scoreAcceptable x) = ENNReal.ofReal (aux_effectiveScore x) := by
  cases x with
  | none =>
    have := aux_unitScore_probability
    simp [aux_scoreAcceptable, aux_effectiveScore]
  | some a =>
    have h : Set.Iio (a : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (a : ℝ) := by
      ext t
      constructor
      · rintro ⟨ht, h₁, _⟩
        exact ⟨h₁, ht⟩
      · intro ht
        exact ⟨ht.2, ht.1, ht.2.le.trans a.2.2⟩
    rw [aux_scoreAcceptable, aux_effectiveScore, aux_unitScore,
      Measure.restrict_apply measurableSet_Iio, h, Real.volume_Ico, sub_zero]

lemma aux_score_acceptable_measurable (x : Option unitInterval) :
    MeasurableSet (aux_scoreAcceptable x) := by
  cases x
  · exact MeasurableSet.univ
  · exact measurableSet_Iio

def aux_nonBlockingEdge (x y : Option unitInterval) : Set (Bool × ℝ × ℝ) :=
  ({true} ×ˢ (aux_scoreAcceptable x ×ˢ aux_scoreAcceptable y))ᶜ

lemma aux_nonblockingEdge_mass (p : unitInterval) (x y : Option unitInterval) :
    aux_edgeLaw p (aux_nonBlockingEdge x y) =
      ENNReal.ofReal (1 - (p : ℝ) * aux_effectiveScore x * aux_effectiveScore y) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  have hm : MeasurableSet ({true} ×ˢ (aux_scoreAcceptable x ×ˢ aux_scoreAcceptable y)) :=
    (measurableSet_singleton _).prod
      ((aux_score_acceptable_measurable x).prod (aux_score_acceptable_measurable y))
  rw [aux_nonBlockingEdge, measure_compl hm (measure_ne_top _ _), measure_univ]
  unfold aux_edgeLaw
  rw [Measure.prod_prod, Measure.prod_prod, aux_score_acceptable_mass,
    aux_score_acceptable_mass]
  have hb : (ProbabilityTheory.bernoulliMeasure true false p) {true} = ENNReal.ofReal (p : ℝ) := by
    simp [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal_of_nonneg p.2.1]; rfl
  have hx : 0 ≤ aux_effectiveScore x := by cases x with
    | none => simp [aux_effectiveScore]
    | some a => exact a.2.1
  have hy : 0 ≤ aux_effectiveScore y := by cases y with
    | none => simp [aux_effectiveScore]
    | some a => exact a.2.1
  rw [hb, ← mul_assoc, ← ENNReal.ofReal_mul p.2.1, ← ENNReal.ofReal_mul (mul_nonneg p.2.1 hx),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (mul_nonneg (mul_nonneg p.2.1 hx) hy)]

lemma aux_stable_factors {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    let E : (Fin m ⊕ Fin u) × (Fin m ⊕ Fin u) → Set (Bool × ℝ × ℝ) := fun e =>
      match e with
      | (.inl i, .inl j) => if i = j then Set.univ else aux_nonBlockingEdge (some (x i)) (some (y j))
      | (.inl i, .inr _) => aux_nonBlockingEdge (some (x i)) none
      | (.inr _, .inl j) => aux_nonBlockingEdge none (some (y j))
      | (.inr _, .inr _) => aux_nonBlockingEdge none none
    (Measure.pi (fun _ => aux_edgeLaw p)) (Set.univ.pi E) =
      (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i,
        ENNReal.ofReal (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ))) *
      (∏ i : Fin m, ENNReal.ofReal (1 - (p : ℝ) * (x i : ℝ))^u) *
      (∏ j : Fin m, ENNReal.ofReal (1 - (p : ℝ) * (y j : ℝ))^u) *
      ENNReal.ofReal (1 - (p : ℝ))^(u*u) := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  dsimp only
  rw [Measure.pi_pi, Fintype.prod_prod_type, Fintype.prod_sum_type]
  simp only [Fintype.prod_sum_type, aux_nonblockingEdge_mass]
  have hMM (i : Fin m) :
      (∏ j : Fin m, aux_edgeLaw p
        (if i = j then Set.univ else aux_nonBlockingEdge (some (x i)) (some (y j)))) =
        ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ)) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [if_pos, measure_univ, mul_one]
    exact Finset.prod_congr rfl fun j hj => by
      rw [if_neg (Finset.ne_of_mem_erase hj).symm, aux_nonblockingEdge_mass]
      rfl
  simp only [hMM, aux_effectiveScore, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul]
  simp only [← Finset.prod_pow]
  ac_rfl

lemma aux_rotation_closed_candidates {n : ℕ} {p : Profile n} {A : Admissibility n}
    {M N : Matching n}
    (hM : IsPartialStable p A M.toPartialMatching) (hN : IsPartialStable p A N.toPartialMatching)
    (hbest : ∀ w, p.womanRank w (N.symm w) ≤ p.womanRank w (M.symm w)) :
    ∀ m, M m ≠ N m → ∃ j, aux_rotationSuccessor p A M m = some j ∧ M j ≠ N j ∧ j ≠ m := by
  classical
  intro m hm
  have hw : p.womanRank (N m) m < p.womanRank (N m) (M.symm (N m)) := by
    have h := hbest (N m)
    rw [N.symm_apply_apply] at h
    refine lt_of_le_of_ne h fun he => hm ?_
    have hh := (p.womanRank (N m)).injective he
    simpa only [M.apply_symm_apply] using congrArg M hh
  have ha := hN.1 (m, N m) ((mem_toPartialMatching_pairs N m (N m)).mpr rfl)
  have hr : p.manRank m (M m) < p.manRank m (N m) := by
    apply lt_of_le_of_ne _ (fun he => hm ((p.manRank m).injective he))
    apply le_of_not_gt
    intro hb
    exact hM.2 m (N m) ((aux_complete_blocking p A M m (N m)).mpr ⟨ha, hb, hw⟩)
  have hc : aux_rotationCandidate p A M m (N m) := ⟨ha, hr, hw⟩
  obtain hn | ⟨j, hj⟩ := Option.eq_none_or_eq_some (aux_rotationSuccessor p A M m)
  · exact (((aux_rotation_successor p A M m).1.mp hn) _ hc).elim
  have hchoose := ((aux_rotation_successor p A M m).2 j).mp hj
  have hjm : j ≠ m := fun he => (lt_irrefl _) (he ▸ hchoose.1.2.1)
  refine ⟨j, hj, ?_, hjm⟩
  intro hfix
  have hdiff : M j ≠ N m := fun he => hjm (N.injective (hfix.symm.trans he))
  have hman : p.manRank m (M j) < p.manRank m (N m) :=
    lt_of_le_of_ne (hchoose.2 _ hc) (fun he => hdiff ((p.manRank m).injective he))
  have hwoman : p.womanRank (M j) m < p.womanRank (M j) (N.symm (M j)) := by
    have h := hchoose.1.2.2
    rw [M.symm_apply_apply] at h
    rw [hfix, N.symm_apply_apply]
    simpa only [hfix] using h
  exact hN.2 m (M j) ((aux_complete_blocking p A N m (M j)).mpr ⟨hchoose.1.1, hman, hwoman⟩)

lemma aux_rotation_cycle_exists {n : ℕ} {p : Profile n} {A : Admissibility n}
    {M N : Matching n}
    (hM : IsPartialStable p A M.toPartialMatching) (hN : IsPartialStable p A N.toPartialMatching)
    (hbest : ∀ w, p.womanRank w (N.symm w) ≤ p.womanRank w (M.symm w))
    (hne : M ≠ N) :
    ∃ σ : Equiv.Perm (Fin n), σ.IsCycle ∧ σ ≠ Equiv.refl _ ∧
      ∀ m, σ m ≠ m → aux_rotationSuccessor p A M m = some (σ m) ∧ M m ≠ N m := by
  classical
  let C (i : Fin n) : Prop := M i ≠ N i
  let f (i : Fin n) : Fin n := if h : C i then (aux_rotation_closed_candidates hM hN hbest i h).choose else i
  have hstep (i : Fin n) (hi : C i) :
      aux_rotationSuccessor p A M i = some (f i) ∧ C (f i) ∧ f i ≠ i := by
    unfold f
    rw [dif_pos hi]
    exact (aux_rotation_closed_candidates hM hN hbest i hi).choose_spec
  have hstart : ∃ i, C i := by
    by_contra! h
    exact hne (Equiv.ext fun i => not_ne_iff.mp (h i))
  obtain ⟨i, hi⟩ := hstart
  have horbit (k : ℕ) : C (f^[k] i) := by
    induction k with
    | zero => exact hi
    | succ k ih => simpa only [Function.iterate_succ_apply'] using (hstep _ ih).2.1
  obtain ⟨j, k, hjk, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] i)
  have ht : ∃ a b : ℕ, a < b ∧ f^[a] i = f^[b] i := by
    exact (lt_or_gt_of_ne hjk).elim (fun h => ⟨j, k, h, he⟩) (fun h => ⟨k, j, h, he.symm⟩)
  obtain ⟨a, b, hab, hab'⟩ := ht
  let x := f^[a] i
  have hx : x ∈ Function.periodicPts f := by
    refine ⟨b - a, by omega, ?_⟩
    change f^[b-a] (f^[a] i) = f^[a] i
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le, hab'.symm]
  let τ : Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype (Function.bijOn_periodicPts f).equiv
  have hτ (a : Fin n) (ha : a ∈ Function.periodicPts f) : τ a = f a :=
    Equiv.Perm.ofSubtype_apply_of_mem _ ha
  have hτx : τ x ≠ x := hτ x hx ▸ (hstep x (horbit a)).2.2
  let σ := τ.cycleOf x
  have hcycle : σ.IsCycle := Equiv.Perm.isCycle_cycleOf τ hτx
  have hfix (m : Fin n) (hm : σ m ≠ m) : τ.SameCycle x m := by
    by_contra hbad
    exact hm (Equiv.Perm.cycleOf_apply_of_not_sameCycle hbad)
  refine ⟨σ, hcycle, ?_, ?_⟩
  · intro he
    apply hτx
    rw [← Equiv.Perm.cycleOf_apply_self τ x]
    change σ x = x
    rw [he]
    rfl
  · intro m hm
    have he : σ m = τ m := (hfix m hm).cycleOf_apply
    have hperiodic : m ∈ Function.periodicPts f := by
      by_contra hp
      exact hm (he.trans (Equiv.Perm.ofSubtype_apply_of_not_mem _ hp))
    have hc : C m := by
      by_contra hd
      exact hm (he.trans ((hτ m hperiodic).trans (dif_neg (show ¬ C m from fun h => h hd))))
    rw [he, hτ m hperiodic]
    exact ⟨(hstep _ hc).1, hc⟩

lemma aux_bfs_mask_probability {ι : Type*} [Fintype ι] (p : unitInterval) (x : ι → Bool) :
    (Measure.pi (fun _ : ι => ProbabilityTheory.bernoulliMeasure true false p)) {x} =
      ∏ i, if x i then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [show ({x} : Set (ι → Bool)) = Set.univ.pi (fun i => {x i}) by
    ext y
    simp [funext_iff], Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> simp [unitInterval.toNNReal, ENNReal.ofReal,
    Real.toNNReal_of_nonneg p.2.1, Real.toNNReal_of_nonneg (sub_nonneg.mpr p.2.2)] <;> rfl

lemma aux_bfs_undiscovered_edge {n : ℕ} {m w : Fin n}
    {men women : Set (Fin n)} {examined : Set (Fin n × Fin n)}
    (hm : m ∉ men) (hw : w ∉ women)
    (hexamined : ∀ e ∈ examined, e.1 ∈ men ∨ e.2 ∈ women) :
    (m, w) ∉ examined := by
  intro h
  exact (hexamined _ h).elim hm hw

lemma aux_bernoulli_mask_count_law {ι : Type*} [Fintype ι] (p : unitInterval) :
    (Measure.pi (fun _ : ι => ProbabilityTheory.bernoulliMeasure true false p)).map
      (fun x : ι → Bool => ({i | x i = true} : Set ι).ncard) =
      ProbabilityTheory.binomial (Fintype.card ι) p := by
  classical
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let f := fun b : Bool => b = true
  have hf : Measurable f := Measurable.of_discrete
  have hμ : μ.map f = ProbabilityTheory.bernoulliMeasure True False p := by
    convert ProbabilityTheory.map_bernoulliMeasure' true false hf p using 1
    simp [f]
  have : ∀ _ : ι, IsProbabilityMeasure (μ.map f) := fun _ =>
    (inferInstance)
  have hpi := Measure.pi_map_pi (μ := fun _ : ι => μ) (f := fun _ => f)
    (fun _ => hf.aemeasurable)
  simp_rw [hμ] at hpi
  have hset (q : ι → Prop) : Measurable (fun q : ι → Prop => {i | q i}) :=
    MeasurableEquiv.setOfPred.measurable
  have hsetlaw :
      (Measure.pi (fun _ : ι => μ)).map (fun x : ι → Bool => {i | x i = true}) =
        ProbabilityTheory.setBernoulli Set.univ p := by
    rw [ProbabilityTheory.setBernoulli_eq_map, Measure.infinitePi_eq_pi]
    simp only [Set.mem_univ, ← ProbabilityTheory.bernoulliMeasure_def]
    rw [← hpi]
    exact (Measure.map_map (hset (fun _ => False)) (measurable_pi_iff.mpr fun i =>
      hf.comp (measurable_pi_apply i))).symm
  have hbool : Measurable (fun x : ι → Bool => {i | x i = true}) :=
    (hset (fun _ => False)).comp (measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i))
  change (Measure.pi (fun _ : ι => μ)).map (Set.ncard ∘ (fun x : ι → Bool => {i | x i = true})) = _
  rw [← Measure.map_map (by fun_prop : Measurable (Set.ncard : Set ι → ℕ)) hbool, hsetlaw]
  apply Measure.ext_of_measureReal_singleton
  intro k
  rw [ProbabilityTheory.map_ncard_setBernoulli_real_singleton (Set.toFinite _),
    ProbabilityTheory.binomial_real_singleton]
  simp

lemma aux_bfs_fresh_binomial {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    (p : unitInterval) (policy : List (ι × Bool) → Option ι) (hist : List (ι × Bool))
    (hpos : (Measure.pi (fun _ : ι => ProbabilityTheory.bernoulliMeasure true false p))
      (aux_revealHistory policy hist) ≠ 0) (e : ι' ↪ {i // i ∉ hist.map Prod.fst}) :
    let μ : Measure (ι → Bool) := Measure.pi (fun _ => ProbabilityTheory.bernoulliMeasure true false p)
    (ProbabilityTheory.cond μ (aux_revealHistory policy hist)).map
       (fun x : ι → Bool => ({i : ι' | x (e i).val = true} : Set ι').ncard) =
      ProbabilityTheory.binomial (Fintype.card ι') p := by
  classical
  let ν := ProbabilityTheory.bernoulliMeasure true false p
  let J := {i // i ∉ hist.map Prod.fst}
  let μ : Measure (ι → Bool) := Measure.pi (fun _ => ν)
  let g : (ι → Bool) → (J → Bool) := fun x i => x i.val
  let h : (J → Bool) → (ι' → Bool) := fun x i => x (e i)
  have hg : Measurable g := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hh : Measurable h := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hmap : (Measure.pi (fun _ : J => ν)).map h =
      Measure.pi (fun _ : ι' => ν) := by
    let U : Measure (J → Bool) := Measure.pi (fun _ : J => ν)
    have hind : ProbabilityTheory.iIndepFun (fun i (x : J → Bool) => x i) U :=
      ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
    have hi := ProbabilityTheory.iIndepFun.precomp e.injective hind
    symm
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply hh (MeasurableSet.univ_pi hS)]
    rw [show h ⁻¹' Set.univ.pi S = ⋂ i ∈ (Finset.univ : Finset ι'), (fun x => x (e i)) ⁻¹' S i by
      ext x; simp [h]]
    rw [hi.measure_inter_preimage_eq_mul _ (fun i _ => hS i)]
    exact Finset.prod_congr rfl fun i _ =>
      (measurePreserving_eval (fun _ : J => ν) (e i)).measure_preimage (hS i).nullMeasurableSet
  let count : (ι' → Bool) → ℕ := fun x => ({i : ι' | x i = true} : Set ι').ncard
  have hc : Measurable count := Measurable.of_discrete
  change (ProbabilityTheory.cond μ (aux_revealHistory policy hist)).map ((count ∘ h) ∘ g) = _
  rw [← Measure.map_map (hc.comp hh) hg, aux_adaptive_fresh (fun _ => ν) policy hist hpos,
    ← Measure.map_map hc hh, hmap, aux_bernoulli_mask_count_law]

def aux_firstUnusedAt {Ω ι : Type*} (X : ℕ → Ω → ι) (used : Set ι)
    (j : ι) (k : ℕ) : Set Ω :=
  {ω | (∀ i < k, X i ω ∈ used) ∧ X k ω = j}

lemma aux_first_unused_mass {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ : Measure Ω} {X : ℕ → Ω → ι}
    (_hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (used : Set ι) (hu : MeasurableSet used) (j : ι) (c d : ENNReal)
    (hc : ∀ i, μ (X i ⁻¹' used) = c) (hd : ∀ i, μ (X i ⁻¹' {j}) = d) (k : ℕ) :
    μ (aux_firstUnusedAt X used j k) = c^k * d := by
  classical
  let E (i : ℕ) := if i = k then {j} else used
  have hm (i : ℕ) : MeasurableSet (E i) := by by_cases i = k <;> simp [E, *]
  have he : aux_firstUnusedAt X used j k = ⋂ i ∈ Finset.range (k + 1), X i ⁻¹' E i := by
    ext ω
    simp only [aux_firstUnusedAt, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨h₁, h₂⟩ i hi
      by_cases he : i = k
      · subst i; simp [E, h₂]
      · simpa [E, he] using h₁ i (by omega)
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · simpa [E, hi.ne] using h i (by omega)
      · simpa [E] using h k (by omega)
  rw [he, hind.measure_inter_preimage_eq_mul _ (fun i _ => hm i), Finset.prod_range_succ]
  congr 1
  · rw [← Finset.card_range k, ← Finset.prod_const]
    simp only [Finset.card_range]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simpa [E, hi'.ne] using hc i
  · simpa [E] using hd k

lemma aux_first_unused_law {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ : Measure Ω} {X : ℕ → Ω → ι}
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (used : Set ι) (hu : MeasurableSet used) (j : ι) (hj : j ∉ used)
    (c d : ENNReal) (hc : ∀ i, μ (X i ⁻¹' used) = c)
    (hd : ∀ i, μ (X i ⁻¹' {j}) = d) :
    μ (⋃ k, aux_firstUnusedAt X used j k) = d / (1 - c) := by
  have hsep (a b : ℕ) (hab : a < b) :
      Disjoint (aux_firstUnusedAt X used j a) (aux_firstUnusedAt X used j b) := by
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    exact hj (h₁.2 ▸ h₂.1 a hab)
  have hdis : Pairwise (fun a b => Disjoint (aux_firstUnusedAt X used j a) (aux_firstUnusedAt X used j b)) := by
    intro a b h
    exact (lt_or_gt_of_ne h).elim (hsep a b) fun h' => (hsep b a h').symm
  have hm (k : ℕ) : MeasurableSet (aux_firstUnusedAt X used j k) := by
    have he : aux_firstUnusedAt X used j k =
        (⋂ i : ℕ, ⋂ (_ : i < k), X i ⁻¹' used) ∩ X k ⁻¹' {j} := by
      ext ω
      simp [aux_firstUnusedAt]
    rw [he]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hX i hu).inter
      (hX k (measurableSet_singleton _))
  rw [measure_iUnion hdis hm]
  simp_rw [aux_first_unused_mass hX hind used hu j c d hc hd, ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric, div_eq_mul_inv, mul_comm]

lemma aux_indep_after_past {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ι}
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (T : ℕ) (past : ℕ → Set ι) (hp : ∀ i, MeasurableSet (past i))
    (hpos : μ (⋂ i ∈ Finset.range T, X i ⁻¹' past i) ≠ 0) :
    let H := ⋂ i ∈ Finset.range T, X i ⁻¹' past i
    (∀ k E, MeasurableSet E →
      ProbabilityTheory.cond μ H (X (T + k) ⁻¹' E) = μ (X (T+k) ⁻¹' E)) ∧
    ProbabilityTheory.iIndepFun (fun k => X (T + k)) (ProbabilityTheory.cond μ H) := by
  classical
  let H := ⋂ i ∈ Finset.range T, X i ⁻¹' past i
  have hH : MeasurableSet H := MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hX i (hp i)
  have hsplit (s : Finset ℕ) (E : ℕ → Set ι) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
      μ (H ∩ ⋂ i ∈ s, X (T + i) ⁻¹' E i) = μ H *
        ∏ i ∈ s, μ (X (T + i) ⁻¹' E i) := by
    let f : ℕ ↪ ℕ := ⟨fun i => T + i, fun _ _ h => Nat.add_left_cancel h⟩
    let U := Finset.range T
    let V := s.map f
    have hd : Disjoint U V := by
      apply Finset.disjoint_left.mpr
      intro i hi hvi
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hvi
      have := Finset.mem_range.mp hi
      change T + v < T at this
      omega
    let D (i : ℕ) := if i < T then past i else E (i - T)
    have hD₁ (i : ℕ) (hi : i ∈ U) : D i = past i := if_pos (Finset.mem_range.mp hi)
    have hD₂ (i : ℕ) : D (T + i) = E i := by simp [D]
    have h₁ : (⋂ i ∈ U, X i ⁻¹' D i) = H := by
      ext ω
      simp only [H, Set.mem_iInter, Set.mem_preimage]
      constructor <;> intro h i hi
      · simpa only [hD₁ i hi] using h i hi
      · simpa only [hD₁ i hi] using h i hi
    have h₂ : (⋂ i ∈ V, X i ⁻¹' D i) = ⋂ i ∈ s, X (T + i) ⁻¹' E i := by
      ext ω
      simp only [V, Set.mem_iInter, Set.mem_preimage, Finset.mem_map]
      constructor
      · intro h i hi
        simpa only [hD₂ i] using h (T + i) ⟨i, hi, rfl⟩
      · rintro h i ⟨j, hj, rfl⟩
        change X (T+j) ω ∈ D (T+j)
        rw [hD₂]
        exact h j hj
    have hD : ∀ i ∈ U ∪ V, MeasurableSet (D i) := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · rw [hD₁ i hi]
        exact hp i
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        change MeasurableSet (D (T + j))
        rw [hD₂]
        exact hE j hj
    have hsUV : (⋂ i ∈ U ∪ V, X i ⁻¹' D i) =
        (⋂ i ∈ U, X i ⁻¹' D i) ∩ (⋂ i ∈ V, X i ⁻¹' D i) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_union]
      exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
        fun h i hi => hi.elim (h.1 i) (h.2 i)⟩
    rw [← h₁, ← h₂, ← hsUV, hind.measure_inter_preimage_eq_mul _ hD,
      Finset.prod_union hd, hind.measure_inter_preimage_eq_mul _ (fun i hi => hD i (Finset.mem_union_left _ hi))]
    rw [Finset.prod_map]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by
      change μ (X (T+i) ⁻¹' D (T+i)) = _
      rw [hD₂]
  have hcond (s : Finset ℕ) (E : ℕ → Set ι) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
      ProbabilityTheory.cond μ H (⋂ i ∈ s, X (T + i) ⁻¹' E i) =
        ∏ i ∈ s, μ (X (T + i) ⁻¹' E i) := by
    rw [ProbabilityTheory.cond_apply hH, hsplit _ _ hE, ← mul_assoc,
      ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]
  have hs (k : ℕ) (E : Set ι) (he : MeasurableSet E) :
      ProbabilityTheory.cond μ H (X (T + k) ⁻¹' E) = μ (X (T+k) ⁻¹' E) := by
    simpa using hcond {k} (fun _ => E) (fun _ _ => he)
  refine ⟨hs, ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_⟩
  intro s E hE
  rw [hcond s E hE]
  exact Finset.prod_congr rfl fun i hi => (hs i (E i) (hE i hi)).symm

lemma aux_da_skip_names {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ι}
    (hX : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X μ)
    (huniform : ∀ i (S : Finset ι), μ (X i ⁻¹' (S : Set ι)) =
      ENNReal.ofReal ((S.card : ℝ) / Fintype.card ι))
    (T : ℕ) (past : ℕ → Set ι) (hp : ∀ i, MeasurableSet (past i))
    (hpos : μ (⋂ i ∈ Finset.range T, X i ⁻¹' past i) ≠ 0)
    (used : Finset ι) (j : ι) (hj : j ∉ used) :
    ProbabilityTheory.cond μ (⋂ i ∈ Finset.range T, X i ⁻¹' past i)
      (⋃ k, aux_firstUnusedAt (fun i => X (T + i)) (used : Set ι) j k) =
      ENNReal.ofReal (1 / ((Fintype.card ι : ℝ) - used.card)) := by
  have hmeas : MeasurableSet (used : Set ι) := used.finite_toSet.measurableSet
  obtain ⟨hs, hind'⟩ := aux_indep_after_past hX hind T past hp hpos
  have hc (i : ℕ) :
      ProbabilityTheory.cond μ (⋂ i ∈ Finset.range T, X i ⁻¹' past i)
        (X (T+i) ⁻¹' (used : Set ι)) = ENNReal.ofReal ((used.card : ℝ) / Fintype.card ι) :=
    (hs i _ hmeas).trans (huniform _ used)
  have hd (i : ℕ) :
      ProbabilityTheory.cond μ (⋂ i ∈ Finset.range T, X i ⁻¹' past i)
        (X (T+i) ⁻¹' {j}) = ENNReal.ofReal (1 / (Fintype.card ι : ℝ)) := by
    rw [hs i _ (measurableSet_singleton _)]
    simpa using huniform (T+i) {j}
  rw [aux_first_unused_law (fun i => hX (T+i)) hind' _ hmeas j hj _ _ hc hd]
  have hlt : used.card < Fintype.card ι :=
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
      fun he => hj (by rw [he]; exact Finset.mem_univ j)⟩)).trans_eq (Finset.card_univ)
  have hlt' : (used.card : ℝ) < Fintype.card ι := by exact_mod_cast hlt
  have hn : (0 : ℝ) < Fintype.card ι := lt_of_le_of_lt (by positivity) hlt'
  have hd' : 0 < 1 - (used.card : ℝ) / Fintype.card ι :=
    sub_pos.mpr ((div_lt_one hn).mpr hlt')
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity : 0 ≤ (used.card : ℝ) / Fintype.card ι), ← ENNReal.ofReal_div_of_pos hd']
  congr 1
  field_simp

lemma aux_volume_scale_coordinates (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (volume : Measure (Fin d → ℝ)).map (fun x i => a * x i) =
      ENNReal.ofReal (a⁻¹ ^ d) • volume := by
  classical
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun _ => a)
  have hd : M.det = a^d := by simp [M, Matrix.det_diagonal]
  have hM : M.det ≠ 0 := by rw [hd]; exact pow_ne_zero d ha.ne'
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  rw [hd, ← inv_pow, abs_of_pos (pow_pos (inv_pos.mpr ha) _)] at h
  have hf : (fun x : Fin d → ℝ => fun i => a * x i) = (Matrix.toLin' M : (Fin d → ℝ) → _) := by
    funext x i
    simp [M, Matrix.diagonal_toLin', smul_eq_mul]
  rwa [hf]

lemma aux_simplex_normalized_section (d : ℕ) {T S : ℝ} (hT : 0 < T) (hS : 0 < S)
    {B : Set (Fin d → ℝ)} (hB : MeasurableSet B) :
    (volume : Measure (Fin d → ℝ)) {x ∈ aux_simplex d S |
      (fun i => (T / S) * x i) ∈ B} =
      ENNReal.ofReal ((S / T) ^ d) * volume (aux_simplex d T ∩ B) := by
  let f (x : Fin d → ℝ) (i : Fin d) := T / S * x i
  have hscale := div_pos hT hS
  have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i)
  have he : {x ∈ aux_simplex d S | f x ∈ B} = f ⁻¹' (aux_simplex d T ∩ B) := by
    ext x
    change ((∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ S) ∧ f x ∈ B ↔
      ((∀ i, 0 ≤ f x i) ∧ ∑ i, f x i ≤ T) ∧ f x ∈ B
    have hsum : (∑ i, f x i) = (T / S) * ∑ i, x i := (Finset.mul_sum _ _ _).symm
    have ht : (T / S) * S = T := div_mul_cancel₀ _ hS.ne'
    rw [hsum, show ((T / S) * ∑ i, x i ≤ T) ↔ (∑ i, x i) ≤ S by
      nth_rw 2 [← ht]
      exact mul_le_mul_iff_of_pos_left hscale]
    simp only [f, mul_nonneg_iff_of_pos_left hscale]
  rw [he, ← Measure.map_apply hf ((aux_simplex_measurable _ _).inter hB),
    aux_volume_scale_coordinates d hscale, inv_div, Measure.smul_apply, smul_eq_mul]

lemma aux_lintegral_coordinate_product (d : ℕ) (f : Fin d → ℝ → ENNReal)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin d → ℝ, ∏ i, f i (x i)) = ∏ i, ∫⁻ x, f i x := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one]
    rw [Measure.volume_pi_eq_dirac, measure_univ]
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
    have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    have hsplit := (he.symm e).lintegral_map_equiv (fun x : Fin (d + 1) → ℝ => ∏ i, f i (x i))
    rw [hsplit]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, e]
    simp_rw [Fin.prod_univ_succ, ← Fin.succAbove_zero, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    change (∫⁻ y : ℝ × (Fin d → ℝ), f 0 y.1 * (∏ i : Fin d, f i.succ (y.2 i))
         ∂(Measure.prod volume volume)) = _
    have hm : Measurable (fun y : Fin d → ℝ => ∏ i, f i.succ (y i)) :=
      Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable,
      ih (fun i : Fin d => f i.succ) (fun i => hf i.succ), Fin.succAbove_zero]

lemma aux_exp_product_law (d : ℕ) :
    Measure.pi (fun _ : Fin d => ProbabilityTheory.expMeasure 1) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x => ∏ i, ProbabilityTheory.exponentialPDF 1 (x i)) := by
  have : ∀ _ : Fin d, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ => ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (MeasurableSet.univ_pi hS)]
  have hp (x : Fin d → ℝ) : (Set.univ.pi S).indicator
      (fun x : Fin d → ℝ => ∏ i, ProbabilityTheory.exponentialPDF 1 (x i)) x =
        ∏ i, (S i).indicator (ProbabilityTheory.exponentialPDF 1) (x i) := by
    classical
    by_cases hx : x ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ _)) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ S i := by simpa [Set.mem_univ_pi, not_forall] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [hp]
  have hm (i : Fin d) : Measurable ((S i).indicator (ProbabilityTheory.exponentialPDF 1)) :=
    ((ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal).indicator (hS i)
  rw [aux_lintegral_coordinate_product _ _ hm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hS i), ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    withDensity_apply _ (hS i)]
  rfl

lemma aux_exp_product_density (d : ℕ) (x : Fin d → ℝ) :
    (∏ i, ProbabilityTheory.exponentialPDF 1 (x i)) =
      {y : Fin d → ℝ | ∀ i, 0 ≤ y i}.indicator
        (fun y => ENNReal.ofReal (Real.exp (-∑ i, y i))) x := by
  classical
  by_cases hx : ∀ i, 0 ≤ x i
  · rw [Set.indicator_of_mem (show x ∈ {y : Fin d → ℝ | ∀ i, 0 ≤ y i} from hx)]
    simp_rw [ProbabilityTheory.exponentialPDF_of_nonneg (hx _), one_mul,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos (-x i)).le), ← Real.exp_sum,
      Finset.sum_neg_distrib]
  · rw [Set.indicator_of_notMem (show x ∉ {y : Fin d → ℝ | ∀ i, 0 ≤ y i} from hx)]
    obtain ⟨i, hi⟩ := not_forall.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (ProbabilityTheory.exponentialPDF_of_neg (lt_of_not_ge hi))

noncomputable def aux_scaledExponentialSample (d : ℕ) (T : ℝ) (x : Fin (d+1) → ℝ) :
    Fin d → ℝ := fun i => (T / ∑ j, x j) * x i.succ

lemma aux_simplex_exp_ratio (d : ℕ) {T : ℝ} (hT : 0 < T) :
    (Measure.pi (fun _ : Fin (d+1) => ProbabilityTheory.expMeasure 1)).map
      (aux_scaledExponentialSample d T) =
      ProbabilityTheory.cond volume (aux_simplex d T) := by
  classical
  have : ∀ _ : Fin (d+1), IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ => ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let law := (Measure.pi (fun _ : Fin (d+1) => ProbabilityTheory.expMeasure 1)).map
    (aux_scaledExponentialSample d T)
  have hsample : Measurable (aux_scaledExponentialSample d T) := by
    unfold aux_scaledExponentialSample
    fun_prop
  have : IsProbabilityMeasure law := (inferInstance)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
  let g := fun y : ℝ × (Fin d → ℝ) => (y.1 + ∑ i, y.2 i, y.2)
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  have hg : MeasurePreserving g := aux_simplex_slice_change d
  have hcomp := hg.comp he
  have hsum (x : Fin (d+1) → ℝ) : (g (e x)).1 = ∑ i, x i := by
    simp [g, e, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.tail]
  have hcoords (x : Fin (d+1) → ℝ) (i : Fin d) : (g (e x)).2 i = x i.succ := by
    simp [g, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.tail]
  have hnonneg (x : Fin (d+1) → ℝ) :
      (∀ i, 0 ≤ x i) ↔ (g (e x)).2 ∈ aux_simplex d (g (e x)).1 := by
    simp only [aux_simplex, Set.mem_ofPred_eq, hsum, hcoords, Fin.sum_univ_succ, Fin.forall_fin_succ]
    constructor
    · intro h
      exact ⟨h.2, le_add_of_nonneg_left h.1⟩
    · intro h
      exact ⟨by linarith [h.2], h.1⟩
  have hz : ∀ᵐ x : Fin (d+1) → ℝ, (g (e x)).1 ≠ 0 := by
    refine ae_iff.mpr ?_
    rw [show {x : Fin (d+1) → ℝ | ¬ (g (e x)).1 ≠ 0} =
      (g ∘ e) ⁻¹' ({0} ×ˢ (Set.univ : Set (Fin d → ℝ))) by ext x; simp]
    rw [hcomp.measure_preimage ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet]
    change ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) ({0} ×ˢ Set.univ) = 0
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  let K := ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-z)) * ENNReal.ofReal ((z/T)^d)
  have hlaw (B : Set (Fin d → ℝ)) (hB : MeasurableSet B) :
      law B = K * volume (aux_simplex d T ∩ B) := by
    let U : Set (ℝ × (Fin d → ℝ)) :=
      {y | 0 < y.1 ∧ y.2 ∈ aux_simplex d y.1 ∧ (fun i => (T/y.1) * y.2 i) ∈ B}
    have hU : MeasurableSet U := by
      have hF : Measurable (fun y : ℝ × (Fin d → ℝ) => fun i : Fin d => (T/y.1) * y.2 i) :=
        measurable_pi_iff.mpr fun i => (measurable_const.div measurable_fst).mul
          ((measurable_pi_apply i).comp measurable_snd)
      have hs : Measurable (fun y : ℝ × (Fin d → ℝ) => ∑ i, y.2 i) := by fun_prop
      have ha : MeasurableSet {y : ℝ × (Fin d → ℝ) | ∀ i : Fin d, 0 ≤ y.2 i} := by
        rw [show {y : ℝ × (Fin d → ℝ) | ∀ i : Fin d, 0 ≤ y.2 i} =
          ⋂ i : Fin d, {y | 0 ≤ y.2 i} by ext; simp]
        exact MeasurableSet.iInter fun i =>
          measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
      exact (measurable_fst measurableSet_Ioi).inter
        ((ha.inter (measurableSet_le hs measurable_fst)).inter (hF hB))
    let F := U.indicator (fun y : ℝ × (Fin d → ℝ) => ENNReal.ofReal (Real.exp (-y.1)))
    have hF : Measurable F := by
      exact ((Real.measurable_exp.comp measurable_fst.neg).ennreal_ofReal).indicator hU
    change (Measure.pi (fun _ : Fin (d+1) => ProbabilityTheory.expMeasure 1)).map
      (aux_scaledExponentialSample d T) B = _
    rw [Measure.map_apply hsample hB, aux_exp_product_law, withDensity_apply _ (hsample hB),
      ← lintegral_indicator (hsample hB)]
    calc
      _ = ∫⁻ x : Fin (d+1) → ℝ, F ((g ∘ e) x) := by
        apply lintegral_congr_ae
        filter_upwards [hz] with x hx
        simp_rw [aux_exp_product_density]
        by_cases hpos : 0 < (g (e x)).1
        · by_cases h : (∀ i, 0 ≤ x i) ∧ aux_scaledExponentialSample d T x ∈ B
          · dsimp only [F, Function.comp_apply]
            have hy : (g (e x)) ∈ U := ⟨hpos, (hnonneg x).mp h.1, by
              rw [hsum]
              simp_rw [hcoords]
              exact h.2⟩
            rw [Set.indicator_of_mem (show x ∈ aux_scaledExponentialSample d T ⁻¹' B from h.2),
              Set.indicator_of_mem (show x ∈ {y : Fin (d+1) → ℝ | ∀ i, 0 ≤ y i} from h.1),
              Set.indicator_of_mem hy, hsum]
          · have hy : (g (e x)) ∉ U := fun hh => h ⟨(hnonneg x).mpr hh.2.1, by
              have hh' := hh.2.2
              simp only [hsum, hcoords] at hh'
              exact hh' ⟩
            simp only [Function.comp_apply, F, Set.indicator_of_notMem hy]
            by_cases hb : aux_scaledExponentialSample d T x ∈ B
            · rw [Set.indicator_of_mem (show x ∈ aux_scaledExponentialSample d T ⁻¹' B from hb),
                Set.indicator_of_notMem (show x ∉ {y : Fin (d+1) → ℝ | ∀ i, 0 ≤ y i}
                  from fun h' => h ⟨h', hb⟩)]
            · exact Set.indicator_of_notMem (show x ∉ aux_scaledExponentialSample d T ⁻¹' B from hb) _
        · have hy : (g (e x)) ∉ U := fun h => hpos h.1
          have hbad : ¬ ∀ i, 0 ≤ x i := fun h => hpos (lt_of_le_of_ne
            (by rw [hsum]; exact Finset.sum_nonneg fun i _ => h i) hx.symm)
          have hn : x ∉ {y : Fin (d+1) → ℝ | ∀ i, 0 ≤ y i} := hbad
          simp only [Function.comp_apply, F, Set.indicator_of_notMem hy]
          apply Set.indicator_apply_eq_zero.mpr
          intro _
          exact Set.indicator_of_notMem hn _
      _ = ∫⁻ y : ℝ × (Fin d → ℝ), F y := hcomp.lintegral_comp hF
      _ = _ := by
        change (∫⁻ y : ℝ × (Fin d → ℝ), F y ∂Measure.prod volume volume) = _
        rw [lintegral_prod _ hF.aemeasurable]
        have hinner (z : ℝ) :
            (∫⁻ x : Fin d → ℝ, F (z,x)) =
              (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t)) *
                ENNReal.ofReal ((t/T)^d) * volume (aux_simplex d T ∩ B)) z := by
          by_cases hpos : 0 < z
          · let V := {x ∈ aux_simplex d z | (fun i => (T/z)*x i) ∈ B}
            have hV : MeasurableSet V := by
              have hm : Measurable (fun x : Fin d → ℝ => fun i => (T/z) * x i) :=
                measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i)
              exact (aux_simplex_measurable _ _).inter (hm hB)
            have heq (x : Fin d → ℝ) :
                F (z,x) = V.indicator (fun _ => ENNReal.ofReal (Real.exp (-z))) x := by
              simp [F, U, V, Set.indicator_apply, hpos]
            simp_rw [heq]
            rw [lintegral_indicator_const hV, Set.indicator_of_mem (show z ∈ Set.Ioi 0 from hpos),
              aux_simplex_normalized_section d hT hpos hB, mul_assoc]
          · have heq (x : Fin d → ℝ) : F (z,x) = 0 := Set.indicator_of_notMem (show (z,x) ∉ U from fun h => hpos h.1) _
            simp_rw [heq, lintegral_zero]
            rw [Set.indicator_of_notMem (show z ∉ Set.Ioi 0 from hpos)]
        simp_rw [hinner]
        rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ (by fun_prop)]
  have hVpos : volume (aux_simplex d T) ≠ 0 := by
    rw [aux_simplex_volume d T hT.le]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hVfin : volume (aux_simplex d T) ≠ ⊤ := by
    rw [aux_simplex_volume d T hT.le]
    exact ENNReal.ofReal_ne_top
  have hK := hlaw Set.univ MeasurableSet.univ
  rw [measure_univ, Set.inter_univ] at hK
  have hK' := congrArg (· * (volume (aux_simplex d T))⁻¹) hK
  simp only [one_mul, mul_assoc, ENNReal.mul_inv_cancel hVpos hVfin, mul_one] at hK'
  ext B hB
  change law B = _
  rw [hlaw B hB, ← hK', ProbabilityTheory.cond_apply (aux_simplex_measurable d T)]

def aux_rotationStep {n : ℕ} (p : Profile n) (A : Admissibility n)
    (M N : Matching n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), σ.IsCycle ∧ σ ≠ Equiv.refl _ ∧
    (∀ m, σ m ≠ m → aux_rotationSuccessor p A M m = some (σ m)) ∧ N = σ.trans M

lemma aux_rotation_chain {n : ℕ} {p : Profile n} {A : Admissibility n} {N : Matching n}
    (hN : IsPartialStable p A N.toPartialMatching)
    (hbest : ∀ M : Matching n, IsPartialStable p A M.toPartialMatching →
      ∀ w, p.womanRank w (N.symm w) ≤ p.womanRank w (M.symm w)) :
    ∀ M : Matching n, IsPartialStable p A M.toPartialMatching →
      Relation.ReflTransGen
        (fun M M' => aux_rotationStep p A M M' ∧
          IsPartialStable p A M'.toPartialMatching ∧
          totalWifeRank p A M.toPartialMatching < totalWifeRank p A M'.toPartialMatching)
        M N := by
  classical
  let V (M : Matching n) := totalWifeRank p A M.toPartialMatching
  let bound := ∑ M : Matching n, V M
  have hbound (M : Matching n) : V M ≤ bound :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ M)
  intro M
  induction M using (InvImage.wf (fun M => bound - V M) Nat.lt_wfRel.wf).induction with
  | h M ih =>
    intro hM
    by_cases he : M = N
    · subst M
      exact .refl
    obtain ⟨σ, hcycle, hne, hsucc⟩ := aux_rotation_cycle_exists hM hN (hbest M hM) he
    let M' := σ.trans M
    have hsucc' (m : Fin n) (hm : σ m ≠ m) := (hsucc m hm).1
    obtain ⟨hs, hinc⟩ := aux_rotation_stable hM σ hsucc' hne
    have hlt : V M < V M' := hinc
    have hdec : bound - V M' < bound - V M := by have hh := hbound M'; omega
    exact (Relation.ReflTransGen.single ⟨⟨σ, hcycle, hne, hsucc', rfl⟩, hs, hinc⟩).trans (ih M' hdec hs)

def aux_flipProfile {n : ℕ} (p : Profile n) : Profile n := ⟨p.womanRank, p.manRank⟩

def aux_flipAdmissibility {n : ℕ} (A : Admissibility n) : Admissibility n :=
  fun e => A e.swap

def aux_flipMatching {n : ℕ} (M : PartialMatching n) : PartialMatching n where
  pairs := M.pairs.map (Equiv.prodComm _ _).toEmbedding
  left_inj := by
    intro a ha b hb h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg Prod.swap (M.right_inj hi hj h)
  right_inj := by
    intro a ha b hb h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg Prod.swap (M.left_inj hi hj h)

lemma aux_flip_mem {n : ℕ} (M : PartialMatching n) (m w : Fin n) :
    (w, m) ∈ (aux_flipMatching M).pairs ↔ (m, w) ∈ M.pairs := by
  unfold aux_flipMatching
  exact Finset.mem_map_equiv

lemma aux_flip_stable {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M : PartialMatching n} (hM : IsPartialStable P A M) :
    IsPartialStable (aux_flipProfile P) (aux_flipAdmissibility A) (aux_flipMatching M) := by
  constructor
  · rintro ⟨w, m⟩ h
    exact hM.1 _ ((aux_flip_mem M m w).mp h)
  · rintro w m ⟨ha, hw, hm⟩
    exact hM.2 m w ⟨ha, fun v hv => hm v ((aux_flip_mem M m v).mpr hv),
      fun u hu => hw u ((aux_flip_mem M u w).mpr hu)⟩

lemma aux_da_woman_best {n : ℕ} {P : Profile n} {A : Admissibility n}
    (hcomplete : ∀ M : PartialMatching n, IsPartialStable P A M →
      ∃ N : Matching n, N.toPartialMatching = M) :
    ∃ N : Matching n, IsPartialStable P A N.toPartialMatching ∧
      ∀ M : Matching n, IsPartialStable P A M.toPartialMatching →
        ∀ w, P.womanRank w (N.symm w) ≤ P.womanRank w (M.symm w) := by
  let Q := aux_flipProfile P
  let B := aux_flipAdmissibility A
  obtain ⟨s, hs, ht⟩ := aux_da_terminate Q B ∅
  let M' := aux_daMatching Q B s hs
  have hM' : IsPartialStable Q B M' := aux_da_stable hs ht
  have hflip : IsPartialStable P A (aux_flipMatching M') := by
    cases P
    exact aux_flip_stable hM'
  obtain ⟨N, hN⟩ := hcomplete _ hflip
  refine ⟨N, hN.symm ▸ hflip, ?_⟩
  intro M hM w
  have hMflip := aux_flip_stable hM
  have htarget : (w, M.symm w) ∈ (aux_flipMatching M.toPartialMatching).pairs :=
    (aux_flip_mem _ _ _).mpr ((mem_toPartialMatching_pairs M _ _).mpr (M.apply_symm_apply _))
  obtain ⟨v, hv, hle⟩ := aux_da_optimal hs ht hMflip w (M.symm w) htarget
  have hv' : (v, w) ∈ N.toPartialMatching.pairs := hN.symm ▸ (aux_flip_mem M' w v).mpr hv
  have he := N.eq_symm_apply.mpr ((mem_toPartialMatching_pairs N _ _).mp hv')
  exact he ▸ hle

lemma aux_rotation_chain_da {n : ℕ} {p : Profile n} {A : Admissibility n}
    (hcomplete : ∀ M : PartialMatching n, IsPartialStable p A M →
      ∃ N : Matching n, N.toPartialMatching = M) :
    ∃ M N : Matching n, IsPartialStable p A M.toPartialMatching ∧
      IsPartialStable p A N.toPartialMatching ∧
      Relation.ReflTransGen
        (fun M M' => aux_rotationStep p A M M' ∧
          IsPartialStable p A M'.toPartialMatching ∧
          totalWifeRank p A M.toPartialMatching < totalWifeRank p A M'.toPartialMatching)
        M N := by
  obtain ⟨s, hs, ht⟩ := aux_da_stable_exists n p A
  obtain ⟨M, hM⟩ := hcomplete _ ht
  have hst : IsPartialStable p A M.toPartialMatching := hM.symm ▸ ht
  obtain ⟨N, hN, hb⟩ := aux_da_woman_best hcomplete
  exact ⟨M, N, hst, hN, aux_rotation_chain hN hb M hst⟩

lemma aux_scale_Ioc_lintegral {a n : ℝ} (ha : 0 < a) (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ x in Set.Ioc 0 n, f (a*x)) =
      ENNReal.ofReal a⁻¹ * (∫⁻ z in Set.Ioc 0 (a*n), f z) := by
  have hm : Measurable (fun x : ℝ => a*x) := measurable_const.mul measurable_id
  have he : (fun x : ℝ => a*x) ⁻¹' Set.Ioc 0 (a*n) = Set.Ioc 0 n := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, mul_pos_iff_of_pos_left ha,
      mul_le_mul_iff_of_pos_left ha]
  rw [← he, ← lintegral_map hf hm, ← Measure.restrict_map hm measurableSet_Ioc, Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha),
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

lemma aux_product_jacobian_slice (d : ℕ) {p A n : ℝ} (hp : 0 < p) (hA : 0 < A)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ B in Set.Ioc 0 n, ENNReal.ofReal ((A*B)^d) * f (p*A*B)) =
      ∫⁻ z in Set.Ioc 0 (p*A*n), ENNReal.ofReal (p⁻¹^(d+1) * z^d / A) * f z := by
  let g (z : ℝ) := ENNReal.ofReal ((z/p)^d) * f z
  have hg : Measurable g := by
    unfold g
    exact (((measurable_id.div_const p).pow_const d).ennreal_ofReal).mul hf
  have he (B : ℝ) : (p * A * B) / p = A * B := by field_simp
  have hM : ∀ B : ℝ, ENNReal.ofReal ((A*B)^d) * f (p*A*B) = g ((p*A)*B) := by
    intro B
    change _ = ENNReal.ofReal (((p*A*B)/p)^d) * f (p*A*B)
    rw [he]
  simp_rw [hM]
  rw [aux_scale_Ioc_lintegral (mul_pos hp hA) g hg, ← lintegral_const_mul _ hg]
  refine setLIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
  dsimp [g]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hp.le hA.le))]
  congr 2
  simp only [div_eq_mul_inv, mul_pow, pow_succ, mul_inv]
  ring

lemma aux_product_jacobian_log {p n z : ℝ} (hp : 0 < p) (hn : 0 < n)
    (hz : z ∈ Set.Ioc (0 : ℝ) (p * n^2)) :
    (∫⁻ a in Set.Icc (z / (p*n)) n, ENNReal.ofReal a⁻¹) =
      ENNReal.ofReal (Real.log (p*n^2/z)) := by
  have hl : 0 < z / (p*n) := div_pos hz.1 (mul_pos hp hn)
  have hle : z / (p*n) ≤ n := (div_le_iff₀ (mul_pos hp hn)).mpr (by
    nlinarith [hz.2])
  have hi : IntervalIntegrable (fun a : ℝ => a⁻¹) volume (z / (p*n)) n := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    intro x hx
    exact (hl.trans_le ((Set.uIcc_of_le hle ▸ hx).1)).ne'
  have hint : IntegrableOn (fun a : ℝ => a⁻¹) (Set.Icc (z / (p*n)) n) := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hi
  have hae : 0 ≤ᵐ[volume.restrict (Set.Icc (z / (p*n)) n)] (fun a : ℝ => a⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact inv_nonneg.mpr (hl.le.trans hx.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, ← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hl hn]
  congr 2
  field_simp

lemma aux_product_jacobian (d : ℕ) {p n : ℝ} (hp : 0 < p) (hn : 0 < n)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ A in Set.Ioc 0 n, ∫⁻ B in Set.Ioc 0 n, ENNReal.ofReal ((A*B)^d) * f (p*A*B)) =
      ∫⁻ z in Set.Ioc 0 (p*n^2),
        ENNReal.ofReal (p⁻¹^(d+1) * z^d) * f z * ENNReal.ofReal (Real.log (p*n^2/z)) := by
  let g (z : ℝ) := ENNReal.ofReal (p⁻¹^(d+1) * z^d) * f z
  have hg : Measurable g := (by fun_prop : Measurable (fun z : ℝ =>
    ENNReal.ofReal (p⁻¹^(d+1) * z^d))).mul hf
  let E : Set (ℝ × ℝ) := {az | az.1 ∈ Set.Ioc 0 n ∧ az.2 ∈ Set.Ioc 0 (p*az.1*n)}
  have hE : MeasurableSet E := by
    have hi : MeasurableSet {az : ℝ × ℝ | az.2 ≤ p*az.1*n} :=
      measurableSet_le measurable_snd (by fun_prop)
    exact (measurable_fst measurableSet_Ioc).inter ((measurable_snd measurableSet_Ioi).inter hi)
  let F := E.indicator (fun az => ENNReal.ofReal az.1⁻¹ * g az.2)
  have hF : Measurable F :=
    (measurable_fst.inv.ennreal_ofReal.mul (hg.comp measurable_snd)).indicator hE
  have hfirst (A : ℝ) : (∫⁻ z : ℝ, F (A,z)) =
      (Set.Ioc (0 : ℝ) n).indicator
        (fun a => ∫⁻ z in Set.Ioc 0 (p*a*n),
          ENNReal.ofReal (p⁻¹^(d+1) * z^d / a) * f z) A := by
    by_cases hA : A ∈ Set.Ioc 0 n
    · rw [Set.indicator_of_mem hA, ← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ Set.Ioc 0 (p*A*n)
      · simp only [F, Set.indicator_of_mem (show (A,z) ∈ E from ⟨hA, hz⟩), Set.indicator_of_mem hz]
        change ENNReal.ofReal A⁻¹ * (ENNReal.ofReal (p⁻¹^(d+1) * z^d) * f z) = _
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.1.le)]
        congr 2
        ring
      · simp only [F, Set.indicator_of_notMem (show (A,z) ∉ E from fun h => hz h.2),
          Set.indicator_of_notMem hz]
    · have hi (z : ℝ) : F (A,z) = 0 := Set.indicator_of_notMem (show (A,z) ∉ E from fun h => hA h.1) _
      simp_rw [hi, lintegral_zero, Set.indicator_of_notMem hA]
  have hsecond (z : ℝ) : (∫⁻ A : ℝ, F (A,z)) =
      (Set.Ioc (0 : ℝ) (p*n^2)).indicator (fun z =>
        g z * ENNReal.ofReal (Real.log (p*n^2/z))) z := by
    by_cases hz : z ∈ Set.Ioc (0 : ℝ) (p*n^2)
    · have hl : 0 < z/(p*n) := div_pos hz.1 (mul_pos hp hn)
      have he (A : ℝ) : (A,z) ∈ E ↔ A ∈ Set.Icc (z/(p*n)) n := by
        constructor
        · intro h
          refine ⟨(div_le_iff₀ (mul_pos hp hn)).mpr ?_, h.1.2⟩
          linarith only [h.2.2]
        · intro h
          refine ⟨⟨hl.trans_le h.1, h.2⟩, hz.1, ?_⟩
          linarith only [(div_le_iff₀ (mul_pos hp hn)).mp h.1]
      have heq (A : ℝ) : F (A,z) =
          (Set.Icc (z/(p*n)) n).indicator (fun A => ENNReal.ofReal A⁻¹ * g z) A := by
        simp [F, Set.indicator_apply, he]
      simp_rw [heq]
      rw [Set.indicator_of_mem hz, lintegral_indicator measurableSet_Icc,
        lintegral_mul_const _ (show Measurable (fun a : ℝ => ENNReal.ofReal a⁻¹) from measurable_id.inv.ennreal_ofReal),
        aux_product_jacobian_log hp hn hz, mul_comm]
    · have h (A : ℝ) : (A,z) ∉ E := by
        intro hA
        apply hz
        refine ⟨hA.2.1, hA.2.2.trans ?_⟩
        calc
          p*A*n ≤ p*n*n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA.1.2 hp.le) hn.le
          _ = _ := by ring
      simp_rw [F, Set.indicator_of_notMem (h _), lintegral_zero, Set.indicator_of_notMem hz]
  calc
    _ = ∫⁻ A in Set.Ioc 0 n, ∫⁻ z in Set.Ioc 0 (p*A*n),
          ENNReal.ofReal (p⁻¹^(d+1) * z^d / A) * f z := by
        exact setLIntegral_congr_fun measurableSet_Ioc fun A hA =>
          aux_product_jacobian_slice d hp hA.1 f hf
    _ = ∫⁻ A : ℝ, ∫⁻ z : ℝ, F (A,z) := by
      simp_rw [hfirst]
      rw [lintegral_indicator measurableSet_Ioc]
    _ = ∫⁻ z : ℝ, ∫⁻ A : ℝ, F (A,z) :=
      lintegral_lintegral_swap (by exact hF.aemeasurable)
    _ = _ := by
      simp_rw [hsecond]
      rw [lintegral_indicator measurableSet_Ioc]

lemma aux_prod_one_sub_le_exp_neg {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, v i ≤ 1) :
    (∏ i ∈ s, (1 - v i)) ≤ Real.exp (-∑ i ∈ s, v i) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi => sub_nonneg.mpr (hv i hi))
    (fun i _ => by linarith [Real.add_one_le_exp (-v i)])

lemma aux_stable_exponent {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    let X : ℝ := ∑ i, (x i : ℝ)
    let Y : ℝ := ∑ j, (y j : ℝ)
    (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ))) *
      (∏ i : Fin m, (1 - (p : ℝ) * (x i : ℝ))^u) *
      (∏ j : Fin m, (1 - (p : ℝ) * (y j : ℝ))^u) *
      (1 - (p : ℝ))^(u*u) ≤
      Real.exp (-(p : ℝ)*(X+u)*(Y+u)+(p : ℝ)*(∑ i, (x i : ℝ)*(y i : ℝ))) := by
  classical
  dsimp only
  have hmul (a b : unitInterval) : (p : ℝ) * (a : ℝ) * (b : ℝ) ≤ 1 := calc
    _ ≤ (p : ℝ) * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left a.2.2 p.2.1) b.2.2 b.2.1 (mul_nonneg p.2.1 zero_le_one)
    _ ≤ _ := by simpa using p.2.2
  have h₁ : (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ))) ≤
      Real.exp (-∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (p : ℝ) * (x i : ℝ) * (y j : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro i _
      exact Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hmul (x i) (y j))
    · intro i _
      exact aux_prod_one_sub_le_exp_neg _ _ (fun j _ => hmul (x i) (y j))
  have happ (z : Fin m → unitInterval) :
      (∏ i : Fin m, (1 - (p : ℝ) * (z i : ℝ))^u) ≤
        Real.exp (-(u : ℝ) * ((p : ℝ) * ∑ i, (z i : ℝ))) := by
    rw [Finset.prod_pow]
    have h₀ (i : Fin m) : (p : ℝ) * (z i : ℝ) ≤ 1 := by
      exact (mul_le_of_le_one_right p.2.1 (z i).2.2).trans p.2.2
    refine (pow_le_pow_left₀
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h₀ i))
      (aux_prod_one_sub_le_exp_neg _ _ (fun i _ => h₀ i)) _).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Finset.mul_sum]
    congr 1
    ring
  have hup : (1 - (p : ℝ)) ^ (u*u) ≤ Real.exp (-(u : ℝ) * u * p) := by
    refine (pow_le_pow_left₀ (sub_nonneg.mpr p.2.2)
      (show 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) by linarith [Real.add_one_le_exp (-(p : ℝ))]) _).trans_eq ?_
    rw [← Real.exp_nat_mul, Nat.cast_mul]
    congr 1
    ring
  have hsum (i : Fin m) :
      ∑ j ∈ Finset.univ.erase i, (p : ℝ) * (x i : ℝ) * (y j : ℝ) =
      (p : ℝ) * (x i : ℝ) * (∑ j, (y j : ℝ)) - (p : ℝ) * (x i : ℝ) * (y i : ℝ) := by
    rw [Finset.mul_sum]
    apply eq_sub_of_add_eq
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  calc
    _ ≤ Real.exp (-∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (p : ℝ) * (x i : ℝ) * (y j : ℝ)) *
          Real.exp (-(u : ℝ) * ((p : ℝ) * ∑ i : Fin m, (x i : ℝ))) *
          Real.exp (-(u : ℝ) * ((p : ℝ) * ∑ j : Fin m, (y j : ℝ))) *
          Real.exp (-(u : ℝ) * u * p) := by
      have hx₀ : 0 ≤ ∏ i : Fin m, (1 - (p : ℝ) * (x i : ℝ))^u :=
        Finset.prod_nonneg fun i _ => pow_nonneg
          (sub_nonneg.mpr ((mul_le_of_le_one_right p.2.1 (x i).2.2).trans p.2.2)) _
      have hy₀ : 0 ≤ ∏ i : Fin m, (1 - (p : ℝ) * (y i : ℝ))^u :=
        Finset.prod_nonneg fun i _ => pow_nonneg
          (sub_nonneg.mpr ((mul_le_of_le_one_right p.2.1 (y i).2.2).trans p.2.2)) _
      exact mul_le_mul
        (mul_le_mul (mul_le_mul h₁ (happ x) hx₀ (Real.exp_nonneg _))
          (happ y) hy₀ (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
        hup (pow_nonneg (sub_nonneg.mpr p.2.2) _)
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _))
    _ = _ := by
      have hsumTotal :
          (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (p : ℝ)*(x i : ℝ)*(y j : ℝ)) =
          (p : ℝ)*(∑ i, (x i : ℝ))*(∑ j, (y j : ℝ)) -
            (p : ℝ)*(∑ i, (x i : ℝ)*(y i : ℝ)) := by
        simp_rw [hsum]
        rw [Finset.sum_sub_distrib]
        congr 1
        · rw [← Finset.sum_mul, ← Finset.mul_sum]
        · simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hsumTotal]
      congr 1
      ring

lemma aux_hyperbola_forces_diameter {n : ℕ} {p : unitInterval} {a : ℝ}
    {ω : Profile n × Admissibility n} (h : ω ∈ hyperbolaEvent n p a) :
    ∃ M N : PartialMatching n, IsPartialStable ω.1 ω.2 M ∧ IsPartialStable ω.1 ω.2 N ∧
      5 / 6 - 2 * a ≤
        |(totalWifeRank ω.1 ω.2 M : ℝ) - totalWifeRank ω.1 ω.2 N| /
          Real.sqrt ((p : ℝ) * (n : ℝ)^3) := by
  obtain ⟨_, _, _, he⟩ := h
  obtain ⟨M, hM, hm⟩ := he (3 / 2) ⟨by norm_num, le_rfl⟩
  obtain ⟨N, hN, hn⟩ := he (2 / 3) ⟨le_rfl, by norm_num⟩
  let s := Real.sqrt ((p : ℝ) * (n : ℝ)^3)
  have hl := (abs_le.mp ((le_max_left _ _).trans hm)).1
  have hu := (abs_le.mp ((le_max_left _ _).trans hn)).2
  change -a ≤ (totalWifeRank ω.1 ω.2 M : ℝ) / s - 3/2 at hl
  change (totalWifeRank ω.1 ω.2 N : ℝ) / s - 2/3 ≤ a at hu
  refine ⟨M, N, hM, hN, ?_⟩
  change _ ≤ |(totalWifeRank ω.1 ω.2 M : ℝ) - totalWifeRank ω.1 ω.2 N| / s
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  rw [← show |s| = s from abs_of_nonneg hs, ← abs_div, sub_div]
  exact (show 5 / 6 - 2 * a ≤ (totalWifeRank ω.1 ω.2 M : ℝ) / s -
    (totalWifeRank ω.1 ω.2 N : ℝ) / s by linarith).trans (le_abs_self _)

lemma aux_sparse_positive_limit {p : ℕ → unitInterval} {a : ℝ} (ha : a < 5 / 12)
    {diam : ∀ n, (Profile n × Admissibility n) → ℝ}
    (hdiam : ∀ n ω M N, IsPartialStable ω.1 ω.2 M → IsPartialStable ω.1 ω.2 N →
      |(totalWifeRank ω.1 ω.2 M : ℝ) - totalWifeRank ω.1 ω.2 N| /
        Real.sqrt ((p n : ℝ) * (n : ℝ)^3) ≤ diam n ω)
    (hlim : ∀ v > 0, Tendsto (fun n => marketLaw n (p n) {ω | v ≤ diam n ω}) atTop (𝓝 0)) :
    Tendsto (fun n => marketLaw n (p n) (hyperbolaEvent n (p n) a)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hlim (5 / 6 - 2*a) (by linarith)) (fun _ => bot_le) fun n => measure_mono ?_
  intro ω hω
  obtain ⟨M, N, hM, hN, hx⟩ := aux_hyperbola_forces_diameter hω
  exact hx.trans (hdiam n ω M N hM hN)

lemma aux_sparse_bounded {c : ℕ → ℝ} {prob : ℕ → ENNReal} (C : ℝ)
    (hc : ∀ n, c n ∈ Set.Icc 0 C)
    (hzero : ∀ (s : ℕ → ℕ), StrictMono s → Tendsto (c ∘ s) atTop (𝓝 0) →
      Tendsto (prob ∘ s) atTop (𝓝 0))
    (hpos : ∀ (s : ℕ → ℕ), StrictMono s → ∀ d > 0, Tendsto (c ∘ s) atTop (𝓝 d) →
      Tendsto (prob ∘ s) atTop (𝓝 0)) :
    Tendsto prob atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => (not_lt_bot ha).elim, ?_⟩
  intro τ hτ
  by_contra h
  have hf : ∃ᶠ n in atTop, τ ≤ prob n := by simpa only [Filter.Frequently, not_le] using h
  choose u hu huτ using frequently_atTop.mp hf
  obtain ⟨r, hr, hur⟩ := strictMono_subseq_of_id_le hu
  let s := u ∘ r
  have hs : StrictMono s := hur
  obtain ⟨d, hd, a, ha, halim⟩ := tendsto_subseq_of_bounded
    (isCompact_Icc (a := (0 : ℝ)) (b := C)).isBounded (fun n => hc (s n))
  rw [isClosed_Icc.closure_eq] at hd
  have hlim : Tendsto (prob ∘ (s ∘ a)) atTop (𝓝 0) := by
    rcases hd.1.eq_or_lt with h₀ | hplus
    · exact hzero (s ∘ a) (hs.comp ha) (h₀.symm ▸ halim)
    · exact hpos (s ∘ a) (hs.comp ha) d hplus halim
  obtain ⟨i, hi⟩ := ((tendsto_order.mp hlim).2 τ hτ).exists
  exact (not_lt_of_ge (huτ (r (a i)))) hi

lemma aux_gamma_lmgf (m : ℕ) (hm : 1 ≤ m) {l : ℝ} (hl : l < 1) :
    (∫⁻ z : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (l*z) * aux_gamma_density m z)) =
      ENNReal.ofReal ((1-l)⁻¹^m) := by
  have hi : IntegrableOn (fun z => Real.exp (l*z) * aux_gamma_density m z) (Set.Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [aux_gamma_mgf m hm hl]
    exact pow_ne_zero _ (inv_ne_zero (sub_pos.mpr hl).ne')
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)]
      (fun z => Real.exp (l*z) * aux_gamma_density m z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz' : 0 ≤ z := hz.le
    unfold aux_gamma_density
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, aux_gamma_mgf m hm hl]

lemma aux_gamma_linear_tail (m : ℕ) (hm : 1 ≤ m) (l t a : ℝ) (hl : l + t < 1) :
    (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | a ≤ t*z},
      ENNReal.ofReal (Real.exp (l*z) * aux_gamma_density m z)) ≤
      ENNReal.ofReal (Real.exp (-a) * (1-l-t)⁻¹^m) := by
  let F (z : ℝ) := ENNReal.ofReal (Real.exp ((l+t)*z) * aux_gamma_density m z)
  have hF : Measurable F := by unfold F aux_gamma_density; fun_prop
  have hs : MeasurableSet (Set.Ioi 0 ∩ {z : ℝ | a ≤ t*z}) :=
    measurableSet_Ioi.inter (measurableSet_le measurable_const (measurable_const.mul measurable_id))
  calc
    _ ≤ ∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | a ≤ t*z}, ENNReal.ofReal (Real.exp (-a)) * F z := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with z hz
      have hz' : 0 ≤ z := hz.1.le
      have hd : 0 ≤ aux_gamma_density m z := by unfold aux_gamma_density; positivity
      have ha' : a ≤ t*z := hz.2
      have ha : l*z ≤ -a + (l+t)*z := by linarith only [ha']
      dsimp [F]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) hd)
    _ ≤ ∫⁻ z : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-a)) * F z :=
      lintegral_mono_set Set.inter_subset_left
    _ = _ := by
      rw [lintegral_const_mul _ hF, show (∫⁻ z : ℝ in Set.Ioi 0, F z) =
        ENNReal.ofReal ((1-(l+t))⁻¹^m) from aux_gamma_lmgf m hm hl,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 4
      ring

lemma aux_gamma_chernoff_parameters {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ t₁ t₂ κ : ℝ, 0 < t₁ ∧ t₂ < 0 ∧ 0 < κ ∧
      ∀ᶠ l : ℝ in 𝓝 0,
        l+t₁ < 1 ∧ l+t₂ < 1 ∧
        -t₁*(1+θ) - Real.log (1-l-t₁) < -κ ∧
        -t₂*(1-θ) - Real.log (1-l-t₂) < -κ := by
  let t := θ/4
  have ht : 0 < t := by dsimp [t]; linarith
  have ht' : t < 1 / 4 := by dsimp [t]; linarith
  have h₁ : -t*(1+θ) - Real.log (1-t) < 0 := by
    have hpos : 0 < 1-t := by linarith
    have hl := Real.one_sub_inv_le_log_of_pos hpos
    have h : (1-t)⁻¹ < 1 + t*(1+θ) := by
      rw [← one_div]
      apply (div_lt_iff₀ hpos).mpr
      have ha : 0 < θ - t*(1+θ) := by
        have := mul_pos ht (by linarith : 0 < 3-θ)
        dsimp [t] at this ⊢
        nlinarith
      nlinarith [mul_pos ht ha]
    linarith
  have h₂ : -(-t)*(1-θ) - Real.log (1-(-t)) < 0 := by
    have hpos : 0 < 1+t := by linarith
    have hl := Real.one_sub_inv_le_log_of_pos hpos
    have h : (1+t)⁻¹ < 1 - t*(1-θ) := by
      rw [← one_div]
      apply (div_lt_iff₀ hpos).mpr
      have ha : 0 < θ - t*(1-θ) := by
        have := mul_pos ht (by linarith : 0 < 3+θ)
        dsimp [t] at this ⊢
        nlinarith
      nlinarith [mul_pos ht ha]
    rw [sub_neg_eq_add]
    linarith
  let κ := min (-(-t*(1+θ) - Real.log (1-t))/2) (-(-(-t)*(1-θ) - Real.log (1-(-t)))/2)
  have hκ : 0 < κ := lt_min (by linarith) (by linarith)
  have ha : -t*(1+θ) - Real.log (1-t) < -κ := by
    have := min_le_left (-(-t*(1+θ) - Real.log (1-t))/2)
      (-(-(-t)*(1-θ) - Real.log (1-(-t)))/2)
    change κ ≤ _ at this
    linarith
  have hb : -(-t)*(1-θ) - Real.log (1-(-t)) < -κ := by
    have := min_le_right (-(-t*(1+θ) - Real.log (1-t))/2)
      (-(-(-t)*(1-θ) - Real.log (1-(-t)))/2)
    change κ ≤ _ at this
    linarith
  refine ⟨t, -t, κ, ht, neg_neg_of_pos ht, hκ, ?_⟩
  have hc (a b : ℝ) (hb : b < 1) : ContinuousAt (fun l : ℝ =>
      a - Real.log (1-l-b)) 0 := by
    exact continuousAt_const.sub ((Real.continuousAt_log (by dsimp; linarith)).comp (by fun_prop))
  filter_upwards [(continuousAt_id.add (continuousAt_const (y := t))).tendsto.eventually_lt_const
      (by linarith : (0 : ℝ)+t < 1),
    (continuousAt_id.add (continuousAt_const (y := -t))).tendsto.eventually_lt_const
      (by linarith : (0 : ℝ)+(-t) < 1),
    (hc (-t*(1+θ)) t (by linarith)).tendsto.eventually_lt_const (by simpa using ha),
    (hc (-(-t)*(1-θ)) (-t) (by linarith)).tendsto.eventually_lt_const (by simpa using hb)]
    with l h₁' h₂' h₃ h₄
  exact ⟨h₁', h₂', h₃, h₄⟩

lemma aux_gamma_tail (b θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ κ > 0, ∀ᶠ m : ℕ in atTop,
      (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | (1+θ)*(m : ℝ) < z},
          ENNReal.ofReal (Real.exp (b/m*z) * aux_gamma_density m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)) ∧
      (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | z < (1-θ)*(m : ℝ)},
          ENNReal.ofReal (Real.exp (b/m*z) * aux_gamma_density m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)) := by
  obtain ⟨t₁, t₂, κ, ht₁, ht₂, hκ, ht⟩ := aux_gamma_chernoff_parameters hθ hθ'
  have hb : Tendsto (fun m : ℕ => b / (m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul b)
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hb.eventually ht] with m hm h
  have bound (t T : ℝ) (hl : b/m+t < 1)
      (ht : -t*T - Real.log (1-b/m-t) < -κ) :
      (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | (t*T)*(m : ℝ) ≤ t*z},
          ENNReal.ofReal (Real.exp (b/m*z) * aux_gamma_density m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)) := by
    have hr : 0 < (1-b/(m : ℝ)-t) := by linarith
    refine (aux_gamma_linear_tail m hm _ _ _ hl).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [show (1-b/(m : ℝ)-t)⁻¹^m =
      Real.exp ((m : ℝ)*(-Real.log (1-b/(m : ℝ)-t))) by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hr], ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right ht.le (show 0 ≤ (m : ℝ) by positivity)
    linarith
  refine ⟨(lintegral_mono_set ?_).trans (bound t₁ (1+θ) h.1 h.2.2.1),
    (lintegral_mono_set ?_).trans (bound t₂ (1-θ) h.2.1 h.2.2.2)⟩
  · rintro z ⟨hz, hz'⟩
    exact ⟨hz, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz'.le ht₁.le⟩
  · rintro z ⟨hz, hz'⟩
    exact ⟨hz, by rw [mul_assoc]; exact mul_le_mul_of_nonpos_left hz'.le ht₂.le⟩

lemma aux_product_three_error {a b c η : ℝ}
    (hη : η ≤ 1 / 2) (ha : |a - 1| ≤ η) (hb : |b - 1| ≤ η) (hc : |c - 1| ≤ η) :
    |a*b*c - 1| ≤ 8*η := by
  have hη₀ : 0 ≤ η := (abs_nonneg _).trans ha
  have hB : |b| ≤ 3 / 2 := by
    rw [show b = (b - 1) + 1 by ring]
    have h := abs_add_le (b - 1) (1 : ℝ)
    rw [abs_one] at h
    linarith
  have hC : |c| ≤ 3 / 2 := by
    rw [show c = (c - 1) + 1 by ring]
    have h := abs_add_le (c - 1) (1 : ℝ)
    rw [abs_one] at h
    linarith
  have h₁ : |(a - 1)*b*c| ≤ (9/4)*η := by
    simp only [abs_mul]
    exact (mul_le_mul (mul_le_mul ha hB (abs_nonneg _) hη₀) hC
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h₂ : |(b - 1)*c| ≤ (3/2)*η := by
    rw [abs_mul]
    exact (mul_le_mul hb hC (abs_nonneg _) hη₀).trans_eq (by ring)
  rw [show a*b*c - 1 = (a-1)*b*c + (b-1)*c + (c-1) by ring]
  have h := abs_add_le ((a-1)*b*c + (b-1)*c) (c-1)
  have h' := abs_add_le ((a-1)*b*c) ((b-1)*c)
  linarith

lemma aux_above_product {p n X Y W H a : ℝ}
    (hp : 0 < p) (hn : 0 < n) (hX : 0 < X) (hY : 0 < Y)
    (hW : |W / (p*n*X) - 1| ≤ min (1/2) (a/8))
    (hH : |H / (p*n*Y) - 1| ≤ min (1/2) (a/8))
    (hXY : |p*X*Y/n - 1| ≤ min (1/2) (a/8)) :
    |W / Real.sqrt (p*n^3) * (H / Real.sqrt (p*n^3)) - 1| ≤ a := by
  have hh : 0 < p*n^3 := by positivity
  have hs := Real.sqrt_pos.mpr hh
  have h : W / Real.sqrt (p*n^3) * (H / Real.sqrt (p*n^3)) =
      W / (p*n*X) * (H / (p*n*Y)) * (p*X*Y/n) := by
    rw [← mul_div_mul_comm, ← pow_two, Real.sq_sqrt hh.le]
    field_simp
  rw [h]
  exact (aux_product_three_error (min_le_left _ _) hW hH hXY).trans (by
    linarith [min_le_right (1/2 : ℝ) (a/8)])

lemma aux_upper_endpoint_constants {δ : ℝ} (hδ : 0 < δ) :
    ∃ ζ b : ℝ, 0 < ζ ∧ 0 < b ∧ b < 2/3 ∧
      b = 2*(1+ζ)/(3*Real.sqrt (1+δ)) := by
  have h : 1 < Real.sqrt (1+δ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
      (show (1 : ℝ) < 1+δ by linarith)
  let ζ := (Real.sqrt (1+δ)-1)/2
  have hζ : 0 < ζ := div_pos (sub_pos.mpr h) (by norm_num)
  let b := 2*(1+ζ)/(3*Real.sqrt (1+δ))
  refine ⟨ζ, b, hζ, by dsimp [b]; positivity, ?_, rfl⟩
  refine (div_lt_iff₀ (by positivity : 0 < 3*Real.sqrt (1+δ))).mpr ?_
  dsimp [ζ]
  linarith

lemma aux_upper_endpoints {δ ζ b c n W H q r η : ℝ}
    (hδ : 0 < δ) (hζ : 0 < ζ) (hn : 1 < n)
    (hc : (9/4)*(1+δ)*(Real.log n)^2 ≤ c)
    (hb : b = 2*(1+ζ)/(3*Real.sqrt (1+δ))) (hb₀ : 0 < b)
    (hW : W ≤ (1+ζ)*n*Real.log n) (hH : H ≤ (1+ζ)*n*Real.log n)
    (hprod : |q*r - 1| ≤ η) (hr₀ : 0 < r) (hr : r ≤ b) (hη : η < 1-(3/2)*b) :
    W/(n*Real.sqrt c) ≤ b ∧ H/(n*Real.sqrt c) ≤ b ∧ 3/2 < q := by
  have hn₀ : 0 < n := by linarith
  have hL := Real.log_pos hn
  have hδ₀ : 0 < 1+δ := by positivity
  have ht : 0 < Real.sqrt (1+δ) := Real.sqrt_pos.mpr hδ₀
  have hscale : (3/2)*Real.sqrt (1+δ)*Real.log n ≤ Real.sqrt c := by
    have hu := Real.sqrt_le_sqrt hc
    have hs : ((3/2)*Real.sqrt (1+δ)*Real.log n)^2 = (9/4)*(1+δ)*(Real.log n)^2 := by
      calc
        _ = (9/4)*(Real.sqrt (1+δ))^2*(Real.log n)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hδ₀.le]
    rw [← hs, Real.sqrt_sq (by positivity)] at hu
    exact hu
  have hpos : 0 < Real.sqrt c := (show 0 < (3/2) * Real.sqrt (1+δ) * Real.log n by positivity).trans_le hscale
  have hu : (1+ζ)*n*Real.log n ≤ b*(n*Real.sqrt c) := by
    have h := mul_le_mul_of_nonneg_left hscale (show 0 ≤ b*n by positivity)
    have h' : b*n*((3/2)*Real.sqrt (1+δ)*Real.log n) = (1+ζ)*n*Real.log n := by
      rw [hb]
      field_simp
    rw [h'] at h
    simpa only [mul_assoc] using h
  have hqp : (3/2)*r < q*r := by linarith [(abs_le.mp hprod).1]
  exact ⟨(div_le_iff₀ (mul_pos hn₀ hpos)).mpr (hW.trans hu),
    (div_le_iff₀ (mul_pos hn₀ hpos)).mpr (hH.trans hu), lt_of_mul_lt_mul_right hqp hr₀.le⟩

lemma aux_exp_positive_ae :
    ∀ᵐ x : ℝ ∂ProbabilityTheory.expMeasure 1, 0 < x := by
  apply ae_iff.mpr
  rw [show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext; simp,
    ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure, withDensity_apply _ measurableSet_Iic]
  rw [← restrict_Iio_eq_restrict_Iic]
  exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl

lemma aux_exp_mgf {t : ℝ} (ht : t < 1) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂ProbabilityTheory.expMeasure 1) =
      ENNReal.ofReal (1-t)⁻¹ := by
  have hpdf : (volume : Measure ℝ).withDensity (ProbabilityTheory.exponentialPDF 1) =
      ProbabilityTheory.expMeasure 1 := rfl
  have hmf : Measurable (ProbabilityTheory.exponentialPDF 1) :=
    (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal
  have hmg : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (t*x))) := by fun_prop
  rw [← hpdf, lintegral_withDensity_eq_lintegral_mul _ hmf hmg]
  simp only [Pi.mul_apply]
  have he (x : ℝ) :
      ProbabilityTheory.exponentialPDF 1 x * ENNReal.ofReal (Real.exp (t*x)) =
        (Set.Ioi (0 : ℝ)).indicator
          (fun u => ENNReal.ofReal (Real.exp (t*u) * aux_gamma_density 1 u)) x ∨ x = 0 := by
    by_cases hx₀ : x = 0
    · exact Or.inr hx₀
    left
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx),
        ProbabilityTheory.exponentialPDF_of_nonneg hx.le, one_mul,
        ← ENNReal.ofReal_mul (by positivity)]
      simp [aux_gamma_density, mul_comm]
    · have hn : x < 0 := lt_of_le_of_ne (le_of_not_gt hx) hx₀
      rw [ProbabilityTheory.exponentialPDF_of_neg hn, zero_mul,
        Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx)]
  have hs : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    apply ae_iff.mpr
    simp
  rw [lintegral_congr_ae (f := fun x => ProbabilityTheory.exponentialPDF 1 x *
      ENNReal.ofReal (Real.exp (t*x))) (g := (Set.Ioi (0 : ℝ)).indicator
        (fun u => ENNReal.ofReal (Real.exp (t*u) * aux_gamma_density 1 u))) (by
    filter_upwards [hs] with x hx
    exact (he x).resolve_right hx), lintegral_indicator measurableSet_Ioi]
  simpa using aux_gamma_lmgf 1 (by norm_num) ht

lemma aux_exp_sum_mgf (m : ℕ) {t : ℝ} (ht : t < 1) :
    (∫⁻ x : Fin m → ℝ, ENNReal.ofReal (Real.exp (t*∑ i, x i))
      ∂(Measure.pi fun _ => ProbabilityTheory.expMeasure 1)) =
      ENNReal.ofReal ((1-t)⁻¹^m) := by
  have hh (x : Fin m → ℝ) : ENNReal.ofReal (Real.exp (t*∑ i, x i)) =
      ∏ i, ENNReal.ofReal (Real.exp (t*x i)) := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  rw [aux_exp_product_law, lintegral_withDensity_eq_lintegral_mul]
  · simp only [Pi.mul_apply, hh, ← Finset.prod_mul_distrib]
    have hm (i : Fin m) : Measurable (fun x : ℝ => ProbabilityTheory.exponentialPDF 1 x *
        ENNReal.ofReal (Real.exp (t*x))) :=
      (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal.mul (by fun_prop)
    rw [aux_lintegral_coordinate_product _ _ hm]
    have he : (∫⁻ x, ProbabilityTheory.exponentialPDF 1 x * ENNReal.ofReal (Real.exp (t*x))) =
        ENNReal.ofReal (1-t)⁻¹ := by
      have hmf : Measurable (ProbabilityTheory.exponentialPDF 1) :=
        (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal
      have hmg : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (t*x))) := by fun_prop
      exact (lintegral_withDensity_eq_lintegral_mul _ hmf hmg).symm.trans (aux_exp_mgf ht)
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (inv_nonneg.mpr (sub_nonneg.mpr ht.le))]
  · exact Finset.measurable_prod _ fun i _ =>
      (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal.comp (measurable_pi_apply i)
  · fun_prop

lemma aux_exp_sum_upper {h : ℝ} (hh : 0 < h) :
    ∃ γ > 0, ∀ m : ℕ, (Measure.pi (fun _ : Fin m => ProbabilityTheory.expMeasure 1))
      {x | (1+h)*(m : ℝ) < ∑ i, x i} ≤ ENNReal.ofReal (Real.exp (-γ*m)) := by
  let t := min (1/4 : ℝ) (h/(2*(1+h)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht' : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let γ := t*(1+h) + Real.log (1-t)
  have hg : 0 < γ := by
    have ht1 := sub_pos.mpr ht'
    have hlog := Real.one_sub_inv_le_log_of_pos ht1
    have h₀ : t*(1+h) ≤ h/2 := by
      have hb := (le_div_iff₀ (by positivity : 0 < 2*(1+h))).mp (min_le_right (1/4 : ℝ)
        (h/(2*(1+h))))
      change t*(2*(1+h)) ≤ h at hb
      linarith
    have h₁ : (1-t)⁻¹ < 1 + t*(1+h) := by
      rw [← one_div]
      apply (div_lt_iff₀ ht1).mpr
      nlinarith [mul_pos ht (show 0 < h - t*(1+h) by linarith)]
    dsimp [γ]
    linarith
  refine ⟨γ, hg, fun m => ?_⟩
  let ν : Measure (Fin m → ℝ) := Measure.pi fun _ => ProbabilityTheory.expMeasure 1
  let S : Set (Fin m → ℝ) := {x | (1+h)*(m : ℝ) < ∑ i, x i}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hF : Measurable (fun x : Fin m → ℝ => ENNReal.ofReal (Real.exp (t*∑ i, x i))) := by fun_prop
  calc
    ν S = ∫⁻ x, S.indicator (1 : (Fin m → ℝ) → ENNReal) x ∂ν :=
      (lintegral_indicator_one hS).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-t*((1+h)*m))) *
        ENNReal.ofReal (Real.exp (t*∑ i, x i)) ∂ν := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx, Pi.one_apply]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← Real.exp_add, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        apply Real.one_le_exp
        have hh := mul_le_mul_of_nonneg_left (show (1+h)*(m : ℝ) ≤ ∑ i, x i from (show
          (1+h)*(m : ℝ) < ∑ i, x i from hx).le) ht.le
        linarith
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
    _ = _ := by
      rw [lintegral_const_mul _ hF, aux_exp_sum_mgf m ht',
        show (1-t)⁻¹ ^ m = Real.exp ((m : ℝ)*(-Real.log (1-t))) by
          rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (sub_pos.mpr ht')],
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      dsimp [γ]
      ring

lemma aux_simplex_cap {h : ℝ} (hh : 0 < h) :
    ∃ γ > 0, ∀ (d : ℕ) (T : ℝ), 0 < T →
      aux_simplexCap d T ≤ ENNReal.ofReal
        (Real.exp (-γ*(d+1 : ℕ)) +
          Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-((1+h)*(d+1 : ℕ)/T)))) := by
  obtain ⟨γ, hγ, htail⟩ := aux_exp_sum_upper hh
  refine ⟨γ, hγ, fun d T hT => ?_⟩
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let ν : Measure (Fin (d+1) → ℝ) := Measure.pi fun _ => ProbabilityTheory.expMeasure 1
  let S (x : Fin (d+1) → ℝ) := ∑ i, x i
  let T₀ : ℝ := (1+h)*(d+1 : ℕ)
  let H : Set (Fin (d+1) → ℝ) := {x | T₀ < S x}
  let C : Set (Fin (d+1) → ℝ) := Set.univ.pi fun _ => Set.Iic (T₀/T)
  let F := aux_scaledExponentialSample d T
  have hF : Measurable F := by unfold F aux_scaledExponentialSample; fun_prop
  have hcap : aux_simplexCap d T = ν (F ⁻¹' aux_simplexSlice d T) := by
    rw [← Measure.map_apply hF (aux_simplex_slice_measurable _ _)]
    change _ = ((Measure.pi fun _ : Fin (d+1) => ProbabilityTheory.expMeasure 1).map
      (aux_scaledExponentialSample d T)) (aux_simplexSlice d T)
    rw [aux_simplex_exp_ratio d hT, ProbabilityTheory.cond_apply (aux_simplex_measurable _ _),
      Set.inter_eq_right.mpr (aux_simplex_slice_subset d T), aux_simplexCap, if_neg hT.ne',
      div_eq_mul_inv, mul_comm]
  have hpos : ∀ᵐ x ∂ν, ∀ i, 0 < x i := by
    apply ae_all_iff.mpr
    intro i
    let e := fun x : Fin (d+1) → ℝ => x i
    have hm : MeasurePreserving e ν (ProbabilityTheory.expMeasure 1) :=
      measurePreserving_eval _ i
    have haux : ∀ᵐ y : ℝ ∂ν.map e, 0 < y := hm.map_eq.symm ▸ aux_exp_positive_ae
    exact (ae_map_iff hm.aemeasurable measurableSet_Ioi).mp haux
  have hmon : ν (F ⁻¹' aux_simplexSlice d T) ≤ ν (H ∪ C) := by
    apply measure_mono_ae
    filter_upwards [hpos] with x hx hxB
    by_cases hs : T₀ < S x
    · exact Or.inl hs
    right
    have hsum : 0 < S x := by
      exact (hx 0).trans_le (Finset.single_le_sum (fun i _ => (hx i).le) (Finset.mem_univ 0))
    have hcoef : 0 < T / S x := div_pos hT hsum
    have hscale (i : Fin (d+1)) (hi : (T / S x) * x i ≤ 1) : x i ≤ T₀/T := by
      have hi' := mul_le_mul_of_nonneg_right hi hsum.le
      rw [one_mul, show (T / S x) * x i * S x = x i * T by field_simp] at hi'
      exact (le_div_iff₀ hT).mpr (hi'.trans (le_of_not_gt hs))
    have hzero : (T / S x) * x 0 ≤ 1 := by
      have hrest : T - (∑ i : Fin d, F x i) = (T / S x) * x 0 := by
        change T - (∑ i : Fin d, (T/S x)*x i.succ) = _
        rw [← Finset.mul_sum]
        have he : S x = x 0 + ∑ i : Fin d, x i.succ := Fin.sum_univ_succ _
        calc
          _ = (T/S x) * S x - (T/S x) * ∑ i : Fin d, x i.succ := by rw [div_mul_cancel₀ _ hsum.ne']
          _ = _ := by rw [← mul_sub, he, add_sub_cancel_right]
      have hB : F x ∈ aux_simplexSlice d T := hxB
      rw [← hrest]
      exact hB.2.2
    refine fun i _ => ?_
    refine Fin.cases (hscale 0 hzero) (fun j => hscale j.succ ?_) i
    have hB : F x ∈ aux_simplexSlice d T := hxB
    exact (hB.1 j (Set.mem_univ _)).2
  have hC : ν C = ENNReal.ofReal (1 - Real.exp (-(T₀/T)))^(d+1) := by
    have hT₀ : 0 ≤ T₀/T := by dsimp [T₀]; positivity
    change (Measure.pi (fun _ : Fin (d+1) => ProbabilityTheory.expMeasure 1))
      (Set.univ.pi fun _ => Set.Iic (T₀/T)) = _
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ProbabilityTheory.ofReal_cdf _, ProbabilityTheory.cdf_expMeasure_eq one_pos,
      if_pos hT₀, one_mul]
  have hbound : ν C ≤ ENNReal.ofReal (Real.exp (-((d+1 : ℕ) : ℝ)*Real.exp (-(T₀/T)))) := by
    have hz : 0 ≤ T₀/T := by dsimp [T₀]; positivity
    have h₀ := sub_nonneg.mpr ((Real.exp_le_one_iff).mpr (neg_nonpos.mpr hz))
    have hpos := Real.exp_nonneg (-Real.exp (-(T₀/T)))
    rw [hC, ← ENNReal.ofReal_pow h₀,
      show -((d+1 : ℕ) : ℝ)*Real.exp (-(T₀/T)) =
        ((d+1 : ℕ) : ℝ)*(-Real.exp (-(T₀/T))) by ring, Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ h₀
    linarith [Real.add_one_le_exp (-Real.exp (-(T₀/T)))]
  rw [hcap, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hmon.trans ((measure_union_le _ _).trans (add_le_add (htail (d+1)) hbound))

def aux_rankAddition (x y : unitInterval) : Set (Bool × ℝ × ℝ) :=
  {true} ×ˢ (Set.Iio (x : ℝ) ×ˢ Set.Ici (y : ℝ))

lemma aux_rank_addition_factor (p x y : unitInterval)
    (h : 0 < 1 - (p : ℝ) * (x : ℝ) * (y : ℝ)) :
    ProbabilityTheory.cond (aux_edgeLaw p) (aux_nonBlockingEdge (some x) (some y))
      (aux_rankAddition x y) =
      ENNReal.ofReal ((p : ℝ) * x * (1-y) / (1-(p : ℝ)*x*y)) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let E := aux_nonBlockingEdge (some x) (some y)
  let R := aux_rankAddition x y
  have hE : MeasurableSet E := ((measurableSet_singleton _).prod
    (measurableSet_Iio.prod measurableSet_Iio)).compl
  have hsub : R ⊆ E := by
    intro z hz hbad
    exact (not_lt_of_ge (show (y : ℝ) ≤ z.2.2 from hz.2.2)) (show z.2.2 < (y : ℝ) from hbad.2.2)
  have hmass := aux_nonblockingEdge_mass p (some x) (some y)
  change ProbabilityTheory.cond (aux_edgeLaw p) E R = _
  rw [ProbabilityTheory.cond_apply hE, Set.inter_eq_right.mpr hsub, hmass]
  have hx : aux_unitScore (Set.Iio (x : ℝ)) = ENNReal.ofReal (x : ℝ) :=
    aux_score_acceptable_mass (some x)
  have hy : aux_unitScore (Set.Ici (y : ℝ)) = ENNReal.ofReal (1-(y : ℝ)) := by
    rw [aux_unitScore, Measure.restrict_apply measurableSet_Ici,
      show Set.Ici (y : ℝ) ∩ Set.Icc 0 1 = Set.Icc (y : ℝ) 1 by
        ext x
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, y.2.1.trans h.1, h.2⟩⟩,
      Real.volume_Icc]
  have hp : (ProbabilityTheory.bernoulliMeasure true false p) {true} = ENNReal.ofReal (p : ℝ) := by
    simp [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal_of_nonneg p.2.1]; rfl
  change _ * aux_edgeLaw p (aux_rankAddition x y) = _
  rw [aux_rankAddition, aux_edgeLaw, Measure.prod_prod, Measure.prod_prod, hx, hy, hp]
  change (ENNReal.ofReal (1-(p : ℝ)*x*y))⁻¹ *
    (ENNReal.ofReal (p : ℝ) * (ENNReal.ofReal (x : ℝ) * ENNReal.ofReal (1-(y : ℝ)))) = _
  rw [← mul_assoc (ENNReal.ofReal (p : ℝ)), ← ENNReal.ofReal_mul p.2.1,
    ← ENNReal.ofReal_mul (mul_nonneg p.2.1 x.2.1), mul_comm, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos h]

lemma aux_rank_fraction_bounds (p x y : unitInterval)
    (h : 0 < 1 - (p : ℝ) * (x : ℝ) * (y : ℝ)) :
    (p : ℝ)*x*(1-y) ≤ (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ∧
     (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ≤ (p : ℝ)*x := by
  have ha : 0 ≤ (p : ℝ)*x := mul_nonneg p.2.1 x.2.1
  have ha₁ : (p : ℝ)*x ≤ 1 := (mul_le_of_le_one_right p.2.1 x.2.2).trans p.2.2
  have hb : 0 ≤ (1-(y : ℝ)) := sub_nonneg.mpr y.2.2
  refine ⟨(le_div_iff₀ h).mpr ?_, (div_le_iff₀ h).mpr ?_⟩
  · have hr : 1-(p : ℝ)*x*y ≤ 1 := by nlinarith [mul_nonneg ha y.2.1]
    exact mul_le_of_le_one_right (mul_nonneg ha hb) hr
  · have hr : 1-(y : ℝ) ≤ 1-(p : ℝ)*x*y := by nlinarith [mul_le_mul_of_nonneg_right ha₁ y.2.1]
    exact mul_le_mul_of_nonneg_left hr ha

lemma aux_rank_conditional (m : ℕ) (p : unitInterval) (x y : Fin m → unitInterval)
    (hone : ∀ i j : Fin m, i ≠ j → 0 < 1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ)) :
    let X := ∑ i, (x i : ℝ)
    let Y := ∑ j, (y j : ℝ)
    let μ := ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      (p : ℝ) * (x i : ℝ) * (1 - (y j : ℝ)) / (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ))
    (p : ℝ)*m*X-(p : ℝ)*X-(p : ℝ)*X*Y ≤ μ ∧ μ ≤ (p : ℝ)*m*X := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have he (i : Fin m) :
        (∑ j ∈ Finset.univ.erase i, (p : ℝ)*(x i : ℝ)*(1-(y j : ℝ))) =
          (p : ℝ)*(x i : ℝ)*((m : ℝ) - ∑ j : Fin m, (y j : ℝ)) -
            (p : ℝ)*(x i : ℝ)*(1-(y i : ℝ)) := by
      have hsum : (∑ _ : Fin m, (1 : ℝ)) = m := by simp
      rw [← hsum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))
    have hlow (i : Fin m) : (p : ℝ)*(x i : ℝ)*
        ((m : ℝ) - ∑ j : Fin m, (y j : ℝ) - 1) ≤
        ∑ j ∈ Finset.univ.erase i, (p : ℝ)*(x i : ℝ)*(1-(y j : ℝ)) := by
      rw [he]
      nlinarith [mul_nonneg (mul_nonneg p.2.1 (x i).2.1) (y i).2.1]
    calc
      _ = ∑ i : Fin m, (p : ℝ)*(x i : ℝ)*((m : ℝ) - ∑ j : Fin m, (y j : ℝ) - 1) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hlow i).trans <|
        Finset.sum_le_sum fun j hj => (aux_rank_fraction_bounds p (x i) (y j)
          (hone i j (Finset.ne_of_mem_erase hj).symm)).1
  · calc
      _ ≤ ∑ i : Fin m, ∑ _ ∈ Finset.univ.erase i, (p : ℝ)*(x i : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
          (aux_rank_fraction_bounds p (x i) (y j) (hone i j (Finset.ne_of_mem_erase hj).symm)).2
      _ ≤ ∑ i : Fin m, ∑ _ : Fin m, (p : ℝ)*(x i : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => mul_nonneg p.2.1 (x i).2.1)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

lemma aux_rank_additions_indep {ι : Type*} [Fintype ι]
    (p : unitInterval) (x y : ι → unitInterval)
    (hpos : ∀ e, 0 < 1- (p : ℝ)*(x e : ℝ)*(y e : ℝ)) :
    let E := fun e => aux_nonBlockingEdge (some (x e)) (some (y e))
    let μ := ProbabilityTheory.cond (Measure.pi (fun _ : ι => aux_edgeLaw p)) (Set.univ.pi E)
    let R := fun e (w : ι → Bool × ℝ × ℝ) => w e ∈ aux_rankAddition (x e) (y e)
    ProbabilityTheory.iIndepFun R μ ∧
      ∀ e, μ {w | R e w} =
        ENNReal.ofReal ((p : ℝ)*(x e : ℝ)*(1-(y e : ℝ))/(1-(p : ℝ)*(x e : ℝ)*(y e : ℝ))) := by
  classical
  let E := fun e => aux_nonBlockingEdge (some (x e)) (some (y e))
  let ν (e : ι) := ProbabilityTheory.cond (aux_edgeLaw p) (E e)
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  have (e : ι) : IsProbabilityMeasure (ν e) := by
    apply ProbabilityTheory.cond_isProbabilityMeasure
    simp only [E, aux_nonblockingEdge_mass]
    exact (ENNReal.ofReal_pos.mpr (hpos e)).ne'
  have hE (e : ι) : MeasurableSet (E e) := ((measurableSet_singleton _).prod
    (measurableSet_Iio.prod measurableSet_Iio)).compl
  have hR (e : ι) : MeasurableSet (aux_rankAddition (x e) (y e)) :=
    (measurableSet_singleton _).prod (measurableSet_Iio.prod measurableSet_Ici)
  dsimp only
  change ProbabilityTheory.iIndepFun _ (ProbabilityTheory.cond _ (Set.univ.pi E)) ∧ _
  rw [aux_restrict_product _ E hE]
  have hm (e : ι) : Measurable (fun w : Bool × ℝ × ℝ => w ∈ aux_rankAddition (x e) (y e)) := by
    apply measurable_to_prop
    rw [Set.preimage_singleton_true, show {w | w ∈ aux_rankAddition (x e) (y e)} =
      aux_rankAddition (x e) (y e) by ext w; rfl]
    exact hR e
  refine ⟨ProbabilityTheory.iIndepFun_pi fun e => (hm e).aemeasurable, ?_⟩
  intro e
  change (Measure.pi ν) (Function.eval e ⁻¹' aux_rankAddition (x e) (y e)) = _
  rw [(measurePreserving_eval ν e).measure_preimage (hR e).nullMeasurableSet]
  exact aux_rank_addition_factor p (x e) (y e) (hpos e)

noncomputable def aux_bfsLaw {ι : Type*} [Fintype ι] (p : unitInterval) :
    Measure (ι → Bool) :=
  Measure.pi fun _ => ProbabilityTheory.bernoulliMeasure true false p

def aux_bfsEdgesPresent {ι : Type*} (s : Finset ι) : Set (ι → Bool) :=
  {x | ∀ e ∈ s, x e = true}

lemma aux_bfs_edges_present_measurable {ι : Type*} (s : Finset ι) :
    MeasurableSet (aux_bfsEdgesPresent s) := by
  rw [show aux_bfsEdgesPresent s = ⋂ e ∈ s, (fun x : ι → Bool => x e) ⁻¹' {true} by
    ext x; simp [aux_bfsEdgesPresent]]
  exact MeasurableSet.biInter s.finite_toSet.countable fun e _ =>
    measurable_pi_apply e (measurableSet_singleton _)

lemma aux_bfs_edges_present_mass {ι : Type*} [Fintype ι] (p : unitInterval) (s : Finset ι) :
    aux_bfsLaw p (aux_bfsEdgesPresent s) = ENNReal.ofReal (p : ℝ) ^ s.card := by
  classical
  rw [show aux_bfsEdgesPresent s = Set.univ.pi (fun e => if e ∈ s then {true} else Set.univ) by
    ext x; simp only [aux_bfsEdgesPresent, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_const]; constructor
    · intro hx e
      by_cases he : e ∈ s <;> simp [he, hx]
    · intro hx e he
      simpa [he] using hx e]
  unfold aux_bfsLaw
  rw [Measure.pi_pi]
  calc
    _ = ∏ e, if e ∈ s then ENNReal.ofReal (p : ℝ) else 1 := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ s
      · simp [he, ENNReal.ofReal,
          unitInterval.toNNReal, Real.toNNReal_of_nonneg p.2.1]; rfl
      · simp [he]
    _ = _ := by rw [Finset.prod_ite_mem_eq]; simp

noncomputable def aux_bfsRootLaw {ι : Type*} [Fintype ι] (p : unitInterval) (root : ι) :
    Measure (ι → Bool) :=
  ProbabilityTheory.cond (aux_bfsLaw p) (aux_bfsEdgesPresent {root})

lemma aux_bfs_root_edges_present_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (root : ι) (s : Finset ι) (hs : root ∉ s) :
    aux_bfsRootLaw p root (aux_bfsEdgesPresent s) =
      ENNReal.ofReal (p : ℝ) ^ s.card := by
  have hi : aux_bfsEdgesPresent {root} ∩ aux_bfsEdgesPresent s =
      aux_bfsEdgesPresent (insert root s) := by
    ext x; simp [aux_bfsEdgesPresent]
  rw [aux_bfsRootLaw, ProbabilityTheory.cond_apply (aux_bfs_edges_present_measurable _), hi,
    aux_bfs_edges_present_mass, aux_bfs_edges_present_mass, Finset.card_singleton,
    Finset.card_insert_of_notMem hs, pow_one, pow_succ', ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, one_mul]

lemma aux_bfs_root_probability {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp : 0 < (p : ℝ)) (root : ι) : IsProbabilityMeasure (aux_bfsRootLaw p root) := by
  have : IsProbabilityMeasure (aux_bfsLaw p : Measure (ι → Bool)) := by
    unfold aux_bfsLaw; infer_instance
  apply ProbabilityTheory.cond_isProbabilityMeasure
  rw [aux_bfs_edges_present_mass, Finset.card_singleton, pow_one]
  exact (ENNReal.ofReal_pos.mpr hp).ne'

/-- The expected number of present simple paths from either of two fixed roots. The
encoding at depth j has one label from Fin n per successive vertex. -/
lemma aux_bfs_path_expectation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n j : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ)) (root : ι)
    (P : Finset (Bool × (Fin j → Fin n))) (edges : (Bool × (Fin j → Fin n)) → Finset ι)
    (hlen : ∀ a ∈ P, (edges a).card = j) (hroot : ∀ a ∈ P, root ∉ edges a) :
    (∫⁻ x, ∑ a ∈ P, (aux_bfsEdgesPresent (edges a)).indicator (1 : (ι → Bool) → ENNReal) x
      ∂aux_bfsRootLaw p root) ≤ 2 * ((n : ENNReal) * ENNReal.ofReal (p : ℝ)) ^ j := by
  classical
  rw [(aux_count_first_moment (aux_bfsRootLaw p root) P
    (fun a => aux_bfsEdgesPresent (edges a)) (fun a _ => aux_bfs_edges_present_measurable _)).1]
  calc
    _ = ∑ _a ∈ P, ENNReal.ofReal (p : ℝ) ^ j :=
      Finset.sum_congr rfl fun a ha => by rw [aux_bfs_root_edges_present_mass p hp root _ (hroot a ha), hlen a ha]
    _ ≤ ∑ _a : Bool × (Fin j → Fin n), ENNReal.ofReal (p : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by simp [mul_pow, mul_assoc]

/-- A radius bound obtained by assigning a present simple path to each discovered vertex. -/
lemma aux_bfs_vertex_cap {ι V : Type*} [Fintype ι] [DecidableEq ι]
    {n k K : ℕ} (hK : 0 < K) (p : unitInterval) (hp : 0 < (p : ℝ)) (root : ι)
    (P : (j : ℕ) → Finset (Bool × (Fin j → Fin n)))
    (edges : (j : ℕ) → (Bool × (Fin j → Fin n)) → Finset ι)
    (ball : (ι → Bool) → Finset V)
    (hlen : ∀ j a, a ∈ P j → (edges j a).card = j)
    (hroot : ∀ j a, a ∈ P j → root ∉ edges j a)
    (hball : ∀ x, ((ball x).card : ENNReal) ≤
      ∑ j ∈ Finset.range (k+1), ∑ a ∈ P j,
        (aux_bfsEdgesPresent (edges j a)).indicator (1 : (ι → Bool) → ENNReal) x) :
    aux_bfsRootLaw p root {x | K < (ball x).card} ≤
      (2 * ∑ j ∈ Finset.range (k+1), ((n : ENNReal) * ENNReal.ofReal (p : ℝ)) ^ j) / K := by
  classical
  let f (x : ι → Bool) := ∑ j ∈ Finset.range (k+1), ∑ a ∈ P j,
    (aux_bfsEdgesPresent (edges j a)).indicator (1 : (ι → Bool) → ENNReal) x
  have hf : Measurable f := by
    apply Finset.measurable_sum
    intro j _
    apply Finset.measurable_sum
    intro a _
    exact measurable_const.indicator (aux_bfs_edges_present_measurable _)
  calc
    _ ≤ aux_bfsRootLaw p root {x | (K : ENNReal) ≤ f x} :=
      measure_mono fun x hx => (Nat.cast_le.mpr (Nat.le_of_lt hx)).trans (hball x)
    _ ≤ (∫⁻ x, f x ∂aux_bfsRootLaw p root) / K :=
      meas_ge_le_lintegral_div hf.aemeasurable (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)
    _ ≤ _ := by
      gcongr
      dsimp only [f]
      rw [lintegral_finsetSum]
      · rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => aux_bfs_path_expectation p hp root (P j) (edges j)
          (hlen j) (hroot j)
      · exact fun j _ => Finset.measurable_sum _ fun a _ =>
          measurable_const.indicator (aux_bfs_edges_present_measurable _)

lemma aux_bfs_history_measurable {ι : Type*} (policy : List (ι × Bool) → Option ι)
    (h : List (ι × Bool)) : MeasurableSet (aux_revealHistory policy h) := by
  classical
  by_cases hlegal : ∀ k (hk : k < h.length), policy (h.take k) = some (h[k].1)
  · rw [show aux_revealHistory policy h = ⋂ e ∈ h.toFinset, (fun x : ι → Bool => x e.1) ⁻¹' {e.2} by
      ext x
      simp [aux_revealHistory]
      exact fun _ => hlegal]
    exact MeasurableSet.biInter h.toFinset.finite_toSet.countable fun e _ =>
      measurable_pi_apply e.1 (measurableSet_singleton _)
  · simp [aux_revealHistory, hlegal]

lemma aux_bfs_cond_history {ι : Type*} [Fintype ι] (p : unitInterval) (root : ι)
    (policy : List (ι × Bool) → Option ι) (h : List (ι × Bool)) (hroot : (root, true) ∈ h) :
    ProbabilityTheory.cond (aux_bfsRootLaw p root) (aux_revealHistory policy h) =
      ProbabilityTheory.cond (aux_bfsLaw p) (aux_revealHistory policy h) := by
  have hsub : aux_revealHistory policy h ⊆ aux_bfsEdgesPresent {root} := by
    intro x hx
    simpa [aux_bfsEdgesPresent] using hx.2 _ hroot
  have : IsProbabilityMeasure (aux_bfsLaw p : Measure (ι → Bool)) := by
    unfold aux_bfsLaw; infer_instance
  rw [aux_bfsRootLaw, ProbabilityTheory.cond_cond_eq_cond_inter
    (aux_bfs_edges_present_measurable _) (aux_bfs_history_measurable _ _) _,
    Set.inter_eq_right.mpr hsub]

lemma aux_bfs_history_fresh {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (root e : ι) (policy : List (ι × Bool) → Option ι)
    (h : List (ι × Bool)) (hroot : (root, true) ∈ h) (he : e ∉ h.map Prod.fst) :
    aux_bfsRootLaw p root (aux_revealHistory policy h ∩ aux_bfsEdgesPresent {e}) =
      aux_bfsRootLaw p root (aux_revealHistory policy h) * ENNReal.ofReal (p : ℝ) := by
  classical
  let H := aux_revealHistory policy h
  let μ := aux_bfsRootLaw p root
  by_cases h0 : μ H = 0
  · change μ (H ∩ _) = μ H * _
    rw [h0, zero_mul]
    exact measure_mono_null Set.inter_subset_left h0
  · have hu : aux_bfsLaw p H ≠ 0 := by
      intro hz
      apply h0
      unfold μ aux_bfsRootLaw
      rw [ ProbabilityTheory.cond_apply (aux_bfs_edges_present_measurable _)]
      rw [measure_mono_null Set.inter_subset_right hz, mul_zero]
    have hμ : IsProbabilityMeasure (aux_bfsLaw p : Measure (ι → Bool)) := by
      unfold aux_bfsLaw; infer_instance
    have : IsProbabilityMeasure μ := aux_bfs_root_probability p hp root
    have hfin : μ H ≠ ⊤ := measure_ne_top _ _
    have hmap := aux_adaptive_fresh (fun _ : ι => ProbabilityTheory.bernoulliMeasure true false p)
      policy h hu
    let E : Set ({i // i ∉ h.map Prod.fst} → Bool) := aux_bfsEdgesPresent {⟨e, he⟩}
    have hE : MeasurableSet E := aux_bfs_edges_present_measurable _
    have hg : Measurable (fun x : ι → Bool => fun i : {i // i ∉ h.map Prod.fst} => x i.val) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have hprob := congrArg (fun ν : Measure ({i // i ∉ h.map Prod.fst} → Bool) => ν E) hmap
    rw [Measure.map_apply hg hE] at hprob
    rw [show (fun (x : ι → Bool) (i : {i // i ∉ h.map Prod.fst}) => x i.val) ⁻¹' E =
        aux_bfsEdgesPresent {e} by ext x; simp [E, aux_bfsEdgesPresent]] at hprob
    change ProbabilityTheory.cond (aux_bfsLaw p) H (aux_bfsEdgesPresent {e}) =
      aux_bfsLaw p E at hprob
    rw [aux_bfs_edges_present_mass, Finset.card_singleton, pow_one, ← aux_bfs_cond_history p root policy h hroot] at hprob
    rw [← ProbabilityTheory.cond_mul_eq_inter' (aux_bfs_history_measurable policy h) hfin,
      hprob, mul_comm]

/-- A finite partition by the histories before collision testing gives a total collision bound. -/
lemma aux_bfs_collision_cap {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (root : ι) (K : ℕ)
    (T : Finset τ) (policy : List (ι × Bool) → Option ι)
    (H : τ → List (ι × Bool)) (test : τ → Finset ι)
    (hroot : ∀ t ∈ T, (root, true) ∈ H t)
    (hdis : (↑T : Set τ).PairwiseDisjoint fun t => aux_revealHistory policy (H t))
    (hfresh : ∀ t ∈ T, ∀ e ∈ test t, e ∉ (H t).map Prod.fst)
    (hK : ∀ t ∈ T, (test t).card ≤ K^2) :
    aux_bfsRootLaw p root (⋃ t ∈ T, ⋃ e ∈ test t,
      aux_revealHistory policy (H t) ∩ aux_bfsEdgesPresent {e}) ≤
      (K : ENNReal)^2 * ENNReal.ofReal (p : ℝ) := by
  classical
  let μ := aux_bfsRootLaw p root
  let A (t : τ) := aux_revealHistory policy (H t)
  have : IsProbabilityMeasure μ := aux_bfs_root_probability p hp root
  calc
    _ ≤ ∑ t ∈ T, ∑ e ∈ test t, μ (A t ∩ aux_bfsEdgesPresent {e}) :=
      (measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun t _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ t ∈ T, ((K : ENNReal)^2 * ENNReal.ofReal (p : ℝ)) * μ (A t) := by
      apply Finset.sum_le_sum
      intro t ht
      calc
        _ = ∑ _e ∈ test t, μ (A t) * ENNReal.ofReal (p : ℝ) := by
          exact Finset.sum_congr rfl fun e he =>
            aux_bfs_history_fresh p hp root e policy (H t) (hroot t ht) (hfresh t ht e he)
        _ = (test t).card * (ENNReal.ofReal (p : ℝ) * μ (A t)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm (μ (A t))]
        _ ≤ _ := by rw [mul_assoc]; gcongr; exact_mod_cast hK t ht
    _ = ((K : ENNReal)^2 * ENNReal.ofReal (p : ℝ)) * μ (⋃ t ∈ T, A t) := by
      rw [measure_biUnion_finset hdis (fun _ _ => aux_bfs_history_measurable _ _), Finset.mul_sum]
    _ ≤ _ := mul_le_of_le_one_right' prob_le_one

def aux_bfsPathLabel {n j : ℕ} (root : Fin n × Fin n) (a : Bool × (Fin j → Fin n))
    (s : Fin (j+1)) : Fin n :=
  if h : s.val = 0 then (if a.1 then root.1 else root.2) else a.2 ⟨s.val - 1, by omega⟩

def aux_bfsPathMan (side : Bool) (k : ℕ) : Bool :=
  if k % 2 = 0 then side else !side

def aux_bfsPathEdge {n j : ℕ} (root : Fin n × Fin n) (a : Bool × (Fin j → Fin n))
    (s : Fin j) : Fin n × Fin n :=
  if aux_bfsPathMan a.1 s.val then (aux_bfsPathLabel root a s.castSucc, a.2 s)
  else (a.2 s, aux_bfsPathLabel root a s.castSucc)

def aux_bfsPathEnd {n j : ℕ} (root : Fin n × Fin n) (a : Bool × (Fin j → Fin n)) :
    Fin n ⊕ Fin n :=
  if aux_bfsPathMan a.1 j then Sum.inl (aux_bfsPathLabel root a (Fin.last j))
  else Sum.inr (aux_bfsPathLabel root a (Fin.last j))

def aux_bfsPathEdges {n j : ℕ} (root : Fin n × Fin n) (a : Bool × (Fin j → Fin n)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.image (aux_bfsPathEdge root a)

def aux_bfsPaths {n : ℕ} (root : Fin n × Fin n) (j : ℕ) :
    Finset (Bool × (Fin j → Fin n)) :=
  Finset.univ.filter fun a => (aux_bfsPathEdges root a).card = j ∧ root ∉ aux_bfsPathEdges root a

noncomputable def aux_bfsBall {n : ℕ} (root : Fin n × Fin n) (k : ℕ) (x : (Fin n × Fin n) → Bool) :
    Finset (Fin n ⊕ Fin n) := by
  classical
  exact (Finset.range (k+1)).biUnion fun j =>
    ((aux_bfsPaths root j).filter fun a => x ∈ aux_bfsEdgesPresent (aux_bfsPathEdges root a)).image
      (aux_bfsPathEnd root)

lemma aux_bfs_ball_card_le {n : ℕ} (root : Fin n × Fin n)
    (k : ℕ) (x : (Fin n × Fin n) → Bool) :
    ((aux_bfsBall root k x).card : ENNReal) ≤
      ∑ j ∈ Finset.range (k+1), ∑ a ∈ aux_bfsPaths root j,
        (aux_bfsEdgesPresent (aux_bfsPathEdges root a)).indicator
          (1 : ((Fin n × Fin n) → Bool) → ENNReal) x := by
  classical
  unfold aux_bfsBall
  have h := Finset.card_biUnion_le (s := Finset.range (k+1)) (t := fun j =>
      ((aux_bfsPaths root j).filter fun a => x ∈ aux_bfsEdgesPresent (aux_bfsPathEdges root a)).image
        (aux_bfsPathEnd root))
  apply (Nat.cast_le.mpr h).trans
  simp only [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  have hcard := Finset.card_image_le (f := aux_bfsPathEnd root (j := j)) (s :=
    (aux_bfsPaths root j).filter fun a => x ∈ aux_bfsEdgesPresent (aux_bfsPathEdges root a))
  apply (Nat.cast_le.mpr hcard).trans
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : x ∈ aux_bfsEdgesPresent (aux_bfsPathEdges root a) <;> simp [ha]

lemma aux_bfs_cap_bounds {n k K : ℕ} (hK : 0 < K)
    (p : unitInterval) (hp : 0 < (p : ℝ)) (root : Fin n × Fin n)
    (C : ENNReal) (hC : (n : ENNReal) * ENNReal.ofReal (p : ℝ) ≤ C) :
    aux_bfsRootLaw p root {x | K < (aux_bfsBall root k x).card} ≤
      (2 * ∑ j ∈ Finset.range (k+1), C ^ j) / K := by
  apply (aux_bfs_vertex_cap hK p hp root (aux_bfsPaths root)
    (fun _ => aux_bfsPathEdges root) (aux_bfsBall root k) ?_ ?_ (aux_bfs_ball_card_le root k)).trans
  · gcongr
  · intro j a ha
    exact (Finset.mem_filter.mp ha).2.1
  · intro j a ha
    exact (Finset.mem_filter.mp ha).2.2

lemma aux_bfs_mem_ball {n k : ℕ} {root : Fin n × Fin n}
    {x : (Fin n × Fin n) → Bool} {v : Fin n ⊕ Fin n} :
    v ∈ aux_bfsBall root k x ↔
      ∃ j ≤ k, ∃ a : Bool × (Fin j → Fin n),
        Function.Injective (aux_bfsPathEdge root a) ∧
        root ∉ aux_bfsPathEdges root a ∧
        (∀ i, x (aux_bfsPathEdge root a i) = true) ∧
        aux_bfsPathEnd root a = v := by
  classical
  simp only [aux_bfsBall, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_filter, aux_bfsPaths, Finset.mem_univ, true_and, Nat.lt_succ_iff]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  apply exists_congr
  intro a
  have hcard : (aux_bfsPathEdges root a).card = j ↔
      Function.Injective (aux_bfsPathEdge root a) := by
    simpa [aux_bfsPathEdges, Set.injOn_univ] using
      (Finset.card_image_iff (s := Finset.univ) (f := aux_bfsPathEdge root a))
  have hedges : x ∈ aux_bfsEdgesPresent (aux_bfsPathEdges root a) ↔
      ∀ i, x (aux_bfsPathEdge root a i) = true := by
    simp [aux_bfsEdgesPresent, aux_bfsPathEdges]
  simp [hcard, hedges, and_assoc]

lemma aux_bfs_mem_ball_monotone {n : ℕ} (root : Fin n × Fin n) (x : (Fin n × Fin n) → Bool)
    {k l : ℕ} (hkl : k ≤ l) : aux_bfsBall root k x ⊆ aux_bfsBall root l x := by
  intro v hv
  obtain ⟨j, hj, a, ha⟩ := aux_bfs_mem_ball.mp hv
  exact aux_bfs_mem_ball.mpr ⟨j, hj.trans hkl, a, ha⟩

lemma aux_bfs_history_common_prefix {ι α : Type*} {x : ι → α}
    {policy : List (ι × α) → Option ι} {h g : List (ι × α)}
    (hh : x ∈ aux_revealHistory policy h) (hg : x ∈ aux_revealHistory policy g)
    (k : ℕ) (hkh : k ≤ h.length) (hkg : k ≤ g.length) :
    h.take k = g.take k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : k < h.length := hkh
    have h₂ : k < g.length := hkg
    have ht := ih (Nat.le_of_lt h₁) (Nat.le_of_lt h₂)
    have he : (h[k]'h₁).1 = (g[k]'h₂).1 :=
      Option.some.inj ((hh.1 k h₁).symm.trans (ht.symm ▸ hg.1 k h₂))
    have hv : (h[k]'h₁).2 = (g[k]'h₂).2 := by
      rw [← hh.2 _ (List.getElem_mem h₁), ← hg.2 _ (List.getElem_mem h₂), he]
    rw [List.take_succ_eq_append_getElem h₁, List.take_succ_eq_append_getElem h₂, ht,
      Prod.ext he hv]

lemma aux_bfs_terminal_histories_disjoint {ι α : Type*}
    (policy : List (ι × α) → Option ι) (T : Finset (List (ι × α)))
    (hstop : ∀ h ∈ T, policy h = none) :
    (↑T : Set (List (ι × α))).PairwiseDisjoint (aux_revealHistory policy) := by
  intro h hh g hg hne
  have hfinish {a b : List (ι × α)} {x : ι → α}
      (ha : x ∈ aux_revealHistory policy a) (hb : x ∈ aux_revealHistory policy b)
      (hstop : policy a = none) (hlen : a.length ≤ b.length) : a = b := by
    have ht : a = b.take a.length := by
      simpa using aux_bfs_history_common_prefix ha hb a.length le_rfl hlen
    rcases hlen.eq_or_lt with he | hl
    · simpa [he] using ht
    · have hf : (none : Option ι) = some (b[a.length]'hl).1 :=
        hstop.symm.trans ((congrArg policy ht).trans (hb.1 _ hl))
      simp at hf
  change Disjoint (aux_revealHistory policy h) (aux_revealHistory policy g)
  rw [Set.disjoint_left]
  intro x hx hy
  rcases le_total h.length g.length with hle | hle
  · exact hne (hfinish hx hy (hstop _ hh) hle)
  · exact hne (hfinish hy hx (hstop _ hg) hle).symm

def aux_bfsCollisionTests {n : ℕ} (men women : Finset (Fin n))
    (h : List ((Fin n × Fin n) × Bool)) : Finset (Fin n × Fin n) :=
  (men ×ˢ women).filter fun e => e ∉ h.map Prod.fst

lemma aux_bfs_collision_tests_card {n K : ℕ} {men women : Finset (Fin n)}
    (hm : men.card ≤ K) (hw : women.card ≤ K) (h : List ((Fin n × Fin n) × Bool)) :
    (aux_bfsCollisionTests men women h).card ≤ K ^ 2 := by
  have hcard := Finset.card_filter_le (men ×ˢ women) (fun e => e ∉ h.map Prod.fst)
  rw [Finset.card_product] at hcard
  exact hcard.trans (by simpa [pow_two] using Nat.mul_le_mul hm hw)

lemma aux_bfs_terminal_collision_cap {n : ℕ}
    (p : unitInterval) (hp : 0 < (p : ℝ)) (root : Fin n × Fin n) (K : ℕ)
    (T : Finset (List ((Fin n × Fin n) × Bool)))
    (policy : List ((Fin n × Fin n) × Bool) → Option (Fin n × Fin n))
    (men women : List ((Fin n × Fin n) × Bool) → Finset (Fin n))
    (hroot : ∀ h ∈ T, (root, true) ∈ h)
    (hstop : ∀ h ∈ T, policy h = none)
    (hK : ∀ h ∈ T, (men h).card + (women h).card ≤ K) :
    aux_bfsRootLaw p root (⋃ h ∈ T, ⋃ e ∈ aux_bfsCollisionTests (men h) (women h) h,
      aux_revealHistory policy h ∩ aux_bfsEdgesPresent {e}) ≤
      (K : ENNReal)^2 * ENNReal.ofReal (p : ℝ) := by
  refine aux_bfs_collision_cap p hp root K T policy id
    (fun h => aux_bfsCollisionTests (men h) (women h) h) hroot
    (aux_bfs_terminal_histories_disjoint policy T hstop)
    (fun h _ e he => (Finset.mem_filter.mp he).2) ?_
  intro h hh
  have hsum := hK h hh
  exact aux_bfs_collision_tests_card (by omega) (by omega) h

lemma aux_bfs_ball_zero {n : ℕ} (root : Fin n × Fin n) (x : (Fin n × Fin n) → Bool) :
    aux_bfsBall root 0 x = {Sum.inl root.1, Sum.inr root.2} := by
  classical
  ext v
  rw [aux_bfs_mem_ball]
  constructor
  · rintro ⟨j, hj, ⟨b, labels⟩, _, _, _, rfl⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    cases b <;> simp [aux_bfsPathEnd, aux_bfsPathMan, aux_bfsPathLabel]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    intro hv
    obtain rfl | rfl := hv
    · refine ⟨0, le_rfl, ⟨true, Fin.elim0⟩,
        fun i => i.elim0, ?_, fun i => i.elim0, ?_⟩
      · simp [aux_bfsPathEdges]
      · simp [aux_bfsPathEnd, aux_bfsPathMan, aux_bfsPathLabel]
    · refine ⟨0, le_rfl, ⟨false, Fin.elim0⟩,
        fun i => i.elim0, ?_, fun i => i.elim0, ?_⟩
      · simp [aux_bfsPathEdges]
      · simp [aux_bfsPathEnd, aux_bfsPathMan, aux_bfsPathLabel]

lemma aux_bfs_ball_roots {n : ℕ} (root : Fin n × Fin n) (k : ℕ) (x : (Fin n × Fin n) → Bool) :
    {Sum.inl root.1, Sum.inr root.2} ⊆ aux_bfsBall root k x := by
  rw [← aux_bfs_ball_zero root x]
  exact aux_bfs_mem_ball_monotone root x (Nat.zero_le _)

/-- Potential vertices are indexed by finite lists of child indices. -/
noncomputable def aux_poissonOffspringLaw (c : NNReal) : Measure (List ℕ → ℕ) :=
  Measure.infinitePi fun _ => ProbabilityTheory.poissonMeasure c

/-- The vertices in generation j of the ordered tree determined by the offspring counts. -/
def aux_poissonGeneration (N : List ℕ → ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | j + 1 => (Finset.range (N [])).biUnion fun i =>
      (aux_poissonGeneration (fun s => N (i :: s)) j).map ⟨List.cons i, by simp [Function.Injective]⟩

lemma aux_poisson_generation_mem {N : List ℕ → ℕ} {i j : ℕ} {s : List ℕ} :
    i :: s ∈ aux_poissonGeneration N (j+1) ↔
      i < N [] ∧ s ∈ aux_poissonGeneration (fun t => N (i :: t)) j := by
  simp [aux_poissonGeneration, Finset.mem_biUnion]

lemma aux_poisson_generation_length {N : List ℕ → ℕ} {j : ℕ} {s : List ℕ}
    (hs : s ∈ aux_poissonGeneration N j) : s.length = j := by
  induction j generalizing N s with
  | zero => simpa [aux_poissonGeneration] using hs
  | succ j ih =>
    cases s with
    | nil => simp [aux_poissonGeneration, Finset.mem_biUnion] at hs
    | cons i s => simpa using ih (aux_poisson_generation_mem.mp hs).2

lemma aux_poisson_generation_measurable (j : ℕ) (s : List ℕ) :
    MeasurableSet {N : List ℕ → ℕ | s ∈ aux_poissonGeneration N j} := by
  induction j generalizing s with
  | zero =>
    by_cases h : s = [] <;> simp [aux_poissonGeneration, h]
  | succ j ih =>
    cases s with
    | nil => simp [aux_poissonGeneration, Finset.mem_biUnion]
    | cons i s =>
      simp only [aux_poisson_generation_mem, Set.ofPred_and]
      have hm : Measurable (fun (N : List ℕ → ℕ) t => N (i :: t)) :=
        measurable_pi_iff.mpr fun t => measurable_pi_apply (i :: t)
      exact (measurable_pi_apply [] (measurableSet_Ioi (a := i))).inter (hm (ih s))

lemma aux_poisson_generation_card (N : List ℕ → ℕ) (j : ℕ) :
    (aux_poissonGeneration N (j+1)).card =
      ∑ i ∈ Finset.range (N []), (aux_poissonGeneration (fun s => N (i :: s)) j).card := by
  classical
  rw [aux_poissonGeneration, Finset.card_biUnion]
  · simp
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro s ha hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hb
    exact hab (List.cons.inj hy).1.symm

lemma aux_infinite_pi_sum {ι κ A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => A))
      (Measure.infinitePi fun _ : ι ⊕ κ => μ)
      ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : κ => μ)) := by
  classical
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => A)
  refine ⟨e.measurable, ?_⟩
  apply (MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq e).2
  symm
  apply Measure.eq_infinitePi
  intro s t ht
  have hpre : e.symm ⁻¹' Set.pi (↑s) t =
      Set.pi (↑s.toLeft) (fun i => t (.inl i)) ×ˢ Set.pi (↑s.toRight) (fun i => t (.inr i)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe,
      Finset.mem_toLeft, Finset.mem_toRight]
    constructor
    · intro h
      exact ⟨fun i hi => h _ hi, fun i hi => h _ hi⟩
    · rintro ⟨h, g⟩ (i | i) hi
      · exact h i hi
      · exact g i hi
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.finite_toSet.countable (fun i _ => ht i)), hpre,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ => ht _),
    Measure.infinitePi_pi _ (fun _ _ => ht _)]
  conv_rhs => rw [← s.toLeft_disjSum_toRight, Finset.prod_disjSum]

lemma aux_poisson_offspring_marginal (c : NNReal) (v : List ℕ) :
    MeasurePreserving (fun N : List ℕ → ℕ => N v)
      (aux_poissonOffspringLaw c) (ProbabilityTheory.poissonMeasure c) :=
  measurePreserving_eval_infinitePi _ v

lemma aux_poisson_root_subtree (c : NNReal) (i : ℕ) :
    MeasurePreserving (fun N : List ℕ → ℕ => (N [], fun s => N (i :: s)))
      (aux_poissonOffspringLaw c)
      ((ProbabilityTheory.poissonMeasure c).prod (aux_poissonOffspringLaw c)) := by
  let f : Unit ⊕ List ℕ → List ℕ := Sum.elim (fun _ => []) (List.cons i)
  have hf : Function.Injective f := by
    rintro (_ | s) (_ | t) h <;> simp_all [f]
  let μ := ProbabilityTheory.poissonMeasure c
  have hpre : MeasurePreserving (fun (N : List ℕ → ℕ) j => N (f j))
      (aux_poissonOffspringLaw c) (Measure.infinitePi fun _ : Unit ⊕ List ℕ => μ) :=
    ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _, Measure.map_infinitePi_infinitePi_of_inj hf⟩
  have hs := aux_infinite_pi_sum (ι := Unit) (κ := List ℕ) μ
  have hunit := measurePreserving_eval_infinitePi (fun _ : Unit => μ) ()
  exact (hunit.prod (MeasurePreserving.id _)).comp (hs.comp hpre)

lemma aux_poissonMean (c : NNReal) :
    (∫⁻ t : ℕ, (t : ENNReal) ∂ProbabilityTheory.poissonMeasure c) = (c : ENNReal) := by
  rw [lintegral_countable', tsum_eq_zero_add' ENNReal.summable, Nat.cast_zero, zero_mul, zero_add]
  have hterm (i : ℕ) :
      ((i + 1 : ℕ) : ENNReal) * ProbabilityTheory.poissonMeasure c {i+1} =
        (c : ENNReal) * ProbabilityTheory.poissonMeasure c {i} := by
    simp only [ProbabilityTheory.poissonMeasure_singleton,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (↑(i + 1) : ℝ)),
      ← ENNReal.ofReal_mul (show 0 ≤ (c : ℝ) from c.2)]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hi : (↑(i + 1) : ℝ) ≠ 0 := by positivity
    have hf : (i.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  simp_rw [hterm, ENNReal.tsum_mul_left]
  have hsum : (∑' i : ℕ, ProbabilityTheory.poissonMeasure c {i}) = 1 := by
    simp only [ProbabilityTheory.poissonMeasure_singleton]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (ProbabilityTheory.hasSum_one_poissonMeasure c).summable,
      (ProbabilityTheory.hasSum_one_poissonMeasure c).tsum_eq, ENNReal.ofReal_one]
  rw [hsum, mul_one]

lemma aux_nat_lintegral_tail_sum (μ : Measure ℕ) :
    (∑' i : ℕ, μ (Set.Ioi i)) = ∫⁻ t : ℕ, (t : ENNReal) ∂μ := by
  let f (i t : ℕ) : ENNReal := (Set.Ioi i).indicator (1 : ℕ → ENNReal) t
  have hf (i : ℕ) : (∫⁻ t, f i t ∂μ) = μ (Set.Ioi i) := lintegral_indicator_one measurableSet_Ioi
  simp_rw [← hf]
  rw [← lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable)]
  apply lintegral_congr
  intro t
  rw [tsum_eq_sum (s := Finset.range t)]
  · simp [f, Set.indicator_apply, Finset.filter_true_of_mem (fun _ h => Finset.mem_range.mp h)]
  · intro i hi
    simp [f, Set.indicator_apply, Finset.mem_range.not.mp hi]

lemma aux_poisson_generation_card_tsum (N : List ℕ → ℕ) (j : ℕ) :
    ((aux_poissonGeneration N (j+1)).card : ENNReal) =
      ∑' i : ℕ, (Set.Ioi i).indicator (1 : ℕ → ENNReal) (N []) *
        ((aux_poissonGeneration (fun s => N (i :: s)) j).card : ENNReal) := by
  rw [aux_poisson_generation_card, Nat.cast_sum, tsum_eq_sum (s := Finset.range (N []))]
  · exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
  · intro i hi
    simp [Finset.mem_range.not.mp hi]

lemma aux_poisson_generation_card_measurable (j : ℕ) :
    Measurable (fun N : List ℕ → ℕ => ((aux_poissonGeneration N j).card : ENNReal)) := by
  induction j with
  | zero => simp [aux_poissonGeneration, measurable_const]
  | succ j ih =>
    simp_rw [aux_poisson_generation_card_tsum]
    apply Measurable.tsum
    intro i
    apply Measurable.mul
    · exact (Measurable.of_discrete : Measurable ((Set.Ioi i).indicator (1 : ℕ → ENNReal))).comp
        (measurable_pi_apply [])
    · exact ih.comp (measurable_pi_iff.mpr fun s => measurable_pi_apply (i :: s))

lemma aux_poisson_generation_mean (c : NNReal) (j : ℕ) :
    (∫⁻ N, ((aux_poissonGeneration N j).card : ENNReal) ∂aux_poissonOffspringLaw c) =
      (c : ENNReal) ^ j := by
  have : IsProbabilityMeasure (aux_poissonOffspringLaw c) := by
    unfold aux_poissonOffspringLaw
    infer_instance
  induction j with
  | zero => simp [aux_poissonGeneration]
  | succ j ih =>
    let f (i t : ℕ) : ENNReal := (Set.Ioi i).indicator (1 : ℕ → ENNReal) t
    let g (N : List ℕ → ℕ) : ENNReal := (aux_poissonGeneration N j).card
    have hf (i : ℕ) : Measurable (f i) := Measurable.of_discrete
    have hg : Measurable g := aux_poisson_generation_card_measurable j
    have hfg (i : ℕ) : Measurable (fun z : ℕ × (List ℕ → ℕ) => f i z.1 * g z.2) :=
      ((hf i).comp measurable_fst).mul (hg.comp measurable_snd)
    simp_rw [aux_poisson_generation_card_tsum]
    change (∫⁻ N, ∑' i, f i (N []) * g (fun s => N (i :: s)) ∂aux_poissonOffspringLaw c) = _
    rw [lintegral_tsum (f := fun i (N : List ℕ → ℕ) => f i (N []) * g (fun s => N (i :: s)))
      (fun i => ((hfg i).comp (aux_poisson_root_subtree c i).measurable).aemeasurable)]
    have hterm (i : ℕ) :
        (∫⁻ N, f i (N []) * g (fun s => N (i :: s)) ∂aux_poissonOffspringLaw c) =
          ProbabilityTheory.poissonMeasure c (Set.Ioi i) * (c : ENNReal) ^ j := by
      rw [(aux_poisson_root_subtree c i).lintegral_comp (hfg i),
        lintegral_prod_mul (hf i).aemeasurable hg.aemeasurable,
        show (∫⁻ t, f i t ∂ProbabilityTheory.poissonMeasure c) =
          ProbabilityTheory.poissonMeasure c (Set.Ioi i) from
            lintegral_indicator_one measurableSet_Ioi, show (∫⁻ N, g N ∂_) = _ from ih]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, aux_nat_lintegral_tail_sum, aux_poissonMean, pow_succ']

noncomputable def aux_poissonTwoRootsLaw (c : NNReal) : Measure (Bool → List ℕ → ℕ) :=
  Measure.infinitePi fun _ => aux_poissonOffspringLaw c

lemma aux_poisson_two_roots_independent (c : NNReal) :
    (aux_poissonTwoRootsLaw c).map (fun N => (N false, N true)) =
      (aux_poissonOffspringLaw c).prod (aux_poissonOffspringLaw c) := by
  have : IsProbabilityMeasure (aux_poissonOffspringLaw c) := by
    unfold aux_poissonOffspringLaw
    infer_instance
  exact Measure.infinitePi_map_eval_prod (by decide)

lemma aux_poisson_population_mean (c : NNReal) (k : ℕ) :
    (∫⁻ N, ∑ j ∈ Finset.range (k+1),
      (((aux_poissonGeneration (N false) j).card : ENNReal) +
        (aux_poissonGeneration (N true) j).card) ∂aux_poissonTwoRootsLaw c) =
      2 * ∑ j ∈ Finset.range (k+1), (c : ENNReal) ^ j := by
  have : IsProbabilityMeasure (aux_poissonOffspringLaw c) := by
    unfold aux_poissonOffspringLaw
    infer_instance
  let f (j : ℕ) (s : Bool) (N : Bool → List ℕ → ℕ) : ENNReal :=
    (aux_poissonGeneration (N s) j).card
  have hf (j : ℕ) (s : Bool) : Measurable (f j s) :=
    (aux_poisson_generation_card_measurable j).comp (measurable_pi_apply s)
  have hm (j : ℕ) (s : Bool) : (∫⁻ N, f j s N ∂aux_poissonTwoRootsLaw c) = (c : ENNReal)^j :=
    ((measurePreserving_eval_infinitePi (fun _ : Bool => aux_poissonOffspringLaw c) s).lintegral_comp
      (aux_poisson_generation_card_measurable j)).trans (aux_poisson_generation_mean c j)
  change (∫⁻ N, ∑ j ∈ Finset.range (k+1), (f j false N + f j true N) ∂_) = _
  rw [lintegral_finsetSum (f := fun j N => f j false N + f j true N) _
    (fun j _ => (hf j false).add (hf j true)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [lintegral_add_left (hf j false), hm, hm, two_mul]

def aux_poissonTree (N : List ℕ → ℕ) (k : ℕ) : Finset (List ℕ) :=
  (Finset.range (k+1)).biUnion (aux_poissonGeneration N)

lemma aux_poisson_tree_mem {N : List ℕ → ℕ} {k : ℕ} {s : List ℕ} :
    s ∈ aux_poissonTree N k ↔ s.length ≤ k ∧ s ∈ aux_poissonGeneration N s.length := by
  constructor
  · intro hs
    obtain ⟨j, hj, hs⟩ := Finset.mem_biUnion.mp hs
    have he := aux_poisson_generation_length hs
    exact ⟨he ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), he ▸ hs⟩
  · rintro ⟨hs, hm⟩
    exact Finset.mem_biUnion.mpr ⟨s.length, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hs), hm⟩

lemma aux_poisson_tree_truncate (N : List ℕ → ℕ) {j k : ℕ} (hjk : j ≤ k) :
    (aux_poissonTree N k).filter (fun s => s.length ≤ j) = aux_poissonTree N j := by
  ext s
  simp only [Finset.mem_filter, aux_poisson_tree_mem]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hjk, h.2⟩, h.1⟩⟩

lemma aux_poisson_tree_truncate_law (c : NNReal) {j k : ℕ} (hjk : j ≤ k)
    (T : Set (Finset (List ℕ) × Finset (List ℕ))) :
    aux_poissonTwoRootsLaw c {N |
      ((aux_poissonTree (N false) k).filter (fun s => s.length ≤ j),
        (aux_poissonTree (N true) k).filter (fun s => s.length ≤ j)) ∈ T} =
    aux_poissonTwoRootsLaw c {N | (aux_poissonTree (N false) j, aux_poissonTree (N true) j) ∈ T} := by
  simp_rw [aux_poisson_tree_truncate _ hjk]

lemma aux_poisson_subtrees (c : NNReal) :
    (aux_poissonOffspringLaw c).map (fun N (i : ℕ) (s : List ℕ) => N (i :: s)) =
      Measure.infinitePi fun _ : ℕ => aux_poissonOffspringLaw c := by
  unfold aux_poissonOffspringLaw
  let μ := ProbabilityTheory.poissonMeasure c
  let f (p : ℕ × List ℕ) := p.1 :: p.2
  have hf : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl
  let e := MeasurableEquiv.curry ℕ (List ℕ) ℕ
  change (Measure.infinitePi fun _ : List ℕ => μ).map
    (e ∘ fun (N : List ℕ → ℕ) p => N (f p)) =
    Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : List ℕ => μ
  rw [← Measure.map_map e.measurable (measurable_pi_iff.mpr fun _ => measurable_pi_apply _),
    Measure.map_infinitePi_infinitePi_of_inj hf]
  exact Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : List ℕ) => μ)

lemma aux_poisson_population_cap (c : NNReal) (k K : ℕ) (hK : 0 < K) :
    aux_poissonTwoRootsLaw c {N | (K : ENNReal) ≤ ∑ j ∈ Finset.range (k+1),
      (((aux_poissonGeneration (N false) j).card : ENNReal) +
        (aux_poissonGeneration (N true) j).card)} ≤
      (2 * ∑ j ∈ Finset.range (k+1), (c : ENNReal) ^ j) / K := by
  let X (N : Bool → List ℕ → ℕ) : ENNReal := ∑ j ∈ Finset.range (k+1),
    (((aux_poissonGeneration (N false) j).card : ENNReal) +
      (aux_poissonGeneration (N true) j).card)
  have hX : Measurable X := by
    apply Finset.measurable_sum
    intro j _
    exact ((aux_poisson_generation_card_measurable j).comp (measurable_pi_apply false)).add
      ((aux_poisson_generation_card_measurable j).comp (measurable_pi_apply true))
  calc
    _ ≤ (∫⁻ N, X N ∂aux_poissonTwoRootsLaw c) / K :=
      meas_ge_le_lintegral_div hX.aemeasurable (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)
    _ = _ := by rw [show (∫⁻ N, X N ∂aux_poissonTwoRootsLaw c) = _ from aux_poisson_population_mean c k]

lemma aux_bfs_root_batch_mass {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (root : ι)
    (policy : List (ι × Bool) → Option ι) (h : List (ι × Bool)) (hroot : (root, true) ∈ h)
    (e : J ↪ {v // v ∉ h.map Prod.fst}) (j : ℕ) :
    aux_bfsRootLaw p root (aux_revealHistory policy h ∩
        {x | ({i : J | x (e i).val = true} : Set J).ncard = j}) =
      aux_bfsRootLaw p root (aux_revealHistory policy h) *
        ProbabilityTheory.binomial (Fintype.card J) p {j} := by
  classical
  let μ := aux_bfsRootLaw p root
  let A := aux_revealHistory policy h
  let X (x : ι → Bool) := ({i : J | x (e i).val = true} : Set J).ncard
  let E : Set (ι → Bool) := X ⁻¹' {j}
  have hX : Measurable X := Measurable.of_discrete
  change μ (A ∩ E) = μ A * _
  by_cases hz : μ A = 0
  · rw [hz, zero_mul]
    exact measure_mono_null Set.inter_subset_left hz
  · have hpos : aux_bfsLaw p A ≠ 0 := by
      intro hzero
      apply hz
      unfold μ aux_bfsRootLaw
      rw [ProbabilityTheory.cond_apply (aux_bfs_edges_present_measurable _),
        measure_mono_null Set.inter_subset_right hzero, mul_zero]
    have : IsProbabilityMeasure μ := aux_bfs_root_probability p hp root
    have hmap := aux_bfs_fresh_binomial p policy h hpos e
    change (ProbabilityTheory.cond (aux_bfsLaw p) A).map X = _ at hmap
    have hE := congrArg (fun ν : Measure ℕ => ν {j}) hmap
    rw [Measure.map_apply hX (measurableSet_singleton _),
      ← aux_bfs_cond_history p root policy h hroot] at hE
    rw [← ProbabilityTheory.cond_mul_eq_inter' (aux_bfs_history_measurable policy h)
      (measure_ne_top μ A), hE, mul_comm]

lemma aux_bfs_shape_mass {Ω τ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Finset τ) (H : τ → Set Ω) (E : Set Ω) (a : ENNReal)
    (hH : ∀ t ∈ T, MeasurableSet (H t)) (hE : MeasurableSet E)
    (hdis : (↑T : Set τ).PairwiseDisjoint H)
    (hmass : ∀ t ∈ T, μ (H t ∩ E) = μ (H t) * a) :
    μ ((⋃ t ∈ T, H t) ∩ E) = μ (⋃ t ∈ T, H t) * a := by
  have hset : (⋃ t ∈ T, H t) ∩ E = ⋃ t ∈ T, H t ∩ E := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨⟨t, ht, hx⟩, he⟩ => ⟨t, ht, hx, he⟩,
      fun ⟨t, ht, hx, he⟩ => ⟨⟨t, ht, hx⟩, he⟩⟩
  have hd' : (↑T : Set τ).PairwiseDisjoint (fun t => H t ∩ E) := by
    intro x hx y hy hxy
    exact (hdis hx hy hxy).mono Set.inter_subset_left Set.inter_subset_left
  rw [hset, measure_biUnion_finset hd' (fun t ht => (hH t ht).inter hE),
    measure_biUnion_finset hdis hH, Finset.sum_mul]
  exact Finset.sum_congr rfl hmass

/-- A vertex with its side, label, and distance from the nearest explored root. -/
structure aux_BfsVertex (n : ℕ) where
  side : Bool
  label : Fin n
  depth : ℕ

structure aux_BfsFrontier (n : ℕ) where
  queue : List (aux_BfsVertex n)
  seen : Bool → Finset (Fin n)
  done : Bool → Finset (Fin n)
  count : List ℕ
  history : List ((Fin n × Fin n) × Bool)

def aux_bfsInitial {n : ℕ} (root : Fin n × Fin n) : aux_BfsFrontier n where
  queue := [⟨true, root.1, 0⟩, ⟨false, root.2, 0⟩]
  seen b := if b then {root.1} else {root.2}
  done _ := ∅
  count := []
  history := [(root, true)]

def aux_bfsEdge {n : ℕ} (v : aux_BfsVertex n) (name : Fin n) : Fin n × Fin n :=
  if v.side then (v.label, name) else (name, v.label)

def aux_bfsCandidates {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n) : Finset (Fin n) :=
  Finset.univ \ s.seen (!v.side)

def aux_bfsChildren {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (x : (Fin n × Fin n) → Bool) : Finset (Fin n) :=
  (aux_bfsCandidates s v).filter fun name => x (aux_bfsEdge v name) = true

def aux_bfsObserve {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (children : Finset (Fin n)) : List ((Fin n × Fin n) × Bool) :=
  ((aux_bfsCandidates s v).sort (· ≤ ·)).map fun i => (aux_bfsEdge v i, decide (i ∈ children))

def aux_bfsAdvance {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (tail : List (aux_BfsVertex n)) (children : Finset (Fin n)) : aux_BfsFrontier n where
  queue := tail ++ (children.sort (· ≤ ·)).map (fun i => ⟨!v.side, i, v.depth+1⟩)
  seen b := if b = v.side then s.seen b else s.seen b ∪ children
  done b := if b = v.side then insert v.label (s.done b) else s.done b
  count := s.count ++ [children.card]
  history := s.history ++ aux_bfsObserve s v children

def aux_bfsExplore {n : ℕ} (k K : ℕ) (x : (Fin n × Fin n) → Bool) :
    ℕ → aux_BfsFrontier n → Option (aux_BfsFrontier n)
  | 0, s => if (s.seen true).card + (s.seen false).card ≤ K then some s else none
  | j+1, s =>
    if (s.seen true).card + (s.seen false).card ≤ K then
      match s.queue with
      | [] => some s
      | v :: tail =>
        if v.depth < k then
          aux_bfsExplore k K x j (aux_bfsAdvance s v tail (aux_bfsChildren s v x))
        else some s
    else none

lemma aux_bfs_edge_injective {n : ℕ} (v : aux_BfsVertex n) :
    Function.Injective (aux_bfsEdge v) := by
  intro a b h
  unfold aux_bfsEdge at h
  split at h
  · exact (Prod.mk.inj h).2
  · exact (Prod.mk.inj h).1

lemma aux_bfs_candidate_count {n K : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (hK : (s.seen true).card + (s.seen false).card ≤ K) :
    n - K ≤ (aux_bfsCandidates s v).card ∧ (aux_bfsCandidates s v).card ≤ n := by
  have hside : (s.seen (!v.side)).card ≤ K := by
    cases v.side <;> simp_all <;> omega
  have hcard : (aux_bfsCandidates s v).card = n - (s.seen (!v.side)).card := by
    simp [aux_bfsCandidates, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  omega

lemma aux_bfs_batch_edge_fresh {n : ℕ} {s : aux_BfsFrontier n} {v : aux_BfsVertex n}
    {history : List ((Fin n × Fin n) × Bool)} {root : Fin n × Fin n}
    (hroot : root.1 ∈ s.seen true ∧ root.2 ∈ s.seen false)
    (hdone : ∀ b, s.done b ⊆ s.seen b)
    (hv : v.label ∉ s.done v.side)
    (hseen : ∀ e ∈ history.map Prod.fst,
      e = root ∨ e.1 ∈ s.done true ∨ e.2 ∈ s.done false)
    (i : aux_bfsCandidates s v) :
    aux_bfsEdge v i.val ∉ history.map Prod.fst := by
  intro he
  have hnew := (Finset.mem_sdiff.mp i.property).2
  rcases v with ⟨side, label, depth⟩
  cases side <;> simp only [aux_bfsEdge, Bool.false_eq_true, ↓reduceIte] at he
  · have h := hseen _ he
    simp only at hv hnew
    rcases h with h | h | h
    · have hi : i.val = root.1 := congrArg Prod.fst h
      exact hnew (hi.symm ▸ hroot.1)
    · exact hnew (hdone _ h)
    · exact hv h
  · have h := hseen _ he
    simp only at hv hnew
    rcases h with h | h | h
    · have hi : i.val = root.2 := congrArg Prod.snd h
      exact hnew (hi.symm ▸ hroot.2)
    · exact hv h
    · exact hnew (hdone _ h)

lemma aux_bfs_candidate_mass {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (root : Fin n × Fin n) (policy : List ((Fin n × Fin n) × Bool) → Option (Fin n × Fin n))
    (s : aux_BfsFrontier n) (v : aux_BfsVertex n) (history : List ((Fin n × Fin n) × Bool))
    (hroot : root.1 ∈ s.seen true ∧ root.2 ∈ s.seen false)
    (hroot' : (root, true) ∈ history)
    (hdone : ∀ b, s.done b ⊆ s.seen b)
    (hv : v.label ∉ s.done v.side)
    (hseen : ∀ e ∈ history.map Prod.fst, e = root ∨ e.1 ∈ s.done true ∨ e.2 ∈ s.done false)
    (j : ℕ) :
    aux_bfsRootLaw p root (aux_revealHistory policy history ∩ {x | (aux_bfsChildren s v x).card = j}) =
      aux_bfsRootLaw p root (aux_revealHistory policy history) *
        ProbabilityTheory.binomial (aux_bfsCandidates s v).card p {j} := by
  classical
  let J := ↥(aux_bfsCandidates s v)
  let e : J ↪ {e // e ∉ history.map Prod.fst} :=
    ⟨fun i => ⟨aux_bfsEdge v i.val, aux_bfs_batch_edge_fresh hroot hdone hv hseen i⟩,
      fun i k h => Subtype.ext (aux_bfs_edge_injective v (congrArg Subtype.val h))⟩
  have hm := aux_bfs_root_batch_mass p hp root policy history hroot' e j
  rw [Fintype.card_coe] at hm
  have he : {x | (aux_bfsChildren s v x).card = j} =
      {x | ({i : J | x (e i).val = true} : Set J).ncard = j} := by
    ext x
    change (aux_bfsChildren s v x).card = j ↔ ({i : J | x (e i).val = true} : Set J).ncard = j
    have hset : (aux_bfsChildren s v x) =
        ((Finset.univ : Finset J).filter fun i => x (e i).val = true).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext i
      simp only [aux_bfsChildren, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hi, hx⟩
        exact ⟨⟨i, hi⟩, hx, rfl⟩
      · rintro ⟨⟨i', hi⟩, hx, rfl⟩
        exact ⟨hi, hx⟩
    have hs : (↑((Finset.univ : Finset J).filter fun i => x (e i).val = true) : Set J) =
        {i : J | x (e i).val = true} := by ext i; simp
    rw [hset, Finset.card_map, ← hs, Set.ncard_coe_finset]
  rw [he]
  exact hm

lemma aux_bfs_shape_step_mass {Ω τ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Finset τ) (H E : τ → Set Ω) (a : ENNReal)
    (hH : ∀ t ∈ T, MeasurableSet (H t)) (hE : ∀ t ∈ T, MeasurableSet (E t))
    (hdis : (↑T : Set τ).PairwiseDisjoint H)
    (hmass : ∀ t ∈ T, μ (H t ∩ E t) = μ (H t) * a) :
    μ (⋃ t ∈ T, H t ∩ E t) = μ (⋃ t ∈ T, H t) * a := by
  have hd' : (↑T : Set τ).PairwiseDisjoint (fun t => H t ∩ E t) := by
    intro x hx y hy hxy
    exact (hdis hx hy hxy).mono Set.inter_subset_left Set.inter_subset_left
  rw [measure_biUnion_finset hd' (fun t ht => (hH t ht).inter (hE t ht)),
    measure_biUnion_finset hdis hH, Finset.sum_mul]
  exact Finset.sum_congr rfl hmass

lemma aux_bfs_chain_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℕ → Set Ω) (w : ℕ → ENNReal) {l : ℕ}
    (h₀ : μ (E 0) = 1) (hstep : ∀ i < l, μ (E (i+1)) = μ (E i) * w i) :
    μ (E l) = ∏ i ∈ Finset.range l, w i := by
  induction l with
  | zero => simpa using h₀
  | succ l ih =>
    rw [hstep l (Nat.lt_succ_self l), Finset.prod_range_succ,
      ih (fun i hi => hstep i (hi.trans (Nat.lt_succ_self l)))]

lemma aux_bfs_binomial_product_limit {p : ℕ → unitInterval} (c : NNReal)
    (K l : ℕ) (N : ℕ → ℕ → ℕ) (degrees : ℕ → ℕ)
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 (c : ℝ)))
    (hN : ∀ i < l, ∀ᶠ n in atTop, n - K ≤ N i n ∧ N i n ≤ n) :
    Tendsto (fun n => ∏ i ∈ Finset.range l,
      ProbabilityTheory.binomial (N i n) (p n) {degrees i}) atTop
      (𝓝 (∏ i ∈ Finset.range l, ProbabilityTheory.poissonMeasure c {degrees i})) := by
  refine ENNReal.tendsto_finsetProd_of_ne_top _ (fun i hi => ?_) (fun _ _ => measure_ne_top _ _)
  have hlim := aux_binomial_shifted_limit K (degrees i) hp (hN i (Finset.mem_range.mp hi))
  have hcast := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  simpa only [Function.comp_def, ProbabilityTheory.binomial_singleton,
    ProbabilityTheory.poissonMeasure_singleton] using hcast

lemma aux_poisson_shape_mass (c : NNReal) (s : Finset (List ℕ)) (a : List ℕ → ℕ) :
    aux_poissonOffspringLaw c {N | ∀ i ∈ s, N i = a i} =
      ∏ i ∈ s, ProbabilityTheory.poissonMeasure c {a i} := by
  change (Measure.infinitePi fun _ : List ℕ => ProbabilityTheory.poissonMeasure c)
    ((↑s : Set (List ℕ)).pi fun i => {a i}) = _
  exact Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)

lemma aux_bfs_shape_sdiff_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (S C : ∀ n, Set (Ω n)) (e : ℕ → ENNReal)
    (q : ENNReal) (hC : ∀ n, MeasurableSet (C n)) (hε : ∀ᶠ n in atTop, μ n (C n) ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) (hS : Tendsto (fun n => μ n (S n)) atTop (𝓝 q)) :
    Tendsto (fun n => μ n (S n \ C n)) atTop (𝓝 q) := by
  have hbot : Tendsto (fun n => μ n (S n) - e n) atTop (𝓝 q) := by
    simpa using ENNReal.Tendsto.sub hS he (Or.inr ENNReal.zero_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot hS ?_ ?_
  · filter_upwards [hε] with n hn
    apply tsub_le_iff_right.mpr
    calc
      _ = μ n (S n \ C n) + μ n (S n ∩ C n) := (measure_sdiff_add_inter (S n) (hC n)).symm
      _ ≤ μ n (S n \ C n) + e n := add_le_add_right ((measure_mono Set.inter_subset_right).trans hn) _
  · exact .of_forall fun n => measure_mono Set.sdiff_subset

def aux_bfsCylinder {ι : Type*} (h : List (ι × Bool)) : Set (ι → Bool) :=
  {x | ∀ e ∈ h, x e.1 = e.2}

lemma aux_bfs_cylinder_reveal {ι : Type*} (h : List (ι × Bool)) :
    aux_bfsCylinder h =
      aux_revealHistory (fun g => (h[g.length]?).map Prod.fst) h := by
  ext x
  have hlegal (k : ℕ) (hk : k < h.length) :
      (h[(h.take k).length]?).map Prod.fst = some (h[k].1) := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), List.getElem?_eq_getElem hk]
    rfl
  exact ⟨fun hx => ⟨hlegal, hx⟩, fun hx => hx.2⟩

lemma aux_bfs_observe_eq {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (x : (Fin n × Fin n) → Bool) :
    aux_bfsObserve s v (aux_bfsChildren s v x) =
      ((aux_bfsCandidates s v).sort (· ≤ ·)).map fun i => (aux_bfsEdge v i, x (aux_bfsEdge v i)) := by
  apply List.map_congr_left
  intro i hi
  have hm : i ∈ aux_bfsCandidates s v := by simpa using hi
  simp [aux_bfsChildren, hm]

lemma aux_bfs_observe_mem {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (x : (Fin n × Fin n) → Bool) :
    x ∈ aux_bfsCylinder (aux_bfsObserve s v (aux_bfsChildren s v x)) := by
  rw [aux_bfs_observe_eq]
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  rfl

lemma aux_bfs_observe_congr {n : ℕ} (s : aux_BfsFrontier n) (v : aux_BfsVertex n)
    (x y : (Fin n × Fin n) → Bool)
    (h : y ∈ aux_bfsCylinder (aux_bfsObserve s v (aux_bfsChildren s v x))) :
    aux_bfsChildren s v y = aux_bfsChildren s v x := by
  rw [aux_bfs_observe_eq] at h
  ext i
  by_cases hi : i ∈ aux_bfsCandidates s v
  · have he := h (aux_bfsEdge v i, x (aux_bfsEdge v i))
      (List.mem_map.mpr ⟨i, by simpa using hi, rfl⟩)
    simp [aux_bfsChildren, he]
  · simp [aux_bfsChildren, hi]

end Arxiv.«2406.10319»
