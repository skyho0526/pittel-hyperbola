module

public import PittelHyperbola.Part2

@[expose] public section

open Filter MeasureTheory StableMarriage

open scoped Topology

namespace Arxiv.«2406.10319»

lemma aux_geom_window (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1/2) (n : ℕ) (S : Finset ℕ)
    (hS : ∀ m ∈ S, m < n) : ∑ m ∈ S, r^(n-m) ≤ 2*r := by
  calc
    _ ≤ ∑ m ∈ Finset.range n, r^(n-m) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_range.mpr (hS m hm))
        (fun _ _ _ => pow_nonneg hr0 _)
    _ = ∑ k ∈ Finset.range n, r^(k+1) := by
      rw [← Finset.sum_range_reflect (fun k => r^(k+1)) n]
      refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      show r^(n-k) = r^(n-1-k+1)
      congr 1
      omega
    _ = r * ∑ k ∈ Finset.range n, r^k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ r * (1/(1-r)) := mul_le_mul_of_nonneg_left (by
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0 (show r < 1 by linarith)
      rwa [← Finset.range_eq_Ico, pow_zero] at this) hr0
    _ ≤ r * 2 := mul_le_mul_of_nonneg_left (by
      rw [div_le_iff₀ (by linarith)]; linarith) hr0
    _ = _ := by ring

lemma aux_pow_exp_aux (N L η : ℝ) (u : ℕ) (hN : N = Real.exp L) (hL : 0 ≤ L) (hu : 1 ≤ u) :
    N^(2*u) * N * Real.exp (-((3+η)*L)*u) ≤ (Real.exp (-η*L))^u := by
  subst hN
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hu')]

lemma aux_above_perfect_term (p : unitInterval) (hp : 0 < (p : ℝ)) {n m : ℕ} (hmn : m < n)
    {ξ θ η e : ℝ} (hξ : 0 < ξ) (hθ : 0 < θ) (he : e < 1) (hη : 0 < η)
    (hm4 : 4 ≤ m) (hc : (9/4)*(1+ξ)*(Real.log n)^2 ≤ (p : ℝ)*n)
    (hfrac : 1-e ≤ (m : ℝ)/n) (hr : 1-e ≤ 1-1/(m : ℝ))
    (hconst : 3+η ≤ 3*(1-e)^2*Real.sqrt ((1+ξ)/(1+θ))) :
    aux_stable_size_mass p n m (Set.Iic ((1+θ)*(m : ℝ))) ≤
      ENNReal.ofReal (aux_logGammaMassConstant * Real.log n *
        (Real.exp (-η*Real.log n))^(n-m)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hu1 : 1 ≤ n - m := by omega
  set u := n - m with hu
  let φ := Real.exp (-((3+η)*Real.log n)*u)
  refine (aux_stable_size_mass_factor p hp (by omega) hmn.le _ measurableSet_Iic φ ?_).trans ?_
  · intro z hz hz0
    have hlow := aux_above_rate_lower (p := (p : ℝ)) (n := (n : ℝ)) (m := (m : ℝ)) (z := z)
      (ξ := ξ) (θ := θ) (η := η) (e := e) hp hnpos hmpos hz0 hξ hθ he hL hz hc hfrac hr
      (by exact_mod_cast hmn.le) hconst
    apply Real.exp_le_exp.mpr
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hlow hu0]
  have hlg := aux_log_gamma_mass_bound (m := m) hm4 (by omega : 2 ≤ n) (p := (p : ℝ)) ⟨hp, p.2.2⟩
  have hc1 : ((n.choose u : ℕ) : ENNReal)^2 ≤ ENNReal.ofReal ((n : ℝ)^(2*u)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h' : (n.choose u : ℝ) ≤ (n : ℝ)^u := by exact_mod_cast Nat.choose_le_pow n u
    calc
      _ ≤ ((n : ℝ)^u)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2
      _ = _ := by rw [← pow_mul]; ring_nf
  have hm1 : (m : ENNReal) ≤ ENNReal.ofReal (n : ℝ) := by
    rw [ENNReal.ofReal_natCast]; exact_mod_cast hmn.le
  calc
    _ ≤ (ENNReal.ofReal ((n : ℝ)^(2*u)) * ENNReal.ofReal (n : ℝ)) *
        (ENNReal.ofReal φ * ENNReal.ofReal (aux_logGammaMassConstant * Real.log n)) :=
      mul_le_mul' (mul_le_mul' hc1 hm1) (mul_le_mul' le_rfl hlg)
    _ = ENNReal.ofReal ((n : ℝ)^(2*u) * n * φ * (aux_logGammaMassConstant * Real.log n)) := by
      have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
      have h := aux_pow_exp_aux (n : ℝ) (Real.log n) η u (Real.exp_log hnpos).symm hL hu1
      calc
        _ ≤ (Real.exp (-η*Real.log n))^u * (aux_logGammaMassConstant * Real.log n) :=
          mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

lemma aux_above_perfect {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ∀ i, unitInterval)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hc : ∀ᶠ i in atTop, (9/4)*(1+ξ)*(Real.log (ns i))^2 ≤ (p i : ℝ)*(ns i : ℝ)) :
    Tendsto (fun i => marketLaw (ns i) (p i)
      {ω | ∃ M : PartialMatching (ns i), IsPartialStable ω.1 ω.2 M ∧ M.pairs.card ≠ ns i})
      atTop (𝓝 0) := by
  obtain ⟨θ, ⟨hθ, hθ'⟩, η, hη, e, ⟨he, he'⟩, hconst⟩ := aux_above_rate_constants hξ
  have hlog : Tendsto (fun i => Real.log (ns i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hns)
  have hcinf : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ hc ?_
    exact (((tendsto_pow_atTop (two_ne_zero)).comp hlog).const_mul_atTop
      (by positivity : (0 : ℝ) < (9/4)*(1+ξ))).congr fun i => by simp [mul_assoc]
  have h₀ := aux_raw_unmatched_limit hns p hcinf
  have h₁ := aux_shifted_concentration hns p hcinf hθ hθ'
  -- the final geometric bound tends to zero
  have hpoly : Tendsto (fun i => 2*(aux_logGammaMassConstant*Real.log (ns i)*
      Real.exp (-η*Real.log (ns i)))) atTop (𝓝 0) := by
    have ht : Tendsto (fun i => η*Real.log (ns i)) atTop atTop := hlog.const_mul_atTop hη
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul
      (2*aux_logGammaMassConstant/η)
    simp only [mul_zero] at h
    refine h.congr fun i => ?_
    simp only [Function.comp_apply, pow_one]
    field_simp
  have hq : Tendsto (fun i => Real.exp (-η*Real.log (ns i))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp ((tendsto_neg_atBot_iff.mpr (hlog.const_mul_atTop hη)))
    refine this.congr fun i => ?_
    simp only [Function.comp_apply]; ring_nf
  have hg : Tendsto (fun i => ENNReal.ofReal (2*(aux_logGammaMassConstant*Real.log (ns i)*
      Real.exp (-η*Real.log (ns i))))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hpoly
  have hsum := (h₀.add h₁).add hg
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => bot_le) ?_
  have hct := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hcinf
  filter_upwards [hns.eventually_ge_atTop (⌈2/e⌉₊ + 8), hc, aux_unmatched_half_eventually p hcinf,
    (tendsto_order.mp hct).2 e he, (tendsto_order.mp hq).2 (1/2) (by norm_num)] with
    i hni hci hhalf hce hqi
  let n := ns i
  have hn : 0 < n := by omega
  have hcpos : 0 < (p i : ℝ)*(ns i : ℝ) := by
    have : (0 : ℝ) < (9/4)*(1+ξ)*(Real.log (ns i))^2 := by
      have : (0 : ℝ) < Real.log (ns i) := Real.log_pos (by exact_mod_cast (show 1 < ns i by omega))
      positivity
    linarith
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left hcpos (Nat.cast_nonneg _)
  have hBad : marketLaw n (p i) {ω | ∃ M : PartialMatching n,
      IsPartialStable ω.1 ω.2 M ∧ M.pairs.card ≠ n} = aux_rawMarketLaw n (p i)
      {z | ∃ M : PartialMatching n,
        IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
          M.pairs.card ≠ n} :=
    ((aux_market_from_edge_scores_law n (p i)).measure_preimage
      MeasurableSet.of_discrete.nullMeasurableSet).symm
  rw [hBad]
  set S := (aux_deficitWindow n (p i)).filter (· < n) with hS
  let q := Real.exp (-η*Real.log n)
  have hterm (m : ℕ) (hm : m ∈ S) : aux_stable_size_mass (p i) n m (Set.Iic ((1+θ)*(m : ℝ))) ≤
      ENNReal.ofReal (aux_logGammaMassConstant * Real.log n * q^(n-m)) := by
    obtain ⟨hmw, hmn⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hm0, hmhalf, hmu⟩ := Finset.mem_filter.mp hmw
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hmR : (m : ℝ) ≥ n/2 := by
      have : (n : ℝ) ≤ 2*m := by exact_mod_cast hmhalf
      linarith
    have hfrac : 1 - e ≤ (m : ℝ)/n := by
      have h1 : ((n-m : ℕ) : ℝ) ≤ n*e := hmu.trans (mul_le_mul_of_nonneg_left hce.le hnR.le)
      rw [Nat.cast_sub (by omega)] at h1
      rw [le_div_iff₀ hnR]
      nlinarith
    have hm4 : 4 ≤ m := by omega
    have hr : 1 - e ≤ 1 - 1/(m : ℝ) := by
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
      have h2 : 1/e ≤ (m : ℝ) := by
        have : 2/e ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2/e⌉₊ ≤ n))
        rw [div_le_iff₀ he] at this ⊢
        nlinarith
      have : 1/(m : ℝ) ≤ e := by
        rw [div_le_iff₀ hmpos]
        have := (div_le_iff₀ he).mp h2
        nlinarith
      linarith
    exact aux_above_perfect_term (p i) hp hmn hξ hθ he' hη hm4 hci hfrac hr hconst
  have hmass := aux_incomplete_subset hn (p i) θ hhalf
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  calc
    _ ≤ aux_rawMarketLaw n (p i) ((aux_largeRawUnmatched n (p i) ∪ aux_stableScoreTailEvent n (p i) θ) ∪
        ⋃ m ∈ S, ⋃ M : {M : PartialMatching n // M.pairs.card = m},
          aux_rawStableEvent M.val {xy | ((p i : ℝ))*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈
            Set.Iic ((1+θ)*(m : ℝ))}) := measure_mono hmass
    _ ≤ (aux_rawMarketLaw n (p i) (aux_largeRawUnmatched n (p i)) +
          aux_rawMarketLaw n (p i) (aux_stableScoreTailEvent n (p i) θ)) +
        aux_rawMarketLaw n (p i) (⋃ m ∈ S, ⋃ M : {M : PartialMatching n // M.pairs.card = m},
          aux_rawStableEvent M.val {xy | ((p i : ℝ))*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈
            Set.Iic ((1+θ)*(m : ℝ))}) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc
        _ ≤ ∑ m ∈ S, ENNReal.ofReal (aux_logGammaMassConstant * Real.log n * q^(n-m)) :=
          Finset.sum_le_sum fun m hm => (aux_stable_size_union n m (p i) _).trans (hterm m hm)
        _ = ENNReal.ofReal (∑ m ∈ S, aux_logGammaMassConstant * Real.log n * q^(n-m)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro m _
          have : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
          have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
          positivity
        _ ≤ ENNReal.ofReal (2*(aux_logGammaMassConstant*Real.log n*q)) := by
          apply ENNReal.ofReal_le_ofReal
          have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
          have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
          rw [← Finset.mul_sum]
          have := aux_geom_window q hq0 hqi.le n S (fun m hm => (Finset.mem_filter.mp hm).2)
          nlinarith [mul_nonneg hA hL]

lemma aux_shift_integrand_bound_gen (d u : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ))
    (E : Set ℝ) (B : Set (ℝ × ℝ)) (δ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hB : (x,y) ∈ B → (p : ℝ)*(x+u)*(y+u) ∈ E ∧
      aux_simplexCap d x * aux_simplexCap d y ≤ ENNReal.ofReal δ) :
    B.indicator (fun _ => (1 : ENNReal)) (x,y) *
      aux_unshiftedWeight (d+1) u p x y *
        (ENNReal.ofReal (x^d/(d.factorial : ℝ))*aux_simplexCap d x) *
        (ENNReal.ofReal (y^d/(d.factorial : ℝ))*aux_simplexCap d y) ≤
      (ENNReal.ofReal δ * ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)) *
        (ENNReal.ofReal (((x+u)*(y+u))^d) * aux_shiftKernel d u p E ((p : ℝ)*(x+u)*(y+u))) := by
  let A := x+(u : ℝ)
  let B' := y+(u : ℝ)
  let z := (p : ℝ)*A*B'
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < B' := by dsimp [B']; positivity
  by_cases hxy : (x,y) ∈ B
  · obtain ⟨hE, hcap⟩ := hB hxy
    rw [Set.indicator_of_mem hxy, one_mul]
    unfold aux_shiftKernel
    rw [Set.indicator_of_mem hE, one_mul]
    have hW : aux_unshiftedWeight (d+1) u p x y ≤
        ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) := by
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      simpa only [Nat.cast_add, Nat.cast_one, z, A, B', neg_mul] using
        (aux_shift_exp_weight (m := d+1) (u := (u : ℝ)) (p := (p : ℝ)) (by omega) hx hy (by positivity) hp.le)
    have hpow : x^d/(d.factorial : ℝ) * (y^d/(d.factorial : ℝ)) ≤
        (d.factorial : ℝ)⁻¹^2 * ((A*B')^d * Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))) := by
      calc
        _ = (d.factorial : ℝ)⁻¹^2 * (x^d*y^d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (aux_shift_product_power hx hy (by positivity) hp d) (by positivity)
    have h := ENNReal.ofReal_le_ofReal hpow
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ x^d/(d.factorial : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (d.factorial : ℝ)⁻¹^2),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (A*B')^d)] at h
    calc
      _ = (aux_unshiftedWeight (d+1) u p x y *
          (ENNReal.ofReal (x^d/(d.factorial : ℝ)) * ENNReal.ofReal (y^d/(d.factorial : ℝ)))) *
          (aux_simplexCap d x * aux_simplexCap d y) := by ac_rfl
      _ ≤ (ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
            (ENNReal.ofReal ((A*B')^d) * ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z)))))) *
          ENNReal.ofReal δ := mul_le_mul' (mul_le_mul' hW h) hcap
      _ = _ := by dsimp only [A, B', z]; ac_rfl
  · rw [Set.indicator_of_notMem hxy, zero_mul, zero_mul, zero_mul]
    exact bot_le

lemma aux_shift_integral_expand_gen (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (hn : d+1+u = n) (E : Set ℝ) (hE : MeasurableSet E) (B : Set (ℝ × ℝ)) (δ : ℝ)
    (hB : ∀ x y : ℝ, 0 < x → 0 < y → (x,y) ∈ B → (p : ℝ)*(x+u)*(y+u) ∈ E ∧
      aux_simplexCap d x * aux_simplexCap d y ≤ ENNReal.ofReal δ) :
    aux_unshiftedIntegral d u p B ≤
      ENNReal.ofReal δ * (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * aux_shiftKernel d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z)))) := by
  let t := (d : ℝ)+1
  let C := ENNReal.ofReal δ * ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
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
  have hCt : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ a in Set.Ioc 0 t, ∫⁻ b in Set.Ioc 0 t, C * F (a+u) (b+u) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
      exact aux_shift_integrand_bound_gen d u p hp E B δ ha.1 hb.1 (hB a b ha.1 hb.1)
    _ = C * (∫⁻ a in Set.Ioc 0 t, ∫⁻ b in Set.Ioc 0 t, F (a+u) (b+u)) := by
      simp_rw [lintegral_const_mul' C _ hCt]
    _ = C * (∫⁻ a in Set.Ioc (u : ℝ) (t+u), ∫⁻ b in Set.Ioc (u : ℝ) (t+u), F a b) := by
      exact congrArg (C * ·) (aux_translate_Ioc_lintegral₂ t u (Function.uncurry F) hF)
    _ ≤ C * (∫⁻ a in Set.Ioc 0 (n : ℝ), ∫⁻ b in Set.Ioc 0 (n : ℝ), F a b) :=
      mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans (lintegral_mono fun _ => lintegral_mono_set hsub))
    _ = C * (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * aux_shiftKernel d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z))) := by
      exact congrArg (C * ·) (aux_product_jacobian d hp hn' _
        (aux_shiftKernel_measurable d u p E hE))
    _ = _ := mul_assoc _ _ _

lemma aux_expand_rhs_eq (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (E : Set ℝ) (hE : MeasurableSet E) :
    ENNReal.ofReal (p : ℝ)^(d+1) * (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * aux_shiftKernel d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z)))) =
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * aux_shiftedIntegral d u n p E := by
  let C := ENNReal.ofReal (p : ℝ)^(d+1) * ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [← mul_assoc, ← lintegral_const_mul' C _ hC]
  unfold aux_shiftedIntegral
  rw [← Measure.restrict_restrict hE, ← lintegral_indicator hE,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioc fun z hz =>
    aux_shifted_weight_identity p hp d u n E hz

lemma aux_unshifted_u_compare (p : unitInterval) (d u : ℕ) (B : Set (ℝ × ℝ)) (w : ℝ)
    (hw : ∀ x y : ℝ, 0 < x → 0 < y → (x,y) ∈ B →
      Real.exp (-(p : ℝ)*u*(x+y) - (p : ℝ)*(u : ℝ)^2) ≤ w) :
    aux_unshiftedIntegral d u p B ≤ ENNReal.ofReal w * aux_unshiftedIntegral d 0 p B := by
  unfold aux_unshiftedIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
  by_cases hab : (a,b) ∈ B
  · rw [Set.indicator_of_mem hab, one_mul, one_mul]
    have h := hw a b ha.1 hb.1 hab
    have hw0 : 0 ≤ w := (Real.exp_pos _).le.trans h
    have hW : aux_unshiftedWeight (d+1) u p a b ≤ ENNReal.ofReal w * aux_unshiftedWeight (d+1) 0 p a b := by
      unfold aux_unshiftedWeight
      rw [← ENNReal.ofReal_mul hw0]
      apply ENNReal.ofReal_le_ofReal
      have e1 : ∀ t : ℕ, Real.exp (-(p : ℝ)*a*b + (Real.exp 1-1)*(p : ℝ)*a*b/((d+1 : ℕ) : ℝ) -
          (p : ℝ)*t*(a+b) - (p : ℝ)*(t : ℝ)^2) =
          Real.exp (-(p : ℝ)*a*b + (Real.exp 1-1)*(p : ℝ)*a*b/((d+1 : ℕ) : ℝ)) *
            Real.exp (-(p : ℝ)*t*(a+b) - (p : ℝ)*(t : ℝ)^2) := by
        intro t; rw [← Real.exp_add]; congr 1; ring
      rw [e1 u, e1 0]
      simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Real.exp_zero, mul_one]
      calc _ ≤ Real.exp (-(p : ℝ)*a*b + (Real.exp 1-1)*(p : ℝ)*a*b/((d+1 : ℕ) : ℝ)) * w :=
            mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
        _ = _ := mul_comm _ _
    calc
      _ ≤ (ENNReal.ofReal w * aux_unshiftedWeight (d+1) 0 p a b) *
          (ENNReal.ofReal (a^d/(d.factorial : ℝ))*aux_simplexCap d a) *
          (ENNReal.ofReal (b^d/(d.factorial : ℝ))*aux_simplexCap d b) :=
        mul_le_mul' (mul_le_mul' hW le_rfl) le_rfl
      _ = _ := by ac_rfl
  · rw [Set.indicator_of_notMem hab]; simp

lemma aux_region_moment (p : unitInterval) (hp : 0 < (p : ℝ)) (n d : ℕ) (hn : d+1 ≤ n) (hd : 3 ≤ d)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (w δ : ℝ)
    (hw : ∀ x y : ℝ, 0 < x → 0 < y → (x,y) ∈ B →
      Real.exp (-(p : ℝ)*((n-(d+1) : ℕ) : ℝ)*(x+y) - (p : ℝ)*((n-(d+1) : ℕ) : ℝ)^2) ≤ w)
    (hδ : ∀ x y : ℝ, 0 < x → 0 < y → (x,y) ∈ B →
      aux_simplexCap d x * aux_simplexCap d y ≤ ENNReal.ofReal δ) :
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p) (aux_rawStableEvent M B)) ≤
      ((n.choose (n-(d+1)) : ENNReal)^2 * ((d+1 : ℕ) : ENNReal)) *
        (ENNReal.ofReal w * (ENNReal.ofReal δ *
          ENNReal.ofReal (aux_logGammaMassConstant * Real.log ((d+1 : ℕ) : ℝ)))) := by
  let u := n-(d+1)
  have h1 := aux_integral_unshifted p n d hn B hB
  have h2 := aux_unshifted_u_compare p d u B w hw
  have h3 := aux_shift_integral_expand_gen p hp d 0 (d+1) rfl Set.univ MeasurableSet.univ B δ
    (fun x y hx hy hxy => ⟨Set.mem_univ _, hδ x y hx hy hxy⟩)
  have h4 := aux_expand_rhs_eq p hp d 0 (d+1) Set.univ MeasurableSet.univ
  have h5 : aux_shiftedIntegral d 0 (d+1) p Set.univ ≤
      ENNReal.ofReal (aux_logGammaMassConstant * Real.log ((d+1 : ℕ) : ℝ)) :=
    (aux_shiftedIntegral_le_logGamma d 0 (d+1) p Set.univ).trans (by
      rw [Set.univ_inter]
      exact aux_log_gamma_mass_bound (m := d+1) (n := d+1) (by omega) (by omega) ⟨hp, p.2.2⟩)
  have hfac : ((d+1).factorial : ENNReal)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹) =
      ((d+1 : ℕ) : ENNReal) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  calc
    _ ≤ ((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal (p : ℝ)^(d+1) * aux_unshiftedIntegral d u p B) := h1
    _ ≤ ((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal (p : ℝ)^(d+1) * (ENNReal.ofReal w * (ENNReal.ofReal δ *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
          (∫⁻ z in Set.Ioc 0 ((p : ℝ)*((d+1 : ℕ) : ℝ)^2),
            ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * aux_shiftKernel d 0 p Set.univ z *
              ENNReal.ofReal (Real.log ((p : ℝ)*((d+1 : ℕ) : ℝ)^2/z))))))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h3)))
    _ = ((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal w * (ENNReal.ofReal δ * (ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
          aux_shiftedIntegral d 0 (d+1) p Set.univ))) := by
      rw [← h4]; ring
    _ ≤ ((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal w * (ENNReal.ofReal δ * (ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
          ENNReal.ofReal (aux_logGammaMassConstant * Real.log ((d+1 : ℕ) : ℝ))))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl h5)))
    _ = _ := by
      rw [← hfac]; ring

lemma aux_above_score_large_subset {n : ℕ} (hn : 0 < n) (p : unitInterval) (K : ℝ) :
    {z : aux_rawMarketSample n | ∃ M : PartialMatching n,
        IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
          M.pairs.card = n ∧
          ((p : ℝ) * ∑ e ∈ M.pairs, (z e).2.1 ≤ K ∨ (p : ℝ) * ∑ e ∈ M.pairs, (z e).2.2 ≤ K)} ⊆
      aux_stableScoreTailEvent n p (1/2) ∪
        ⋃ M : {M : PartialMatching n // M.pairs.card = n},
          (aux_rawStableEvent M.val {xy | (p : ℝ)*xy.1 ≤ K ∧ (n : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2} ∪
           aux_rawStableEvent M.val {xy | (p : ℝ)*xy.2 ≤ K ∧ (n : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2}) := by
  intro z ⟨M, hM, hcard, hK⟩
  by_cases hz : (p : ℝ)*(∑ e ∈ M.pairs, (z e).2.1)*(∑ e ∈ M.pairs, (z e).2.2) < (n : ℝ)/2
  · refine Or.inl (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨⟨M, hcard⟩, hM, Or.inr ?_⟩⟩)
    simp only [Nat.sub_self, Nat.cast_zero, add_zero]
    linarith
  · refine Or.inr (Set.mem_iUnion.mpr ⟨⟨M, hcard⟩, ?_⟩)
    have hz' : (n : ℝ)/2 ≤ (p : ℝ)*(∑ e ∈ M.pairs, (z e).2.1)*(∑ e ∈ M.pairs, (z e).2.2) :=
      not_lt.mp hz
    rcases hK with h | h
    · exact Or.inl ⟨hM, h, hz'⟩
    · exact Or.inr ⟨hM, h, hz'⟩

lemma aux_above_score_large_bound (p : unitInterval) (hp : 0 < (p : ℝ)) (d : ℕ) (hd : 3 ≤ d)
    {K γ : ℝ} (hK : 0 < K)
    (hcap : ∀ (d : ℕ) (T : ℝ), 0 < T → aux_simplexCap d T ≤ ENNReal.ofReal
        (Real.exp (-γ*(d+1 : ℕ)) +
          Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-((1+1)*(d+1 : ℕ)/T))))) :
    aux_rawMarketLaw (d+1) p (⋃ M : {M : PartialMatching (d+1) // M.pairs.card = d+1},
          (aux_rawStableEvent M.val {xy | (p : ℝ)*xy.1 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2} ∪
           aux_rawStableEvent M.val {xy | (p : ℝ)*xy.2 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2})) ≤
      ENNReal.ofReal (2*(((d+1 : ℕ) : ℝ) * (aux_logGammaMassConstant * Real.log ((d+1 : ℕ) : ℝ) *
        (Real.exp (-γ*(d+1 : ℕ)) + Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-(4*K))))))) := by
  classical
  have : Finite (PartialMatching (d+1)) := (aux_model_finite (d+1) p 0).2.1
  letI : Fintype (PartialMatching (d+1)) := Fintype.ofFinite _
  set δ := Real.exp (-γ*(d+1 : ℕ)) + Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-(4*K))) with hδ
  have hn0 : (0 : ℝ) < ((d+1 : ℕ) : ℝ) := by positivity
  -- the cap bound in each region
  have hcapB (y : ℝ) (hy : 0 < y) (hyK : ((d+1 : ℕ) : ℝ)/(2*K) ≤ y) :
      aux_simplexCap d y ≤ ENNReal.ofReal δ := by
    refine (hcap d y hy).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
    apply Real.exp_le_exp.mpr
    have h1 : (2 * ((d+1 : ℕ) : ℝ)) / y ≤ 4*K := by
      rw [div_le_iff₀ hy]
      have := (div_le_iff₀ (by positivity : (0:ℝ) < 2*K)).mp hyK
      nlinarith
    have h2 : Real.exp (-(4*K)) ≤ Real.exp (-((1+1)*((d+1 : ℕ) : ℝ)/y)) :=
      Real.exp_le_exp.mpr (by norm_num at h1 ⊢; linarith)
    nlinarith
  have m1 : Measurable (fun xy : ℝ × ℝ => (p : ℝ)*xy.1) := by fun_prop
  have m2 : Measurable (fun xy : ℝ × ℝ => (p : ℝ)*xy.2) := by fun_prop
  have m3 : Measurable (fun xy : ℝ × ℝ => (p : ℝ)*xy.1*xy.2) := by fun_prop
  have hmeas1 : MeasurableSet {xy : ℝ × ℝ | (p : ℝ)*xy.1 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2} :=
    (measurableSet_le m1 measurable_const).inter (measurableSet_le measurable_const m3)
  have hmeas2 : MeasurableSet {xy : ℝ × ℝ | (p : ℝ)*xy.2 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2} :=
    (measurableSet_le m2 measurable_const).inter (measurableSet_le measurable_const m3)
  have hw : ∀ (x y : ℝ),
      Real.exp (-(p : ℝ)*(((d+1)-(d+1) : ℕ) : ℝ)*(x+y) - (p : ℝ)*((((d+1)-(d+1) : ℕ) : ℝ))^2) ≤ 1 := by
    intro x y; simp
  have h1 := aux_region_moment p hp (d+1) d le_rfl hd _ hmeas1 1 δ (fun x y _ _ _ => hw x y)
    (fun x y hx hy ⟨hpx, hxy⟩ => by
      refine (mul_le_of_le_one_left' (aux_simplex_cap_le_one d x)).trans (hcapB y hy ?_)
      rw [div_le_iff₀ (by positivity)]
      have hpx0 : 0 < (p : ℝ)*x := by positivity
      nlinarith)
  have h2 := aux_region_moment p hp (d+1) d le_rfl hd _ hmeas2 1 δ (fun x y _ _ _ => hw x y)
    (fun x y hx hy ⟨hpy, hxy⟩ => by
      refine (mul_le_of_le_one_right' (aux_simplex_cap_le_one d y)).trans (hcapB x hx ?_)
      rw [div_le_iff₀ (by positivity)]
      have hpy0 : 0 < (p : ℝ)*y := by positivity
      nlinarith)
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul,
    ENNReal.ofReal_one] at h1 h2
  calc
    _ ≤ ∑ M : {M : PartialMatching (d+1) // M.pairs.card = d+1},
        ((Measure.pi fun _ : Fin (d+1) × Fin (d+1) => aux_edgeLaw p)
          (aux_rawStableEvent M.val {xy | (p : ℝ)*xy.1 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2}) +
         (Measure.pi fun _ : Fin (d+1) × Fin (d+1) => aux_edgeLaw p)
          (aux_rawStableEvent M.val {xy | (p : ℝ)*xy.2 ≤ K ∧ ((d+1 : ℕ) : ℝ)/2 ≤ (p : ℝ)*xy.1*xy.2})) :=
      (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun M _ => measure_union_le _ _)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
      have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
      have hL : 0 ≤ Real.log ((d+1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d+1 by omega))
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul hn0.le,
        ENNReal.ofReal_mul (mul_nonneg hA hL), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      ring

lemma aux_above_score_large_n (n : ℕ) (hn : 4 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    {K γ : ℝ} (hK : 0 < K)
    (hcap : ∀ (d : ℕ) (T : ℝ), 0 < T → aux_simplexCap d T ≤ ENNReal.ofReal
        (Real.exp (-γ*(d+1 : ℕ)) +
          Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-((1+1)*(d+1 : ℕ)/T))))) :
    aux_rawMarketLaw n p {z : aux_rawMarketSample n | ∃ M : PartialMatching n,
        IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
          M.pairs.card = n ∧
          ((p : ℝ) * ∑ e ∈ M.pairs, (z e).2.1 ≤ K ∨ (p : ℝ) * ∑ e ∈ M.pairs, (z e).2.2 ≤ K)} ≤
      aux_rawMarketLaw n p (aux_stableScoreTailEvent n p (1/2)) +
      ENNReal.ofReal (2*((n : ℝ) * (aux_logGammaMassConstant * Real.log (n : ℝ) *
        (Real.exp (-γ*(n : ℕ)) + Real.exp (-(n : ℝ) * Real.exp (-(4*K))))))) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d+1 := ⟨n-1, by omega⟩
  refine (measure_mono (aux_above_score_large_subset (by omega) p K)).trans ?_
  refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
  exact aux_above_score_large_bound p hp d (by omega) hK hcap

lemma aux_above_score_large {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop) {K : ℝ} (hK : 0 < K) :
    Tendsto (fun i => aux_rawMarketLaw (ns i) (p i) {z : aux_rawMarketSample (ns i) |
      ∃ M : PartialMatching (ns i),
        IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
          M.pairs.card = ns i ∧
          ((p i : ℝ) * ∑ e ∈ M.pairs, (z e).2.1 ≤ K ∨
            (p i : ℝ) * ∑ e ∈ M.pairs, (z e).2.2 ≤ K)}) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hcap⟩ := aux_simplex_cap (h := (1 : ℝ)) one_pos
  have h₁ := aux_shifted_concentration hns p hc (θ := 1/2) (by norm_num) (by norm_num)
  have hκ : 0 < Real.exp (-(4*K)) := Real.exp_pos _
  have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
  have t1 := (aux_nat_pow_mul_exp_neg_tendsto γ hγ 2).comp hns
  have t2 := (aux_nat_pow_mul_exp_neg_tendsto (Real.exp (-(4*K))) hκ 2).comp hns
  have hV : Tendsto (fun i => ENNReal.ofReal (2*aux_logGammaMassConstant *
      ((ns i : ℝ)^2*Real.exp (-γ*(ns i : ℝ)) +
        (ns i : ℝ)^2*Real.exp (-Real.exp (-(4*K))*(ns i : ℝ))))) atTop (𝓝 0) := by
    have := (t1.add t2).const_mul (2*aux_logGammaMassConstant)
    simpa using ENNReal.tendsto_ofReal this
  have hsum := h₁.add hV
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 4, hc.eventually_ge_atTop 1] with i hni hci
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left (by linarith [hci]) (Nat.cast_nonneg _)
  refine (aux_above_score_large_n (ns i) hni (p i) hp hK hcap).trans (add_le_add le_rfl ?_)
  apply ENNReal.ofReal_le_ofReal
  have hn : (0 : ℝ) ≤ ns i := Nat.cast_nonneg _
  have hlog : Real.log (ns i : ℝ) ≤ ns i := by
    rcases hn.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (Real.log_le_sub_one_of_pos h).trans (by linarith)
  have hlog0 : 0 ≤ Real.log (ns i : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ ns i by omega))
  have e1 := Real.exp_nonneg (-γ*((ns i : ℕ) : ℝ))
  have e2 := Real.exp_nonneg (-(ns i : ℝ) * Real.exp (-(4*K)))
  calc
    _ ≤ 2*((ns i : ℝ) * (aux_logGammaMassConstant * (ns i : ℝ) *
        (Real.exp (-γ*((ns i : ℕ) : ℝ)) + Real.exp (-(ns i : ℝ) * Real.exp (-(4*K)))))) := by
      gcongr
    _ = _ := by
      have : Real.exp (-(ns i : ℝ) * Real.exp (-(4*K))) = Real.exp (-Real.exp (-(4*K))*(ns i : ℝ)) := by
        congr 1; ring
      rw [this]; ring

lemma aux_choose_sq_sum (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    ∑ u ∈ Finset.range (n+1), ((n.choose u : ℝ) * s^u)^2 ≤ Real.exp (2*n*s) := by
  have h1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range (n+1))
    (f := fun u => (n.choose u : ℝ) * s^u) (fun u _ => by positivity)
  have h2 : ∑ u ∈ Finset.range (n+1), (n.choose u : ℝ) * s^u = (s+1)^n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [mul_comm]
  have h3 : (s+1)^n ≤ Real.exp (n*s) := by
    calc (s+1)^n ≤ (Real.exp s)^n := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp s]) n
      _ = _ := by rw [← Real.exp_nat_mul]
  calc
    _ ≤ (∑ u ∈ Finset.range (n+1), (n.choose u : ℝ) * s^u)^2 := h1
    _ = ((s+1)^n)^2 := by rw [h2]
    _ ≤ (Real.exp (n*s))^2 := pow_le_pow_left₀ (by positivity) h3 2
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma aux_poly_exp_pow_tendsto (s a : ℝ) (hs : 0 < s) (ha : 0 < a) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k * Real.exp (-a * (n : ℝ)^s)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)^s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ)/s) a ha).comp h1
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hs.ne', Real.rpow_natCast]

lemma aux_below_term (p : unitInterval) (hp : 0 < (p : ℝ)) (d n : ℕ) (hd : 3 ≤ d) (hn : d+1 ≤ n)
    (hn2 : n ≤ 2*(d+1))
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    {h v γ α β : ℝ} (hh : 0 < h) (hh' : h < (3/2 : ℝ)⁻¹) (hv : 0 < v) (hγ : 0 < γ)
    (hα : α = (1+v)/(3/2-h)) (hβ : β = (3/2+(3/2 : ℝ)⁻¹-2*h)/2)
    (hcap : ∀ (d : ℕ) (T : ℝ), 0 < T → aux_simplexCap d T ≤ ENNReal.ofReal
        (Real.exp (-γ*(d+1 : ℕ)) +
          Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-((1+v)*(d+1 : ℕ)/T))))) :
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p) (aux_rawStableEvent M
        {xy | (3/2-h)*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤ xy.1 ∧
          ((3/2 : ℝ)⁻¹-h)*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤ xy.2})) ≤
      ((n.choose (n-(d+1)) : ENNReal)^2 * ((d+1 : ℕ) : ENNReal)) *
        (ENNReal.ofReal (Real.exp (-2*((n-(d+1) : ℕ) : ℝ)*β*Real.sqrt ((p : ℝ)*n))) *
          (ENNReal.ofReal (2*Real.exp (-min (γ/2) (1/2)*(n : ℝ)*Real.exp (-α*Real.sqrt ((p : ℝ)*n)))) *
            ENNReal.ofReal (aux_logGammaMassConstant * Real.log ((d+1 : ℕ) : ℝ)))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set sc := Real.sqrt ((p : ℝ)*n) with hsc_def
  have hsc : 0 < sc := Real.sqrt_pos.mpr (by positivity)
  have hsq : sc*sc = (p : ℝ)*n := Real.mul_self_sqrt (by positivity)
  have hh32 : (0 : ℝ) < 3/2-h := by
    have : (3/2 : ℝ)⁻¹ = 2/3 := by norm_num
    rw [this] at hh'; linarith
  have hh23 : (0 : ℝ) < (3/2 : ℝ)⁻¹-h := by linarith
  set K := min (γ/2) (1/2) with hK
  have hK0 : 0 < K := lt_min (by linarith) (by norm_num)
  have hKγ : K ≤ γ/2 := min_le_left _ _
  have hK2 : K ≤ 1/2 := min_le_right _ _
  have hmeas : MeasurableSet {xy : ℝ × ℝ | (3/2-h)*(n : ℝ)/sc ≤ xy.1 ∧ ((3/2 : ℝ)⁻¹-h)*(n : ℝ)/sc ≤ xy.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have hpx : ∀ (c x : ℝ), c*(n : ℝ)/sc ≤ x → c*sc ≤ (p : ℝ)*x := by
    intro c x hx
    have h1 := mul_le_mul_of_nonneg_left hx hp.le
    have h2 : (p : ℝ)*(c*(n : ℝ)/sc) = c*sc := by
      calc (p : ℝ)*(c*(n : ℝ)/sc) = c*((p : ℝ)*n)/sc := by ring
        _ = c*(sc*sc)/sc := by rw [hsq]
        _ = _ := by field_simp
    linarith
  refine (aux_region_moment p hp n d hn hd _ hmeas (Real.exp (-2*((n-(d+1) : ℕ) : ℝ)*β*sc))
    (2*Real.exp (-K*(n : ℝ)*Real.exp (-α*sc))) ?_ ?_)
  · intro x y hx hy ⟨hx1, hy1⟩
    apply Real.exp_le_exp.mpr
    have hu0 : (0 : ℝ) ≤ ((n-(d+1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hxy : 2*β*sc ≤ (p : ℝ)*(x+y) := by
      have := hpx _ _ hx1
      have := hpx _ _ hy1
      rw [hβ]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxy hu0, mul_nonneg (mul_nonneg hp.le hu0) hu0]
  · intro x y hx hy ⟨hx1, hy1⟩
    refine (mul_le_of_le_one_right' (aux_simplex_cap_le_one d y)).trans ?_
    refine (hcap d x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-α*sc) ≤ 1 := by
      rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
      have hα0 : 0 ≤ α := by rw [hα]; positivity
      nlinarith [mul_nonneg hα0 hsc.le]
    have hexp0 : 0 < Real.exp (-α*sc) := Real.exp_pos _
    have hd1 : (n : ℝ) ≤ 2*((d+1 : ℕ) : ℝ) := by exact_mod_cast hn2
    have hd2 : ((d+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have hd0 : (0 : ℝ) < ((d+1 : ℕ) : ℝ) := by positivity
    have e1 : Real.exp (-γ*((d+1 : ℕ) : ℝ)) ≤ Real.exp (-K*(n : ℝ)*Real.exp (-α*sc)) := by
      apply Real.exp_le_exp.mpr
      have : K*(n : ℝ)*Real.exp (-α*sc) ≤ γ*((d+1 : ℕ) : ℝ) := by
        calc K*(n : ℝ)*Real.exp (-α*sc) ≤ K*(n : ℝ)*1 :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ ≤ (γ/2)*(2*((d+1 : ℕ) : ℝ)) := by
              rw [mul_one]; exact mul_le_mul hKγ hd1 hnpos.le (by linarith)
          _ = _ := by ring
      linarith
    have e2 : Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-((1+v)*((d+1 : ℕ) : ℝ)/x))) ≤
        Real.exp (-K*(n : ℝ)*Real.exp (-α*sc)) := by
      apply Real.exp_le_exp.mpr
      have h3 : (1+v)*((d+1 : ℕ) : ℝ)/x ≤ α*sc := by
        have hxpos : 0 < (3/2-h)*(n : ℝ)/sc := by positivity
        rw [div_le_iff₀ hx]
        have h4 : (3/2-h)*(n : ℝ)/sc ≤ x := hx1
        rw [div_le_iff₀ hsc] at h4
        have : α*sc*x ≥ α*sc*((3/2-h)*(n : ℝ)/sc) := mul_le_mul_of_nonneg_left (by
          rw [div_le_iff₀ hsc]; exact h4) (by rw [hα]; positivity)
        have h5 : α*sc*((3/2-h)*(n : ℝ)/sc) = (1+v)*(n : ℝ) := by
          have hne : (3 : ℝ) - 2*h ≠ 0 := (by linarith : (0:ℝ) < 3 - 2*h).ne'
          rw [hα]; field_simp
        nlinarith [mul_le_mul_of_nonneg_left hd2 (by linarith : (0:ℝ) ≤ 1+v)]
      have h6 : Real.exp (-(α*sc)) ≤ Real.exp (-((1+v)*((d+1 : ℕ) : ℝ)/x)) :=
        Real.exp_le_exp.mpr (by linarith)
      have : K*(n : ℝ)*Real.exp (-α*sc) ≤ ((d+1 : ℕ) : ℝ) * Real.exp (-((1+v)*((d+1 : ℕ) : ℝ)/x)) := by
        calc K*(n : ℝ)*Real.exp (-α*sc) ≤ ((d+1 : ℕ) : ℝ) * Real.exp (-α*sc) := by
              apply mul_le_mul_of_nonneg_right _ hexp0.le
              nlinarith
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ hd0.le
              rw [neg_mul]; exact h6
      linarith
    linarith

lemma aux_ennreal_term (C m : ℕ) (w δ L : ℝ) (hw : 0 ≤ w) (hδ : 0 ≤ δ) (hL : 0 ≤ L) :
    ((C : ENNReal)^2 * (m : ENNReal)) * (ENNReal.ofReal w * (ENNReal.ofReal δ * ENNReal.ofReal L)) =
      ENNReal.ofReal ((C : ℝ)^2 * m * (w * (δ * L))) := by
  rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ (C : ℝ)^2*m by positivity),
    ENNReal.ofReal_mul (show (0:ℝ) ≤ (C : ℝ)^2 by positivity),
    ENNReal.ofReal_mul hw, ENNReal.ofReal_mul hδ, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

lemma aux_w_eq (u : ℕ) (β sc : ℝ) :
    Real.exp (-2*(u : ℝ)*β*sc) = ((Real.exp (-β*sc))^u)^2 := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1; ring

lemma aux_below_expected_bad_n (n : ℕ) (hn : 8 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    {h v γ α β : ℝ} (hh : 0 < h) (hh' : h < (3/2 : ℝ)⁻¹) (hv : 0 < v) (hγ : 0 < γ)
    (hα : α = (1+v)/(3/2-h)) (hβ : β = (3/2+(3/2 : ℝ)⁻¹-2*h)/2)
    (hcap : ∀ (d : ℕ) (T : ℝ), 0 < T → aux_simplexCap d T ≤ ENNReal.ofReal
        (Real.exp (-γ*(d+1 : ℕ)) +
          Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-((1+v)*(d+1 : ℕ)/T))))) :
    aux_rawMarketLaw n p {z : aux_rawMarketSample n | ∃ M : PartialMatching n,
        IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
          n ≤ 2*M.pairs.card ∧
          (3/2-h)*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤ ∑ e ∈ M.pairs, (z e).2.1 ∧
          ((3/2 : ℝ)⁻¹-h)*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤ ∑ e ∈ M.pairs, (z e).2.2} ≤
      ENNReal.ofReal ((n : ℝ) * (2*Real.exp (-min (γ/2) (1/2)*(n : ℝ)*
        Real.exp (-α*Real.sqrt ((p : ℝ)*n)))) * (aux_logGammaMassConstant * Real.log (n : ℝ)) *
        Real.exp (2*(n : ℝ)*Real.exp (-β*Real.sqrt ((p : ℝ)*n)))) := by
  classical
  have : Finite (PartialMatching n) := (aux_model_finite n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  set sc := Real.sqrt ((p : ℝ)*n) with hsc
  set s := Real.exp (-β*sc) with hs
  set δ := 2*Real.exp (-min (γ/2) (1/2)*(n : ℝ)*Real.exp (-α*sc)) with hδ
  have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hδ0 : 0 ≤ δ := by positivity
  set S := (Finset.range (n+1)).filter (fun m => n ≤ 2*m) with hS
  set B : Set (ℝ × ℝ) := {xy | (3/2-h)*(n : ℝ)/sc ≤ xy.1 ∧ ((3/2 : ℝ)⁻¹-h)*(n : ℝ)/sc ≤ xy.2} with hB
  have hsub : {z : aux_rawMarketSample n | ∃ M : PartialMatching n,
        IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
          n ≤ 2*M.pairs.card ∧
          (3/2-h)*(n : ℝ)/sc ≤ ∑ e ∈ M.pairs, (z e).2.1 ∧
          ((3/2 : ℝ)⁻¹-h)*(n : ℝ)/sc ≤ ∑ e ∈ M.pairs, (z e).2.2} ⊆
      ⋃ m ∈ S, ⋃ M : {M : PartialMatching n // M.pairs.card = m}, aux_rawStableEvent M.val B := by
    intro z ⟨M, hM, h2, hX, hY⟩
    exact Set.mem_iUnion.mpr ⟨M.pairs.card, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := aux_matching_size_le M; omega), h2⟩,
      Set.mem_iUnion.mpr ⟨⟨M, rfl⟩, hM, hX, hY⟩⟩⟩
  have hterm (m : ℕ) (hm : m ∈ S) :
      aux_rawMarketLaw n p (⋃ M : {M : PartialMatching n // M.pairs.card = m}, aux_rawStableEvent M.val B) ≤
      ENNReal.ofReal ((n : ℝ) * δ * (aux_logGammaMassConstant * Real.log (n : ℝ)) *
        (((n.choose (n-m) : ℕ) : ℝ) * s^(n-m))^2) := by
    obtain ⟨hmr, hm2⟩ := Finset.mem_filter.mp hm
    have hmn : m ≤ n := by have := Finset.mem_range.mp hmr; omega
    obtain ⟨d, rfl⟩ : ∃ d, m = d+1 := ⟨m-1, by omega⟩
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have h1 := aux_below_term p hp d n (by omega) hmn hm2 hh hh' hv hγ hα hβ hcap
    refine h1.trans ?_
    have hw0 : 0 ≤ Real.exp (-2*((n-(d+1) : ℕ) : ℝ)*β*sc) := (Real.exp_pos _).le
    have hLm : 0 ≤ aux_logGammaMassConstant * Real.log ((d+1 : ℕ) : ℝ) :=
      mul_nonneg hA (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d+1 by omega)))
    rw [aux_ennreal_term _ _ _ _ _ hw0 hδ0 hLm]
    apply ENNReal.ofReal_le_ofReal
    rw [aux_w_eq]
    have hlogle : Real.log ((d+1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmn)
    have hmle : ((d+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
    have hsq : 0 ≤ (((n.choose (n-(d+1)) : ℕ) : ℝ) * s^(n-(d+1)))^2 := sq_nonneg _
    calc
      _ = (((n.choose (n-(d+1)) : ℕ) : ℝ) * s^(n-(d+1)))^2 *
          (((d+1 : ℕ) : ℝ) * (δ * (aux_logGammaMassConstant * Real.log ((d+1 : ℕ) : ℝ)))) := by ring
      _ ≤ (((n.choose (n-(d+1)) : ℕ) : ℝ) * s^(n-(d+1)))^2 *
          ((n : ℝ) * (δ * (aux_logGammaMassConstant * Real.log (n : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ hsq
        apply mul_le_mul hmle (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogle hA) hδ0)
          (by positivity) hnR.le
      _ = _ := by ring
  calc
    _ ≤ aux_rawMarketLaw n p (⋃ m ∈ S, ⋃ M : {M : PartialMatching n // M.pairs.card = m},
        aux_rawStableEvent M.val B) := measure_mono hsub
    _ ≤ ∑ m ∈ S, aux_rawMarketLaw n p (⋃ M : {M : PartialMatching n // M.pairs.card = m},
        aux_rawStableEvent M.val B) := measure_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ S, ENNReal.ofReal ((n : ℝ) * δ * (aux_logGammaMassConstant * Real.log (n : ℝ)) *
        (((n.choose (n-m) : ℕ) : ℝ) * s^(n-m))^2) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ m ∈ S, (n : ℝ) * δ * (aux_logGammaMassConstant * Real.log (n : ℝ)) *
        (((n.choose (n-m) : ℕ) : ℝ) * s^(n-m))^2) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro m _
      positivity
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.mul_sum]
      have hs0 : 0 ≤ s := (Real.exp_pos _).le
      have hc0 : 0 ≤ (n : ℝ) * δ * (aux_logGammaMassConstant * Real.log (n : ℝ)) := by positivity
      have hsum : ∑ m ∈ S, (((n.choose (n-m) : ℕ) : ℝ) * s^(n-m))^2 ≤ Real.exp (2*(n : ℝ)*s) := by
        calc
          _ ≤ ∑ m ∈ Finset.range (n+1), (((n.choose (n-m) : ℕ) : ℝ) * s^(n-m))^2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
          _ = ∑ u ∈ Finset.range (n+1), (((n.choose u : ℕ) : ℝ) * s^u)^2 := by
            have := Finset.sum_range_reflect (fun u => (((n.choose u : ℕ) : ℝ) * s^u)^2) (n+1)
            simpa using this
          _ ≤ _ := aux_choose_sq_sum s hs0 n
      calc
        _ ≤ (n : ℝ) * δ * (aux_logGammaMassConstant * Real.log (n : ℝ)) * Real.exp (2*(n : ℝ)*s) :=
          mul_le_mul_of_nonneg_left hsum hc0
        _ = _ := by rw [hδ]

lemma aux_below_expected_bad {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop) {C : ℝ} (hC : 0 < C)
    (hcC : ∀ᶠ i in atTop, (p i : ℝ)*(ns i : ℝ) ≤ C*(Real.log (ns i))^2)
    {h v : ℝ} (hh : 0 < h) (hh' : h < (3/2 : ℝ)⁻¹) (hv : 0 < v)
    (hαβ : (1+v)/(3/2-h) < (3/2+(3/2 : ℝ)⁻¹-2*h)/2)
    (hαC : (1+v)/(3/2-h)*Real.sqrt C < 1) :
    Tendsto (fun i => aux_rawMarketLaw (ns i) (p i) {z : aux_rawMarketSample (ns i) |
      ∃ M : PartialMatching (ns i),
        IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
          ns i ≤ 2*M.pairs.card ∧
          (3/2-h)*(ns i : ℝ)/Real.sqrt ((p i : ℝ)*(ns i)) ≤ ∑ e ∈ M.pairs, (z e).2.1 ∧
          ((3/2 : ℝ)⁻¹-h)*(ns i : ℝ)/Real.sqrt ((p i : ℝ)*(ns i)) ≤ ∑ e ∈ M.pairs, (z e).2.2})
      atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hcap⟩ := aux_simplex_cap hv
  set α := (1+v)/(3/2-h) with hα
  set β := (3/2+(3/2 : ℝ)⁻¹-2*h)/2 with hβ
  set K := min (γ/2) (1/2) with hK
  have hK0 : 0 < K := lt_min (by linarith) (by norm_num)
  have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
  have hα0 : 0 < α := by
    have : (3/2 : ℝ)⁻¹ = 2/3 := by norm_num
    rw [hα]; apply div_pos (by linarith); rw [this] at hh'; linarith
  set s := 1 - α*Real.sqrt C with hs
  have hs0 : 0 < s := by linarith
  have hlim := (aux_poly_exp_pow_tendsto s (K/2) hs0 (by positivity) 2).comp hns
  have hlim' : Tendsto (fun i => ENNReal.ofReal (2*aux_logGammaMassConstant *
      ((ns i : ℝ)^2*Real.exp (-(K/2)*(ns i : ℝ)^s)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hlim.const_mul (2*aux_logGammaMassConstant))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (.of_forall fun _ => bot_le) ?_
  have hsc : Tendsto (fun i => Real.sqrt ((p i : ℝ)*(ns i))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hc
  have hexp : Tendsto (fun i => Real.exp (-(β-α)*Real.sqrt ((p i : ℝ)*(ns i)))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hsc.const_mul_atTop (show 0 < β-α by linarith)))
    refine this.congr fun i => ?_
    simp only [Function.comp_apply]; ring_nf
  filter_upwards [hns.eventually_ge_atTop 8, hc.eventually_ge_atTop 1, hcC,
    (tendsto_order.mp hexp).2 (K/4) (by positivity)] with i hni hci hcCi hexpi
  set n := ns i with hn
  set sc := Real.sqrt ((p i : ℝ)*n) with hsc_def
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left (by linarith [hci]) (Nat.cast_nonneg _)
  refine (aux_below_expected_bad_n n hni (p i) hp hh hh' hv hγ hα hβ hcap).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlogn : Real.log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos hnR).trans (by linarith)
  have hsc0 : 0 < sc := Real.sqrt_pos.mpr (by positivity)
  -- sc ≤ √C log n
  have hscle : sc ≤ Real.sqrt C * Real.log n := by
    rw [hsc_def, show Real.sqrt C * Real.log n = Real.sqrt (C*(Real.log n)^2) by
      rw [Real.sqrt_mul hC.le, Real.sqrt_sq hL0]]
    exact Real.sqrt_le_sqrt hcCi
  -- n e^{-α sc} ≥ n^s
  have hns_le : (n : ℝ)^s ≤ (n : ℝ) * Real.exp (-α*sc) := by
    rw [Real.rpow_def_of_pos hnR]
    have : Real.log n * s = Real.log n + (-α*(Real.sqrt C * Real.log n)) := by rw [hs]; ring
    rw [this, Real.exp_add, Real.exp_log hnR]
    apply mul_le_mul_of_nonneg_left _ hnR.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hscle hα0.le]
  have hbeta : Real.exp (-β*sc) ≤ Real.exp (-α*sc) * (K/4) := by
    calc Real.exp (-β*sc) = Real.exp (-α*sc) * Real.exp (-(β-α)*sc) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexpi.le (Real.exp_nonneg _)
  have hmain : -K*(n : ℝ)*Real.exp (-α*sc) + 2*(n : ℝ)*Real.exp (-β*sc) ≤ -(K/2)*(n : ℝ)^s := by
    have h1 : 2*(n : ℝ)*Real.exp (-β*sc) ≤ (K/2)*((n : ℝ)*Real.exp (-α*sc)) := by
      calc 2*(n : ℝ)*Real.exp (-β*sc) ≤ 2*(n : ℝ)*(Real.exp (-α*sc) * (K/4)) :=
            mul_le_mul_of_nonneg_left hbeta (by positivity)
        _ = _ := by ring
    nlinarith
  have hexp_le : Real.exp (-K*(n : ℝ)*Real.exp (-α*sc)) * Real.exp (2*(n : ℝ)*Real.exp (-β*sc)) ≤
      Real.exp (-(K/2)*(n : ℝ)^s) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hmain
  calc
    _ = 2*(aux_logGammaMassConstant*(n : ℝ)*Real.log n) *
        (Real.exp (-K*(n : ℝ)*Real.exp (-α*sc)) *
          Real.exp (2*(n : ℝ)*Real.exp (-β*sc))) := by ring
    _ ≤ 2*(aux_logGammaMassConstant*(n : ℝ)*(n : ℝ)) * Real.exp (-(K/2)*(n : ℝ)^s) := by
      calc _ ≤ 2*(aux_logGammaMassConstant*(n : ℝ)*Real.log n) * Real.exp (-(K/2)*(n : ℝ)^s) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            have := mul_le_mul_of_nonneg_left hlogn (mul_nonneg hA hnR.le)
            linarith
    _ = _ := by ring

def aux_mmEdge {m u : ℕ} (i j : Fin m) (h : i ≠ j) : aux_scoreOffDiagonal m u :=
  ⟨(.inl i, .inl j), by
    rintro ⟨k, hk⟩
    simp only [aux_scoreDiagonal, Prod.mk.injEq, Sum.inl.injEq] at hk
    exact h (hk.1.symm.trans hk.2)⟩

abbrev aux_PairIdx (m : ℕ) := {k : Fin m × Fin m // k.1 ≠ k.2}

lemma aux_sum_offdiag_pairs {m : ℕ} (g : Fin m → Fin m → ℝ) :
    ∑ k : aux_PairIdx m, g k.1.1 k.1.2 = ∑ i, ∑ j ∈ Finset.univ.erase i, g i j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin m × Fin m => k.1 ≠ k.2)
    (by simp) (fun k : Fin m × Fin m => g k.1 k.2), Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.filter_ne]

noncomputable def aux_wifeCount {m u : ℕ} (x y : Fin m → unitInterval)
    (off : aux_scoreOffDiagonal m u → Bool × ℝ × ℝ) : ℝ :=
  ∑ k : aux_PairIdx m, aux_bernoulliValue (aux_rankAddition (x k.1.1) (y k.1.2))
    (off (aux_mmEdge k.1.1 k.1.2 k.2))

def aux_husbandAddition (x y : unitInterval) : Set (Bool × ℝ × ℝ) :=
  {true} ×ˢ (Set.Ici (x : ℝ) ×ˢ Set.Iio (y : ℝ))

noncomputable def aux_husbandCount {m u : ℕ} (x y : Fin m → unitInterval)
    (off : aux_scoreOffDiagonal m u → Bool × ℝ × ℝ) : ℝ :=
  ∑ k : aux_PairIdx m, aux_bernoulliValue (aux_husbandAddition (x k.1.2) (y k.1.1))
    (off (aux_mmEdge k.1.2 k.1.1 k.2.symm))

lemma aux_wife_rank_formula {n m u : ℕ} (M : PartialMatching n) (f g : Fin n ≃ Fin m ⊕ Fin u)
    (hlabel : ∀ a b, (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i)
    (z : Fin n × Fin n → Bool × ℝ × ℝ)
    (hX : ∀ i, Function.Injective fun j => (z (i,j)).2.1)
    (hY : ∀ j, Function.Injective fun i => (z (i,j)).2.2)
    (hx : ∀ i j, (z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j i, (z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1)
    (hM : IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M) :
    (totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) = m +
      aux_wifeCount (u := u) (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) := by
  classical
  let a (i : Fin m) := f.symm (.inl i)
  let b (i : Fin m) := g.symm (.inl i)
  let X (i : Fin m) := (z (a i, b i)).2.1
  let Y (i : Fin m) := (z (a i, b i)).2.2
  let P := (aux_marketFromEdgeScores z).1
  let A := (aux_marketFromEdgeScores z).2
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
  have hxcmp (i : Fin n) (v w : Fin n) :
      P.manRank i v < P.manRank i w ↔ (z (i,v)).2.1 < (z (i,w)).2.1 :=
    aux_bfs_sort_rank_lt _ (hX i) v w
  have hycmp (j : Fin n) (v w : Fin n) :
      P.womanRank j v < P.womanRank j w ↔ (z (v,j)).2.2 < (z (w,j)).2.2 :=
    aux_bfs_sort_rank_lt _ (hY j) v w
  have hpl (i : Fin m) (w' : Fin n) (h : (a i, w') ∈ M.pairs) : w' = b i := by
    obtain ⟨i', hi', hw'⟩ := (hlabel _ _).mp h
    have : f (a i) = .inl i := f.apply_symm_apply _
    rw [this] at hi'
    have hii := Sum.inl.inj hi'
    subst hii
    exact g.eq_symm_apply.mpr hw'
  have hpr (j : Fin m) (m' : Fin n) (h : (m', b j) ∈ M.pairs) : m' = a j := by
    obtain ⟨i', hm', hj'⟩ := (hlabel _ _).mp h
    have : g (b j) = .inl j := g.apply_symm_apply _
    rw [this] at hj'
    have hii := Sum.inl.inj hj'
    subst hii
    exact f.eq_symm_apply.mpr hm'
  have hpr' (v : Fin n) (hv : ∀ j, v ≠ b j) (m' : Fin n) : (m', v) ∉ M.pairs := by
    intro h
    obtain ⟨i', _, hg⟩ := (hlabel _ _).mp h
    exact hv i' (g.eq_symm_apply.mpr hg)
  have hcount (i : Fin m) :
      (Finset.univ.filter fun v => A (a i, v) = true ∧ P.manRank (a i) v < P.manRank (a i) (b i)).card =
      ((Finset.univ.erase i).filter fun j =>
        z (a i, b j) ∈ aux_rankAddition (aux_scoreClamp (X i)) (aux_scoreClamp (Y j))).card := by
    symm
    refine Finset.card_bij (fun j _ => b j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      obtain ⟨hz1, hz2, hz3⟩ := hj2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (Set.mem_singleton_iff.mp hz1)
      · rw [hxcmp]
        have := hz2
        simp only [Set.mem_Iio] at this
        rwa [aux_scoreClamp_eq (hx (a i) (b i))] at this
    · intro j₁ _ j₂ _ h
      exact Sum.inl_injective (g.symm.injective h)
    · intro v hv
      obtain ⟨_, hA, hr⟩ := Finset.mem_filter.mp hv
      have hvmatched : ∃ j, v = b j := by
        by_contra hcon
        push_neg at hcon
        refine hM.2 (a i) v ⟨hA, ?_, fun m' hm' => (hpr' v hcon m' hm').elim⟩
        intro w' hw'
        rw [hpl i w' hw']
        exact hr
      obtain ⟨j, rfl⟩ := hvmatched
      have hji : j ≠ i := by
        rintro rfl
        exact lt_irrefl _ hr
      have hxlt : (z (a i, b j)).2.1 < X i := (hxcmp _ _ _).mp hr
      have hylt : ¬ (z (a i, b j)).2.2 < Y j := by
        intro hyl
        refine hM.2 (a i) (b j) ⟨hA, ?_, ?_⟩
        · intro w' hw'
          rw [hpl i w' hw']
          exact hr
        · intro m' hm'
          rw [hpr j m' hm']
          exact (hycmp _ _ _).mpr hyl
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩, rfl⟩
      refine ⟨hA, ?_, ?_⟩
      · show (z (a i, b j)).2.1 < ((aux_scoreClamp (X i) : unitInterval) : ℝ)
        rw [aux_scoreClamp_eq (hx (a i) (b i))]; exact hxlt
      · show ((aux_scoreClamp (Y j) : unitInterval) : ℝ) ≤ (z (a i, b j)).2.2
        rw [aux_scoreClamp_eq (hy (b j) (a j))]; exact not_lt.mp hylt
  have hW : (totalWifeRank P A M : ℝ) = ∑ i : Fin m, (1 + ((Finset.univ.filter fun v =>
      A (a i, v) = true ∧ P.manRank (a i) v < P.manRank (a i) (b i)).card : ℝ)) := by
    unfold totalWifeRank
    rw [he, Finset.sum_map, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wifeRank, Nat.cast_add, Nat.cast_one]
    rfl
  have hC : aux_wifeCount (u := u) (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) =
      ∑ i : Fin m, (((Finset.univ.erase i).filter fun j =>
        z (a i, b j) ∈ aux_rankAddition (aux_scoreClamp (X i)) (aux_scoreClamp (Y j))).card : ℝ) := by
    unfold aux_wifeCount
    have hk : ∀ k : aux_PairIdx m, aux_bernoulliValue
        (aux_rankAddition ((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1) k.1.1)
          ((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) k.1.2))
        ((fun e : aux_scoreOffDiagonal m u => z (f.symm e.val.1, g.symm e.val.2))
          (aux_mmEdge k.1.1 k.1.2 k.2)) =
        (fun i j : Fin m => if h : i ≠ j then aux_bernoulliValue
          (aux_rankAddition (aux_scoreClamp (X i)) (aux_scoreClamp (Y j))) (z (a i, b j)) else 0)
          k.1.1 k.1.2 := fun k => by
      simp only [dif_pos k.2]; rfl
    rw [Finset.sum_congr rfl (fun k _ => hk k)]
    refine (aux_sum_offdiag_pairs (fun i j : Fin m => if h : i ≠ j then aux_bernoulliValue
          (aux_rankAddition (aux_scoreClamp (X i)) (aux_scoreClamp (Y j))) (z (a i, b j)) else 0)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dif_pos (Finset.ne_of_mem_erase hj).symm]
    simp only [aux_bernoulliValue, Set.indicator_apply]
  rw [hW, hC, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact_mod_cast hcount i

lemma aux_husband_rank_formula {n m u : ℕ} (M : PartialMatching n) (f g : Fin n ≃ Fin m ⊕ Fin u)
    (hlabel : ∀ a b, (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i)
    (z : Fin n × Fin n → Bool × ℝ × ℝ)
    (hX : ∀ i, Function.Injective fun j => (z (i,j)).2.1)
    (hY : ∀ j, Function.Injective fun i => (z (i,j)).2.2)
    (hx : ∀ i j, (z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j i, (z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1)
    (hM : IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M) :
    (totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) = m +
      aux_husbandCount (u := u) (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) := by
  classical
  let a (i : Fin m) := f.symm (.inl i)
  let b (i : Fin m) := g.symm (.inl i)
  let X (i : Fin m) := (z (a i, b i)).2.1
  let Y (i : Fin m) := (z (a i, b i)).2.2
  let P := (aux_marketFromEdgeScores z).1
  let A := (aux_marketFromEdgeScores z).2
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
  have hxcmp (i : Fin n) (v w : Fin n) :
      P.manRank i v < P.manRank i w ↔ (z (i,v)).2.1 < (z (i,w)).2.1 :=
    aux_bfs_sort_rank_lt _ (hX i) v w
  have hycmp (j : Fin n) (v w : Fin n) :
      P.womanRank j v < P.womanRank j w ↔ (z (v,j)).2.2 < (z (w,j)).2.2 :=
    aux_bfs_sort_rank_lt _ (hY j) v w
  have hpl (i : Fin m) (w' : Fin n) (h : (a i, w') ∈ M.pairs) : w' = b i := by
    obtain ⟨i', hi', hw'⟩ := (hlabel _ _).mp h
    have : f (a i) = .inl i := f.apply_symm_apply _
    rw [this] at hi'
    have hii := Sum.inl.inj hi'
    subst hii
    exact g.eq_symm_apply.mpr hw'
  have hpr (j : Fin m) (m' : Fin n) (h : (m', b j) ∈ M.pairs) : m' = a j := by
    obtain ⟨i', hm', hj'⟩ := (hlabel _ _).mp h
    have : g (b j) = .inl j := g.apply_symm_apply _
    rw [this] at hj'
    have hii := Sum.inl.inj hj'
    subst hii
    exact f.eq_symm_apply.mpr hm'
  have hpl' (v : Fin n) (hv : ∀ j, v ≠ a j) (w' : Fin n) : (v, w') ∉ M.pairs := by
    intro h
    obtain ⟨i', hf, _⟩ := (hlabel _ _).mp h
    exact hv i' (f.eq_symm_apply.mpr hf)
  have hmatchedm (v : Fin n) : (∃ j, v = a j) ∨ ∀ j, v ≠ a j := by
    by_cases h : ∃ j, v = a j
    · exact Or.inl h
    · push_neg at h; exact Or.inr h
  have hcount (i : Fin m) :
      (Finset.univ.filter fun v => A (v, b i) = true ∧ P.womanRank (b i) v < P.womanRank (b i) (a i)).card =
      ((Finset.univ.erase i).filter fun j =>
        z (a j, b i) ∈ aux_husbandAddition (aux_scoreClamp (X j)) (aux_scoreClamp (Y i))).card := by
    symm
    refine Finset.card_bij (fun j _ => a j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      obtain ⟨hz1, hz2, hz3⟩ := hj2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (Set.mem_singleton_iff.mp hz1)
      · rw [hycmp]
        have := hz3
        simp only [Set.mem_Iio] at this
        rwa [aux_scoreClamp_eq (hy (b i) (a i))] at this
    · intro j₁ _ j₂ _ h
      exact Sum.inl_injective (f.symm.injective h)
    · intro v hv
      obtain ⟨_, hA, hr⟩ := Finset.mem_filter.mp hv
      have hvmatched : ∃ j, v = a j := by
        by_contra hcon
        push_neg at hcon
        refine hM.2 v (b i) ⟨hA, fun w' hw' => (hpl' v hcon w' hw').elim, ?_⟩
        intro m' hm'
        rw [hpr i m' hm']
        exact hr
      obtain ⟨j, rfl⟩ := hvmatched
      have hji : j ≠ i := by
        rintro rfl
        exact lt_irrefl _ hr
      have hylt : (z (a j, b i)).2.2 < Y i := (hycmp _ _ _).mp hr
      have hxlt : ¬ (z (a j, b i)).2.1 < X j := by
        intro hxl
        refine hM.2 (a j) (b i) ⟨hA, ?_, ?_⟩
        · intro w' hw'
          rw [hpl j w' hw']
          exact (hxcmp _ _ _).mpr hxl
        · intro m' hm'
          rw [hpr i m' hm']
          exact hr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩, rfl⟩
      refine ⟨hA, ?_, ?_⟩
      · show ((aux_scoreClamp (X j) : unitInterval) : ℝ) ≤ (z (a j, b i)).2.1
        rw [aux_scoreClamp_eq (hx (a j) (b j))]; exact not_lt.mp hxlt
      · show (z (a j, b i)).2.2 < ((aux_scoreClamp (Y i) : unitInterval) : ℝ)
        rw [aux_scoreClamp_eq (hy (b i) (a i))]; exact hylt
  have hW : (totalHusbandRank P A M : ℝ) = ∑ i : Fin m, (1 + ((Finset.univ.filter fun v =>
      A (v, b i) = true ∧ P.womanRank (b i) v < P.womanRank (b i) (a i)).card : ℝ)) := by
    unfold totalHusbandRank
    rw [he, Finset.sum_map, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [husbandRank, Nat.cast_add, Nat.cast_one]
    rfl
  have hC : aux_husbandCount (u := u) (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) =
      ∑ i : Fin m, (((Finset.univ.erase i).filter fun j =>
        z (a j, b i) ∈ aux_husbandAddition (aux_scoreClamp (X j)) (aux_scoreClamp (Y i))).card : ℝ) := by
    unfold aux_husbandCount
    have hk : ∀ k : aux_PairIdx m, aux_bernoulliValue
        (aux_husbandAddition ((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1) k.1.2)
          ((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) k.1.1))
        ((fun e : aux_scoreOffDiagonal m u => z (f.symm e.val.1, g.symm e.val.2))
          (aux_mmEdge k.1.2 k.1.1 k.2.symm)) =
        (fun i j : Fin m => if h : i ≠ j then aux_bernoulliValue
          (aux_husbandAddition (aux_scoreClamp (X j)) (aux_scoreClamp (Y i))) (z (a j, b i)) else 0)
          k.1.1 k.1.2 := fun k => by
      simp only [dif_pos k.2]; rfl
    rw [Finset.sum_congr rfl (fun k _ => hk k)]
    refine (aux_sum_offdiag_pairs (fun i j : Fin m => if h : i ≠ j then aux_bernoulliValue
          (aux_husbandAddition (aux_scoreClamp (X j)) (aux_scoreClamp (Y i))) (z (a j, b i)) else 0)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dif_pos (Finset.ne_of_mem_erase hj).symm]
    simp only [aux_bernoulliValue, Set.indicator_apply]
  rw [hW, hC, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact_mod_cast hcount i

lemma aux_slice_dev_bound {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : κ → ι)
    (hφ : Function.Injective φ)
    (ν : ι → Measure (Bool × ℝ × ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
    (E : ι → Set (Bool × ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (R : κ → Set (Bool × ℝ × ℝ)) (hR : ∀ k, MeasurableSet (R k)) {v : ℝ} (hv : 0 < v) :
    (Measure.pi ν) (Set.univ.pi E ∩ {w | v ≤ |(∑ k, aux_bernoulliValue (R k) (w (φ k))) -
        ∑ k, (ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k)|}) ≤
      ENNReal.ofReal (2 * Real.exp (-v^2/(4*((∑ k, (ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k)) + v)))) *
        (Measure.pi ν) (Set.univ.pi E) := by
  classical
  set S := Set.univ.pi E with hSdef
  have hS : MeasurableSet S := MeasurableSet.univ_pi hE
  by_cases h0 : (Measure.pi ν) S = 0
  · have : (Measure.pi ν) (S ∩ {w | v ≤ |(∑ k, aux_bernoulliValue (R k) (w (φ k))) -
        ∑ k, (ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k)|}) = 0 :=
      measure_mono_null Set.inter_subset_left h0
    rw [this]; exact bot_le
  have hνE : ∀ i, ν i (E i) ≠ 0 := by
    intro i hi
    apply h0
    rw [hSdef, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hprob : ∀ i, IsProbabilityMeasure (ProbabilityTheory.cond (ν i) (E i)) :=
    fun i => ProbabilityTheory.cond_isProbabilityMeasure (hνE i)
  have hcond : ProbabilityTheory.cond (Measure.pi ν) S =
      Measure.pi (fun i => ProbabilityTheory.cond (ν i) (E i)) := aux_restrict_product ν E hE
  set μ' := Measure.pi (fun i => ProbabilityTheory.cond (ν i) (E i)) with hμ'
  let R'' : ι → Set (Bool × ℝ × ℝ) := fun i => if h : ∃ k, φ k = i then R h.choose else ∅
  have hR'' (k : κ) : R'' (φ k) = R k := by
    have h : ∃ k', φ k' = φ k := ⟨k, rfl⟩
    simp only [R'', dif_pos h]
    rw [hφ h.choose_spec]
  have hmeas'' (i : ι) : MeasurableSet (R'' i) := by
    by_cases h : ∃ k, φ k = i
    · simp only [R'', dif_pos h]; exact hR _
    · simp only [R'', dif_neg h]; exact MeasurableSet.empty
  have hind0 := ProbabilityTheory.iIndepFun_pi (μ := fun i => ProbabilityTheory.cond (ν i) (E i))
    (X := fun i (t : Bool × ℝ × ℝ) => aux_bernoulliValue (R'' i) t)
    (fun i => (measurable_const.indicator (hmeas'' i)).aemeasurable)
  have hind1 := hind0.precomp hφ
  let E' (k : κ) : Set (ι → Bool × ℝ × ℝ) := (fun w => w (φ k)) ⁻¹' R k
  have hE' (k : κ) : MeasurableSet (E' k) := (measurable_pi_apply (φ k)) (hR k)
  have hbv (k : κ) (w : ι → Bool × ℝ × ℝ) : aux_bernoulliValue (E' k) w = aux_bernoulliValue (R k) (w (φ k)) := by
    simp only [aux_bernoulliValue, E', Set.indicator_apply, Set.mem_preimage]
  have hind : ProbabilityTheory.iIndepFun (fun k w => aux_bernoulliValue (E' k) w) μ' := by
    refine hind1.congr (fun k => Filter.Eventually.of_forall fun w => ?_)
    show aux_bernoulliValue (R'' (φ k)) (w (φ k)) = aux_bernoulliValue (E' k) w
    rw [hbv, hR'']
  have hreal (k : κ) : μ'.real (E' k) = (ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k) := by
    simp only [Measure.real, E']
    rw [(measurePreserving_eval (fun i => ProbabilityTheory.cond (ν i) (E i)) (φ k)).measure_preimage
      (hR k).nullMeasurableSet]
  have htail := aux_bernoulli_tail μ' Finset.univ E' hE' hind hv
  simp only [hreal, hbv] at htail
  calc
    _ = (ProbabilityTheory.cond (Measure.pi ν) S) {w | v ≤ |(∑ k, aux_bernoulliValue (R k) (w (φ k))) -
        ∑ k, (ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k)|} * (Measure.pi ν) S := by
      rw [ProbabilityTheory.cond_mul_eq_inter' hS (measure_ne_top _ _)]
    _ ≤ _ := by
      rw [hcond]
      exact mul_le_mul' htail le_rfl

lemma aux_husband_addition_factor (p x y : unitInterval)
    (h : 0 < 1 - (p : ℝ) * (x : ℝ) * (y : ℝ)) :
    ProbabilityTheory.cond (aux_edgeLaw p) (aux_nonBlockingEdge (some x) (some y))
      (aux_husbandAddition x y) =
      ENNReal.ofReal ((p : ℝ) * (1-x) * y / (1-(p : ℝ)*x*y)) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let E := aux_nonBlockingEdge (some x) (some y)
  let R := aux_husbandAddition x y
  have hE : MeasurableSet E := ((measurableSet_singleton _).prod
    (measurableSet_Iio.prod measurableSet_Iio)).compl
  have hsub : R ⊆ E := by
    intro z hz hbad
    exact (not_lt_of_ge (show (x : ℝ) ≤ z.2.1 from hz.2.1)) (show z.2.1 < (x : ℝ) from hbad.2.1)
  have hmass := aux_nonblockingEdge_mass p (some x) (some y)
  change ProbabilityTheory.cond (aux_edgeLaw p) E R = _
  rw [ProbabilityTheory.cond_apply hE, Set.inter_eq_right.mpr hsub, hmass]
  have hy : aux_unitScore (Set.Iio (y : ℝ)) = ENNReal.ofReal (y : ℝ) :=
    aux_score_acceptable_mass (some y)
  have hx : aux_unitScore (Set.Ici (x : ℝ)) = ENNReal.ofReal (1-(x : ℝ)) := by
    rw [aux_unitScore, Measure.restrict_apply measurableSet_Ici,
      show Set.Ici (x : ℝ) ∩ Set.Icc 0 1 = Set.Icc (x : ℝ) 1 by
        ext t
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, x.2.1.trans h.1, h.2⟩⟩,
      Real.volume_Icc]
  have hp : (ProbabilityTheory.bernoulliMeasure true false p) {true} = ENNReal.ofReal (p : ℝ) := by
    simp [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal_of_nonneg p.2.1]; rfl
  change _ * aux_edgeLaw p (aux_husbandAddition x y) = _
  rw [aux_husbandAddition, aux_edgeLaw, Measure.prod_prod, Measure.prod_prod, hx, hy, hp]
  change (ENNReal.ofReal (1-(p : ℝ)*x*y))⁻¹ *
    (ENNReal.ofReal (p : ℝ) * (ENNReal.ofReal (1-(x : ℝ)) * ENNReal.ofReal (y : ℝ))) = _
  rw [← mul_assoc (ENNReal.ofReal (p : ℝ)), ← ENNReal.ofReal_mul p.2.1,
    ← ENNReal.ofReal_mul (mul_nonneg p.2.1 (sub_nonneg.mpr x.2.2)), mul_comm, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos h]

lemma aux_nonBlockingEdge_measurable (a b : Option unitInterval) :
    MeasurableSet (aux_nonBlockingEdge a b) :=
  ((measurableSet_singleton _).prod
    ((aux_score_acceptable_measurable a).prod (aux_score_acceptable_measurable b))).compl

lemma aux_stableSliceSet_measurable {m u : ℕ} (x y : Fin m → unitInterval)
    (e : aux_scoreEdgeIndex m u) : MeasurableSet (aux_stableSliceSet x y e) := by
  rcases e with ⟨i|i, j|j⟩
  · by_cases h : i = j
    · simp [aux_stableSliceSet, h]
    · simp only [aux_stableSliceSet, h, if_false]; exact aux_nonBlockingEdge_measurable _ _
  · exact aux_nonBlockingEdge_measurable _ _
  · exact aux_nonBlockingEdge_measurable _ _
  · exact aux_nonBlockingEdge_measurable _ _

noncomputable def aux_wifeMean {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i,
    (p : ℝ) * (x i : ℝ) * (1 - (y j : ℝ)) / (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ))

noncomputable def aux_husbandMean {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i,
    (p : ℝ) * (1 - (x j : ℝ)) * (y i : ℝ) / (1 - (p : ℝ) * (x j : ℝ) * (y i : ℝ))

lemma aux_slice_hone {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval)
    (hpos : (Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
      (Set.univ.pi (fun e => aux_stableSliceSet x y e.val)) ≠ 0) :
    ∀ i j : Fin m, i ≠ j → 0 < 1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  intro i j hij
  by_contra hle
  push_neg at hle
  apply hpos
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ (aux_mmEdge (u := u) i j hij)) ?_
  simp only [aux_mmEdge, aux_stableSliceSet, hij, if_false, aux_nonblockingEdge_mass,
    aux_effectiveScore]
  exact ENNReal.ofReal_of_nonpos hle

lemma aux_wife_slice_dev {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) {v : ℝ}
    (hv : 0 < v) :
    (Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
      (Set.univ.pi (fun e => aux_stableSliceSet x y e.val) ∩
        {off | v ≤ |aux_wifeCount x y off - aux_wifeMean p x y|}) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*(aux_wifeMean p x y + v)))) *
        (Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
          (Set.univ.pi (fun e => aux_stableSliceSet x y e.val)) := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  by_cases hpos : (Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
      (Set.univ.pi (fun e => aux_stableSliceSet x y e.val)) = 0
  · rw [measure_mono_null Set.inter_subset_left hpos]; exact bot_le
  have hone := aux_slice_hone p x y hpos
  have hinj : Function.Injective (fun k : aux_PairIdx m => (aux_mmEdge (u := u) k.1.1 k.1.2 k.2)) := by
    intro k l h
    have := congrArg (fun e : aux_scoreOffDiagonal m u => e.val) h
    simp only [aux_mmEdge, Prod.mk.injEq, Sum.inl.injEq] at this
    exact Subtype.ext (Prod.ext this.1 this.2)
  have hmean : ∑ k : aux_PairIdx m, (ProbabilityTheory.cond (aux_edgeLaw p)
      (aux_stableSliceSet x y (aux_mmEdge (u := u) k.1.1 k.1.2 k.2).val)).real
        (aux_rankAddition (x k.1.1) (y k.1.2)) = aux_wifeMean p x y := by
    unfold aux_wifeMean
    rw [← aux_sum_offdiag_pairs (fun i j => (p : ℝ) * (x i : ℝ) * (1 - (y j : ℝ)) /
      (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    have h1 : aux_stableSliceSet (m := m) (u := u) x y (aux_mmEdge (u := u) k.1.1 k.1.2 k.2).val =
        aux_nonBlockingEdge (some (x k.1.1)) (some (y k.1.2)) := by
      simp [aux_mmEdge, aux_stableSliceSet, hk]
    rw [h1, Measure.real, aux_rank_addition_factor p _ _ (hone _ _ hk)]
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (mul_nonneg p.2.1 (x _).2.1)
      (sub_nonneg.mpr (y _).2.2)) (hone _ _ hk).le)
  have hR (k : aux_PairIdx m) : MeasurableSet (aux_rankAddition (x k.1.1) (y k.1.2)) :=
    (measurableSet_singleton _).prod (measurableSet_Iio.prod measurableSet_Ici)
  have h := aux_slice_dev_bound (φ := fun k : aux_PairIdx m => aux_mmEdge (u := u) k.1.1 k.1.2 k.2)
    hinj (fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
    (fun e => aux_stableSliceSet x y e.val) (fun e => aux_stableSliceSet_measurable x y e.val)
    (fun k => aux_rankAddition (x k.1.1) (y k.1.2)) hR hv
  simp only [hmean] at h
  exact h

lemma aux_husband_slice_dev {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) {v : ℝ}
    (hv : 0 < v) :
    (Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
      (Set.univ.pi (fun e => aux_stableSliceSet x y e.val) ∩
        {off | v ≤ |aux_husbandCount x y off - aux_husbandMean p x y|}) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*(aux_husbandMean p x y + v)))) *
        (Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
          (Set.univ.pi (fun e => aux_stableSliceSet x y e.val)) := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  by_cases hpos : (Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
      (Set.univ.pi (fun e => aux_stableSliceSet x y e.val)) = 0
  · rw [measure_mono_null Set.inter_subset_left hpos]; exact bot_le
  have hone := aux_slice_hone p x y hpos
  have hinj : Function.Injective
      (fun k : aux_PairIdx m => (aux_mmEdge (u := u) k.1.2 k.1.1 k.2.symm)) := by
    intro k l h
    have := congrArg (fun e : aux_scoreOffDiagonal m u => e.val) h
    simp only [aux_mmEdge, Prod.mk.injEq, Sum.inl.injEq] at this
    exact Subtype.ext (Prod.ext this.2 this.1)
  have hmean : ∑ k : aux_PairIdx m, (ProbabilityTheory.cond (aux_edgeLaw p)
      (aux_stableSliceSet x y (aux_mmEdge (u := u) k.1.2 k.1.1 k.2.symm).val)).real
        (aux_husbandAddition (x k.1.2) (y k.1.1)) = aux_husbandMean p x y := by
    unfold aux_husbandMean
    rw [← aux_sum_offdiag_pairs (fun i j => (p : ℝ) * (1 - (x j : ℝ)) * (y i : ℝ) /
      (1 - (p : ℝ) * (x j : ℝ) * (y i : ℝ)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    have h1 : aux_stableSliceSet (m := m) (u := u) x y
        (aux_mmEdge (u := u) k.1.2 k.1.1 k.2.symm).val =
        aux_nonBlockingEdge (some (x k.1.2)) (some (y k.1.1)) := by
      simp [aux_mmEdge, aux_stableSliceSet, hk.symm]
    rw [h1, Measure.real, aux_husband_addition_factor p _ _ (hone _ _ hk.symm)]
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr (x _).2.2))
      (y _).2.1) (hone _ _ hk.symm).le)
  have hR (k : aux_PairIdx m) : MeasurableSet (aux_husbandAddition (x k.1.2) (y k.1.1)) :=
    (measurableSet_singleton _).prod (measurableSet_Ici.prod measurableSet_Iio)
  have h := aux_slice_dev_bound
    (φ := fun k : aux_PairIdx m => aux_mmEdge (u := u) k.1.2 k.1.1 k.2.symm)
    hinj (fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
    (fun e => aux_stableSliceSet x y e.val) (fun e => aux_stableSliceSet_measurable x y e.val)
    (fun k => aux_husbandAddition (x k.1.2) (y k.1.1)) hR hv
  simp only [hmean] at h
  exact h

lemma aux_stable_reference_dev {m u : ℕ} (p : unitInterval) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (D : Set (aux_stableReferenceSample m u)) (hD : MeasurableSet D) (δ : ENNReal) (hδtop : δ ≠ ⊤)
    (hδ : ∀ xy : (Fin m → ℝ) × (Fin m → ℝ), (∑ i, xy.1 i, ∑ i, xy.2 i) ∈ B →
      (Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
        ({off | (xy, ((fun _ : Fin m => true), off)) ∈ D} ∩
          Set.univ.pi (fun e => aux_stableSliceSet (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) e.val)) ≤
      δ * (Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p)
        (Set.univ.pi (fun e => aux_stableSliceSet (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) e.val))) :
    aux_stableReferenceLaw m u p (aux_stableReferenceEvent B ∩ D) ≤
      δ * aux_stableReferenceLaw m u p (aux_stableReferenceEvent B) := by
  classical
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let A := aux_bfsLaw p (ι := Fin m)
  let C := Measure.pi fun _ : aux_scoreOffDiagonal m u => aux_edgeLaw p
  let μ := Measure.pi (fun _ : Fin m => aux_unitScore)
  let S := aux_stableReferenceEvent (m := m) (u := u) B
  have hS : MeasurableSet S := aux_stable_reference_event_measurable (m := m) (u := u) hB
  change ((μ.prod μ).prod (A.prod C)) (S ∩ D) ≤ δ * ((μ.prod μ).prod (A.prod C)) S
  rw [Measure.prod_apply (hS.inter hD), Measure.prod_apply hS,
    ← lintegral_const_mul' δ _ hδtop]
  apply lintegral_mono
  intro xy
  beta_reduce
  by_cases hxy : (∑ i, xy.1 i, ∑ i, xy.2 i) ∈ B
  · have e1 : Prod.mk xy ⁻¹' S =
        aux_bfsEdgesPresent Finset.univ ×ˢ
          Set.univ.pi (fun e => aux_stableSliceSet (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) e.val) := by
      ext z
      simp [S, aux_stableReferenceEvent, hxy, aux_bfsEdgesPresent]
    have e2 : Prod.mk xy ⁻¹' (S ∩ D) =
        aux_bfsEdgesPresent Finset.univ ×ˢ ({off | (xy, ((fun _ : Fin m => true), off)) ∈ D} ∩
          Set.univ.pi (fun e => aux_stableSliceSet (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) e.val)) := by
      ext ⟨adm, off⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, S, aux_stableReferenceEvent, Set.mem_setOf_eq,
        hxy, true_and, Set.mem_prod, aux_bfsEdgesPresent, Finset.mem_univ, forall_true_left,
        Set.mem_pi, Set.mem_univ, forall_const]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have : adm = fun _ => true := funext h1
        subst this
        exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩
        have : adm = fun _ => true := funext h1
        subst this
        exact ⟨⟨h1, h2⟩, h3⟩
    rw [e1, e2, Measure.prod_prod, Measure.prod_prod]
    calc _ ≤ A (aux_bfsEdgesPresent Finset.univ) * (δ * C (Set.univ.pi (fun e =>
          aux_stableSliceSet (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) e.val))) :=
          mul_le_mul' le_rfl (hδ xy hxy)
      _ = _ := by ring
  · have e1 : Prod.mk xy ⁻¹' S = ∅ := by ext z; simp [S, aux_stableReferenceEvent, hxy]
    have e2 : Prod.mk xy ⁻¹' (S ∩ D) = ∅ := by
      rw [Set.preimage_inter, e1]; simp
    rw [e2]; simp

lemma aux_wifeTerm_bounds (p x y : unitInterval) :
    (p : ℝ)*x*(1-y) ≤ (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ∧
     (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ≤ (p : ℝ)*x := by
  have ha : 0 ≤ (p : ℝ)*x := mul_nonneg p.2.1 x.2.1
  have ha₁ : (p : ℝ)*x ≤ 1 := (mul_le_of_le_one_right p.2.1 x.2.2).trans p.2.2
  have hd : 0 ≤ 1-(p : ℝ)*x*y := by nlinarith [mul_nonneg ha y.2.1, y.2.2]
  rcases hd.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    have hy1 : (y : ℝ) = 1 := by
      by_contra hne
      have hlt : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 hne
      nlinarith [mul_le_mul_of_nonneg_right ha₁ y.2.1]
    rw [hy1]; simp only [sub_self, mul_zero]
    exact ⟨le_rfl, ha⟩
  · exact aux_rank_fraction_bounds p x y hpos

lemma aux_wifeMean_bounds {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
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
        Finset.sum_le_sum fun j hj => (aux_wifeTerm_bounds p (x i) (y j)).1
  · calc
      _ ≤ ∑ i : Fin m, ∑ _ ∈ Finset.univ.erase i, (p : ℝ)*(x i : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
          (aux_wifeTerm_bounds p (x i) (y j)).2
      _ ≤ ∑ i : Fin m, ∑ _ : Fin m, (p : ℝ)*(x i : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => mul_nonneg p.2.1 (x i).2.1)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring


lemma aux_husbandMean_eq {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    aux_husbandMean p x y = aux_wifeMean p y x := by
  unfold aux_husbandMean aux_wifeMean
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (p : ℝ) * (1 - (x j : ℝ)) * (y i : ℝ) = (p : ℝ) * (y i : ℝ) * (1 - (x j : ℝ)) by ring,
    show (p : ℝ) * (x j : ℝ) * (y i : ℝ) = (p : ℝ) * (y i : ℝ) * (x j : ℝ) by ring]

lemma aux_wifeMean_nonneg {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    0 ≤ aux_wifeMean p x y := by
  unfold aux_wifeMean
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact (mul_nonneg (mul_nonneg p.2.1 (x i).2.1) (sub_nonneg.mpr (y j).2.2)).trans
    (aux_wifeTerm_bounds p (x i) (y j)).1

lemma aux_wifeMean_le {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    aux_wifeMean p x y ≤ (p : ℝ) * (m : ℝ)^2 := by
  have h := (aux_wifeMean_bounds p x y).2
  refine h.trans ?_
  have hX : ∑ i, (x i : ℝ) ≤ m := by
    calc ∑ i, (x i : ℝ) ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => (x i).2.2
      _ = m := by simp
  have := mul_le_mul_of_nonneg_left hX (mul_nonneg p.2.1 (Nat.cast_nonneg m))
  nlinarith

def aux_refWifeDev (m u : ℕ) (p : unitInterval) (v : ℝ) : Set (aux_stableReferenceSample m u) :=
  {ζ | v ≤ |aux_wifeCount (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2) ζ.2.2 -
      aux_wifeMean p (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2)|}

def aux_refHusbandDev (m u : ℕ) (p : unitInterval) (v : ℝ) : Set (aux_stableReferenceSample m u) :=
  {ζ | v ≤ |aux_husbandCount (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2) ζ.2.2 -
      aux_husbandMean p (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2)|}

lemma aux_refDev_measurable (m u : ℕ) (p : unitInterval) (v : ℝ) :
    MeasurableSet (aux_refWifeDev m u p v) ∧ MeasurableSet (aux_refHusbandDev m u p v) := by
  classical
  have hc1 (i : Fin m) : Measurable (fun ζ : aux_stableReferenceSample m u =>
      ((aux_scoreClamp (ζ.1.1 i) : unitInterval) : ℝ)) :=
    aux_scoreClamp_measurable.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have hc2 (i : Fin m) : Measurable (fun ζ : aux_stableReferenceSample m u =>
      ((aux_scoreClamp (ζ.1.2 i) : unitInterval) : ℝ)) :=
    aux_scoreClamp_measurable.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  have hw (e : aux_scoreOffDiagonal m u) : Measurable (fun ζ : aux_stableReferenceSample m u => ζ.2.2 e) :=
    (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
  have hwm (e : aux_scoreOffDiagonal m u) : MeasurableSet {ζ : aux_stableReferenceSample m u |
      (ζ.2.2 e).1 = true} := (measurable_fst.comp (hw e)) (measurableSet_singleton true)
  have hwx (e : aux_scoreOffDiagonal m u) : Measurable (fun ζ : aux_stableReferenceSample m u =>
      (ζ.2.2 e).2.1) := measurable_fst.comp (measurable_snd.comp (hw e))
  have hwy (e : aux_scoreOffDiagonal m u) : Measurable (fun ζ : aux_stableReferenceSample m u =>
      (ζ.2.2 e).2.2) := measurable_snd.comp (measurable_snd.comp (hw e))
  have hcountW : Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_wifeCount (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2) ζ.2.2) := by
    unfold aux_wifeCount
    refine Finset.measurable_sum _ fun k _ => ?_
    have : (fun ζ : aux_stableReferenceSample m u => aux_bernoulliValue
        (aux_rankAddition ((aux_scoreClamp ∘ ζ.1.1) k.1.1) ((aux_scoreClamp ∘ ζ.1.2) k.1.2))
        (ζ.2.2 (aux_mmEdge k.1.1 k.1.2 k.2))) = fun ζ => if ((ζ.2.2 (aux_mmEdge k.1.1 k.1.2 k.2)).1 = true ∧
          (ζ.2.2 (aux_mmEdge k.1.1 k.1.2 k.2)).2.1 < ((aux_scoreClamp (ζ.1.1 k.1.1) : unitInterval) : ℝ) ∧
          ((aux_scoreClamp (ζ.1.2 k.1.2) : unitInterval) : ℝ) ≤ (ζ.2.2 (aux_mmEdge k.1.1 k.1.2 k.2)).2.2)
          then (1 : ℝ) else 0 := by
      ext ζ
      simp only [aux_bernoulliValue, Set.indicator_apply, aux_rankAddition, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Ici, Function.comp_apply]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hwm _).inter ((measurableSet_lt (hwx _) (hc1 _)).inter (measurableSet_le (hc2 _) (hwy _)))
  have hcountH : Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_husbandCount (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2) ζ.2.2) := by
    unfold aux_husbandCount
    refine Finset.measurable_sum _ fun k _ => ?_
    have : (fun ζ : aux_stableReferenceSample m u => aux_bernoulliValue
        (aux_husbandAddition ((aux_scoreClamp ∘ ζ.1.1) k.1.2) ((aux_scoreClamp ∘ ζ.1.2) k.1.1))
        (ζ.2.2 (aux_mmEdge k.1.2 k.1.1 k.2.symm))) = fun ζ => if ((ζ.2.2 (aux_mmEdge k.1.2 k.1.1 k.2.symm)).1 = true ∧
          ((aux_scoreClamp (ζ.1.1 k.1.2) : unitInterval) : ℝ) ≤ (ζ.2.2 (aux_mmEdge k.1.2 k.1.1 k.2.symm)).2.1 ∧
          (ζ.2.2 (aux_mmEdge k.1.2 k.1.1 k.2.symm)).2.2 < ((aux_scoreClamp (ζ.1.2 k.1.1) : unitInterval) : ℝ))
          then (1 : ℝ) else 0 := by
      ext ζ
      simp only [aux_bernoulliValue, Set.indicator_apply, aux_husbandAddition, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Ici, Function.comp_apply]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hwm _).inter ((measurableSet_le (hc1 _) (hwx _)).inter (measurableSet_lt (hwy _) (hc2 _)))
  have hmeanW : Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_wifeMean p (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2)) := by
    unfold aux_wifeMean
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_const.mul (hc1 i)).mul (measurable_const.sub (hc2 j))).div
      (measurable_const.sub ((measurable_const.mul (hc1 i)).mul (hc2 j)))
  have hmeanH : Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_husbandMean p (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2)) := by
    unfold aux_husbandMean
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_const.mul (measurable_const.sub (hc1 j))).mul (hc2 i)).div
      (measurable_const.sub ((measurable_const.mul (hc1 j)).mul (hc2 i)))
  exact ⟨measurableSet_le measurable_const (continuous_abs.measurable.comp (hcountW.sub hmeanW)),
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hcountH.sub hmeanH))⟩

lemma aux_dev_exponent_mono {a b v : ℝ} (hv : 0 < v) (ha : 0 ≤ a) (hab : a ≤ b) :
    2*Real.exp (-v^2/(4*(a+v))) ≤ 2*Real.exp (-v^2/(4*(b+v))) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)
  
lemma aux_ref_wife_dev (m u : ℕ) (p : unitInterval) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    {v : ℝ} (hv : 0 < v) :
    aux_stableReferenceLaw m u p (aux_stableReferenceEvent B ∩ aux_refWifeDev m u p v) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*((p : ℝ)*(m : ℝ)^2+v)))) *
        aux_stableReferenceLaw m u p (aux_stableReferenceEvent B) := by
  refine aux_stable_reference_dev p B hB _ (aux_refDev_measurable m u p v).1 _
    ENNReal.ofReal_ne_top fun xy _ => ?_
  rw [Set.inter_comm]
  refine (aux_wife_slice_dev p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) hv).trans ?_
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (aux_dev_exponent_mono hv
    (aux_wifeMean_nonneg _ _ _) (aux_wifeMean_le _ _ _))) le_rfl

lemma aux_ref_husband_dev (m u : ℕ) (p : unitInterval) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    {v : ℝ} (hv : 0 < v) :
    aux_stableReferenceLaw m u p (aux_stableReferenceEvent B ∩ aux_refHusbandDev m u p v) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*((p : ℝ)*(m : ℝ)^2+v)))) *
        aux_stableReferenceLaw m u p (aux_stableReferenceEvent B) := by
  refine aux_stable_reference_dev p B hB _ (aux_refDev_measurable m u p v).2 _
    ENNReal.ofReal_ne_top fun xy _ => ?_
  rw [Set.inter_comm]
  refine (aux_husband_slice_dev p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) hv).trans ?_
  rw [aux_husbandMean_eq]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (aux_dev_exponent_mono hv
    (aux_wifeMean_nonneg _ _ _) (aux_wifeMean_le _ _ _))) le_rfl

lemma aux_raw_ref_map (n : ℕ) (p : unitInterval) (M : PartialMatching n) :
    ∃ f g : Fin n ≃ Fin M.pairs.card ⊕ Fin (n - M.pairs.card),
      (∀ a b, (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i) ∧
      MeasurePreserving
        (fun z : (Fin n × Fin n → Bool × ℝ × ℝ) =>
          aux_stableReferenceFromEdges (fun e => z (f.symm e.1, g.symm e.2)))
        (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p)
        (aux_stableReferenceLaw M.pairs.card (n - M.pairs.card) p) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  let m := M.pairs.card
  let u := n-m
  obtain ⟨f,g,hlabels⟩ := aux_matching_sum_labels M
  refine ⟨f, g, hlabels, ?_⟩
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
  exact (aux_stableReference_from_edges_law m u p).comp hG

lemma aux_pairs_sum_eq {n m u : ℕ} (M : PartialMatching n) (f g : Fin n ≃ Fin m ⊕ Fin u)
    (hlabel : ∀ a b, (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i)
    (h : Fin n × Fin n → ℝ) :
    ∑ e ∈ M.pairs, h e = ∑ i : Fin m, h (f.symm (.inl i), g.symm (.inl i)) := by
  classical
  let em : Fin m ↪ Fin n × Fin n :=
    ⟨fun i => (f.symm (.inl i), g.symm (.inl i)),
      fun i j he => Sum.inl_injective (f.symm.injective (congrArg Prod.fst he))⟩
  have he : M.pairs = Finset.univ.map em := by
    ext ⟨a',b'⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hh
      obtain ⟨i,hf,hg⟩ := (hlabel a' b').mp hh
      exact ⟨i, Prod.ext (f.symm_apply_eq.mpr hf.symm) (g.symm_apply_eq.mpr hg.symm)⟩
    · rintro ⟨i,hi⟩
      rw [← hi]
      exact (hlabel _ _).mpr ⟨i, f.apply_symm_apply _, g.apply_symm_apply _⟩
  rw [he, Finset.sum_map]
  rfl

lemma aux_raw_stable_dev_le_ref {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hBreg : ∀ xy ∈ B, (p : ℝ) * xy.1 * xy.2 ≤ 2*n)
    {w : ℝ} (hw : 4*(n : ℝ) < w) :
    (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p)
      (aux_rawStableEvent M B ∩ {z | w ≤ |(totalWifeRank (aux_marketFromEdgeScores z).1
        (aux_marketFromEdgeScores z).2 M : ℝ) - (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1|}) ≤
      aux_stableReferenceLaw M.pairs.card (n - M.pairs.card) p
        (aux_stableReferenceEvent B ∩ aux_refWifeDev M.pairs.card (n - M.pairs.card) p (w - 4*n)) := by
  classical
  obtain ⟨f, g, hlabels, hF⟩ := aux_raw_ref_map n p M
  have h := (aux_stable_reference_event_measurable (m := M.pairs.card) (u := n - M.pairs.card) hB).inter
    (aux_refDev_measurable M.pairs.card (n - M.pairs.card) p (w - 4*n)).1
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [aux_market_edge_scores_ae n p] with z hZ hz
  refine ⟨aux_stable_reference_contains M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz.1, ?_⟩
  have hM := hz.1.1
  have hWf := aux_wife_rank_formula M f g hlabels z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hM
  have hXs := aux_pairs_sum_eq M f g hlabels (fun e => (z e).2.1)
  have hYs := aux_pairs_sum_eq M f g hlabels (fun e => (z e).2.2)
  change w - 4*n ≤ |aux_wifeCount (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) -
      aux_wifeMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)|
  have hbnd := aux_wifeMean_bounds p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
    (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
  have hcx : ∑ i : Fin M.pairs.card, (((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.1 := by
    rw [hXs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact aux_scoreClamp_eq (hZ.1.2 _ _)
  have hcy : ∑ i : Fin M.pairs.card, (((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.2 := by
    rw [hYs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact aux_scoreClamp_eq (hZ.2.2 _ _)
  dsimp only at hbnd
  rw [hcx, hcy] at hbnd
  have hbnd' : (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.1) - (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.1) -
      (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.1) * (∑ e ∈ M.pairs, (z e).2.2) ≤
      aux_wifeMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ∧
      aux_wifeMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ≤
        (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.1) := hbnd
  set cnt := aux_wifeCount (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) with hcnt
  set μ := aux_wifeMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) with hμ
  set Xs := ∑ e ∈ M.pairs, (z e).2.1 with hXsd
  set Ys := ∑ e ∈ M.pairs, (z e).2.2 with hYsd
  have hXsm : Xs ≤ M.pairs.card := by
    rw [hXs]
    calc _ ≤ ∑ _i : Fin M.pairs.card, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hZ.1.2 _ _).2
      _ = _ := by simp
  have hXs0 : 0 ≤ Xs := by rw [hXsd]; exact Finset.sum_nonneg fun e _ => (hZ.1.2 e.1 e.2).1
  have hmn : (M.pairs.card : ℝ) ≤ n := by exact_mod_cast aux_matching_size_le M
  have hreg : (p : ℝ) * Xs * Ys ≤ 2*n := hBreg _ hz.1.2
  have hp0 := p.2.1
  have hp1 := p.2.2
  have hpX : (p : ℝ) * Xs ≤ n := (mul_le_of_le_one_left hXs0 hp1).trans (hXsm.trans hmn)
  have hW : w ≤ |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
      (p : ℝ) * M.pairs.card * Xs| := hz.2
  rw [hWf] at hW
  by_contra hcon
  push_neg at hcon
  have ht : |(M.pairs.card : ℝ) + cnt - (p : ℝ) * M.pairs.card * Xs| < w := by
    rw [abs_lt] at hcon ⊢
    constructor <;> nlinarith [hbnd'.1, hbnd'.2, hcon.1, hcon.2, hreg, hpX, hXsm, hmn, Nat.cast_nonneg (α := ℝ) M.pairs.card]
  exact absurd hW (not_le.mpr ht)

lemma aux_raw_stable_husband_dev_le_ref {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hBreg : ∀ xy ∈ B, (p : ℝ) * xy.1 * xy.2 ≤ 2*n)
    {w : ℝ} (hw : 4*(n : ℝ) < w) :
    (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p)
      (aux_rawStableEvent M B ∩ {z | w ≤ |(totalHusbandRank (aux_marketFromEdgeScores z).1
        (aux_marketFromEdgeScores z).2 M : ℝ) - (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|}) ≤
      aux_stableReferenceLaw M.pairs.card (n - M.pairs.card) p
        (aux_stableReferenceEvent B ∩ aux_refHusbandDev M.pairs.card (n - M.pairs.card) p (w - 4*n)) := by
  classical
  obtain ⟨f, g, hlabels, hF⟩ := aux_raw_ref_map n p M
  have h := (aux_stable_reference_event_measurable (m := M.pairs.card) (u := n - M.pairs.card) hB).inter
    (aux_refDev_measurable M.pairs.card (n - M.pairs.card) p (w - 4*n)).2
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [aux_market_edge_scores_ae n p] with z hZ hz
  refine ⟨aux_stable_reference_contains M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz.1, ?_⟩
  have hM := hz.1.1
  have hWf := aux_husband_rank_formula M f g hlabels z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hM
  have hXs := aux_pairs_sum_eq M f g hlabels (fun e => (z e).2.1)
  have hYs := aux_pairs_sum_eq M f g hlabels (fun e => (z e).2.2)
  change w - 4*n ≤ |aux_husbandCount (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) -
      aux_husbandMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)|
  have hbnd := aux_wifeMean_bounds p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
    (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
  have hcx : ∑ i : Fin M.pairs.card, (((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.1 := by
    rw [hXs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact aux_scoreClamp_eq (hZ.1.2 _ _)
  have hcy : ∑ i : Fin M.pairs.card, (((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.2 := by
    rw [hYs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact aux_scoreClamp_eq (hZ.2.2 _ _)
  dsimp only at hbnd
  rw [hcx, hcy] at hbnd
  have hbnd' : (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.2) - (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.2) -
      (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.2) * (∑ e ∈ M.pairs, (z e).2.1) ≤
      aux_husbandMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ∧
      aux_husbandMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ≤
        (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.2) := by
    rw [aux_husbandMean_eq]; exact hbnd
  set cnt := aux_husbandCount (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) with hcnt
  set μ := aux_husbandMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) with hμ
  set Xs := ∑ e ∈ M.pairs, (z e).2.1 with hXsd
  set Ys := ∑ e ∈ M.pairs, (z e).2.2 with hYsd
  have hXsm : Xs ≤ M.pairs.card := by
    rw [hXs]
    calc _ ≤ ∑ _i : Fin M.pairs.card, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hZ.1.2 _ _).2
      _ = _ := by simp
  have hXs0 : 0 ≤ Xs := by rw [hXsd]; exact Finset.sum_nonneg fun e _ => (hZ.1.2 e.1 e.2).1
  have hYsm : Ys ≤ M.pairs.card := by
    rw [hYs]
    calc _ ≤ ∑ _i : Fin M.pairs.card, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hZ.2.2 _ _).2
      _ = _ := by simp
  have hYs0 : 0 ≤ Ys := by rw [hYsd]; exact Finset.sum_nonneg fun e _ => (hZ.2.2 e.2 e.1).1
  have hmn : (M.pairs.card : ℝ) ≤ n := by exact_mod_cast aux_matching_size_le M
  have hreg : (p : ℝ) * Xs * Ys ≤ 2*n := hBreg _ hz.1.2
  have hp0 := p.2.1
  have hp1 := p.2.2
  have hpX : (p : ℝ) * Ys ≤ n := (mul_le_of_le_one_left hYs0 hp1).trans (hYsm.trans hmn)
  have hW : w ≤ |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
      (p : ℝ) * M.pairs.card * Ys| := hz.2
  rw [hWf] at hW
  by_contra hcon
  push_neg at hcon
  have ht : |(M.pairs.card : ℝ) + cnt - (p : ℝ) * M.pairs.card * Ys| < w := by
    rw [abs_lt] at hcon ⊢
    constructor <;> nlinarith [hbnd'.1, hbnd'.2, hcon.1, hcon.2, hreg, hpX, hYsm, hmn, Nat.cast_nonneg (α := ℝ) M.pairs.card]
  exact absurd hW (not_le.mpr ht)

lemma aux_unshifted_mono (p : unitInterval) (d u : ℕ) {B B' : Set (ℝ × ℝ)} (h : B ⊆ B') :
    aux_unshiftedIntegral d u p B ≤ aux_unshiftedIntegral d u p B' := by
  unfold aux_unshiftedIntegral
  apply lintegral_mono; intro a
  apply lintegral_mono; intro b
  apply mul_le_mul' (mul_le_mul' (mul_le_mul' _ le_rfl) le_rfl) le_rfl
  exact Set.indicator_le_indicator_of_subset h (fun _ => zero_le') _

lemma aux_dev_moment (p : unitInterval) (hp : 0 < (p : ℝ)) (n d : ℕ) (hn : d+1 ≤ n)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    (E : Set ℝ) (hE : MeasurableSet E) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (hBE : B ⊆ {xy | (p : ℝ)*(xy.1+((n-(d+1) : ℕ) : ℝ))*(xy.2+((n-(d+1) : ℕ) : ℝ)) ∈ E})
    (Ev : {M : PartialMatching n // M.pairs.card = d+1} → Set (Fin n × Fin n → Bool × ℝ × ℝ))
    (δ : ENNReal)
    (hEv : ∀ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p) (Ev M) ≤
        δ * aux_stableReferenceLaw M.val.pairs.card (n - M.val.pairs.card) p (aux_stableReferenceEvent B)) :
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p) (Ev M)) ≤
      δ * (((n.choose (n-(d+1)) : ENNReal)^2 * ((d+1 : ℕ) : ENNReal)) *
        ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2), aux_logGammaWeight (p := (p : ℝ)) (d+1) n z) := by
  classical
  let u := n-(d+1)
  have hu : d+1+u = n := Nat.add_sub_of_le hn
  let BE : Set (ℝ × ℝ) := {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E}
  have hfac : ((d+1).factorial : ENNReal)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹) =
      ((d+1 : ℕ) : ENNReal) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have h1 := aux_integral_shifted_per_matching p hp d u n hu E hE
  have h2 := aux_unshifted_mono p d u hBE
  calc
    _ ≤ ∑ _M : {M : PartialMatching n // M.pairs.card = d+1},
        δ * (ENNReal.ofReal (p : ℝ)^(d+1) * aux_unshiftedIntegral d u p B) := by
      apply Finset.sum_le_sum
      intro M _
      have h := hEv M
      rw [M.2] at h
      exact h.trans (mul_le_mul' le_rfl (aux_stable_reference_integral_bound p d u B hB))
    _ = δ * (((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
          (ENNReal.ofReal (p : ℝ)^(d+1) * aux_unshiftedIntegral d u p B)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, aux_matching_count,
        Nat.choose_symm hn, pow_two, Nat.cast_mul, Nat.cast_mul]
      ring
    _ ≤ δ * (((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * aux_shiftedIntegral d u n p E)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl ((mul_le_mul' le_rfl h2).trans h1))
    _ ≤ δ * (((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
            aux_logGammaWeight (p := (p : ℝ)) (d+1) n z)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (aux_shiftedIntegral_le_logGamma d u n p E)))
    _ = _ := by
      rw [← hfac]; ring

lemma aux_two_ofReal (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (2*x) + ENNReal.ofReal (2*x) = ENNReal.ofReal (2*(2*x)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

def aux_rankRegion (p : unitInterval) (n m : ℕ) : Set (ℝ × ℝ) :=
  {xy | 0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧
    (p : ℝ)*(xy.1+((n-m : ℕ) : ℝ))*(xy.2+((n-m : ℕ) : ℝ)) ≤ (1+1/2)*(m : ℝ)}

lemma aux_rankRegion_measurable (p : unitInterval) (n m : ℕ) :
    MeasurableSet (aux_rankRegion p n m) := by
  have h1 : Measurable (fun xy : ℝ × ℝ => (p : ℝ)*(xy.1+((n-m : ℕ) : ℝ))*(xy.2+((n-m : ℕ) : ℝ))) := by
    fun_prop
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le h1 measurable_const))

lemma aux_rank_abs_term (p : unitInterval) (hp : 0 < (p : ℝ)) {n d : ℕ} (hn : d+1 ≤ n)
    (hn2 : n ≤ 2*(d+1)) (hd : 3 ≤ d)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    {w : ℝ} (hw : 4*(n : ℝ) < w) :
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p)
        ((aux_rawStableEvent M.val (aux_rankRegion p n (d+1)) ∩
          {z | w ≤ |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.1|}) ∪
         (aux_rawStableEvent M.val (aux_rankRegion p n (d+1)) ∩
          {z | w ≤ |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.2|}))) ≤
      ENNReal.ofReal (2*(2*Real.exp (-(w-4*n)^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+(w-4*n)))))) *
        (((n.choose (n-(d+1)) : ENNReal)^2 * ((d+1 : ℕ) : ENNReal)) *
          ENNReal.ofReal (aux_logGammaMassConstant * Real.log (n : ℝ))) := by
  classical
  have hv : 0 < w - 4*n := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hBreg : ∀ xy ∈ aux_rankRegion p n (d+1), (p : ℝ) * xy.1 * xy.2 ≤ 2*n := by
    rintro ⟨x, y⟩ ⟨hx, hy, hz⟩
    have hu : (0 : ℝ) ≤ ((n-(d+1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmle : ((d+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have hp0 := hp.le
    show (p : ℝ) * x * y ≤ 2*n
    nlinarith [mul_nonneg (mul_nonneg hp0 hx) hu, mul_nonneg (mul_nonneg hp0 hu) hy,
      mul_nonneg (mul_nonneg hp0 hu) hu]
  have hmeas := aux_rankRegion_measurable p n (d+1)
  refine (aux_dev_moment p hp n d hn (Set.Iic ((1+1/2)*((d+1 : ℕ) : ℝ))) measurableSet_Iic
    (aux_rankRegion p n (d+1)) hmeas (fun xy hxy => hxy.2.2) _
    (ENNReal.ofReal (2*(2*Real.exp (-(w-4*n)^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+(w-4*n))))))) ?_).trans ?_
  · intro M
    have h1 := aux_raw_stable_dev_le_ref p M.val _ hmeas hBreg hw
    have h2 := aux_raw_stable_husband_dev_le_ref p M.val _ hmeas hBreg hw
    have hmc : M.val.pairs.card = d+1 := M.2
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have hW := aux_ref_wife_dev M.val.pairs.card (n - M.val.pairs.card) p (aux_rankRegion p n (d+1)) hmeas hv
    have hH := aux_ref_husband_dev M.val.pairs.card (n - M.val.pairs.card) p (aux_rankRegion p n (d+1)) hmeas hv
    rw [hmc] at hW hH ⊢
    refine (add_le_add hW hH).trans_eq ?_
    rw [← add_mul, aux_two_ofReal _ (Real.exp_nonneg _)]
  · refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ((lintegral_mono_set Set.inter_subset_right).trans ?_))
    exact aux_log_gamma_mass_bound (m := d+1) (n := n) (by omega) (by omega) ⟨hp, p.2.2⟩

lemma aux_rank_abs_subset {n : ℕ} (hn : 0 < n) (p : unitInterval) (w : ℝ)
    (hh : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) →
        n ≤ 2*M.pairs.card)
    (z : aux_rawMarketSample n)
    (hZ : (∀ i j, (z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j i, (z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1))
    (hz : ∃ M : PartialMatching n,
      IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
      (w ≤ |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
          (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1| ∨
       w ≤ |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
          (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|)) :
    z ∈ (aux_largeRawUnmatched n p ∪ aux_stableScoreTailEvent n p (1/2)) ∪
      ⋃ m ∈ aux_deficitWindow n p, ⋃ M : {M : PartialMatching n // M.pairs.card = m},
        ((aux_rawStableEvent M.val (aux_rankRegion p n m) ∩
          {z | w ≤ |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.1|}) ∪
         (aux_rawStableEvent M.val (aux_rankRegion p n m) ∩
          {z | w ≤ |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.2|})) := by
  obtain ⟨M, hM, hdev⟩ := hz
  by_cases h : z ∈ aux_largeRawUnmatched n p
  · exact Or.inl (Or.inl h)
  have hu : ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) := by
    by_contra! ha
    exact h ⟨M, hM, ha⟩
  have hm := hh M hu
  have hm_le := aux_matching_size_le M
  have hwin : M.pairs.card ∈ aux_deficitWindow n p := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, hm, hu⟩
  by_cases hzr : (p : ℝ)*(∑ e ∈ M.pairs, (z e).2.1+(n-M.pairs.card : ℕ))*
      (∑ e ∈ M.pairs, (z e).2.2+(n-M.pairs.card : ℕ)) ≤ (1+1/2)*(M.pairs.card : ℝ)
  · have hX : 0 ≤ ∑ e ∈ M.pairs, (z e).2.1 := Finset.sum_nonneg fun e _ => (hZ.1 e.1 e.2).1
    have hY : 0 ≤ ∑ e ∈ M.pairs, (z e).2.2 := Finset.sum_nonneg fun e _ => (hZ.2 e.2 e.1).1
    refine Or.inr (Set.mem_iUnion.mpr ⟨M.pairs.card, Set.mem_iUnion.mpr ⟨hwin,
      Set.mem_iUnion.mpr ⟨⟨M, rfl⟩, ?_⟩⟩⟩)
    rcases hdev with hd | hd
    · exact Or.inl ⟨⟨hM, hX, hY, hzr⟩, hd⟩
    · exact Or.inr ⟨⟨hM, hX, hY, hzr⟩, hd⟩
  · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨M.pairs.card, Set.mem_iUnion.mpr ⟨⟨M, rfl⟩, ?_⟩⟩))
    exact ⟨hM, Or.inl (not_le.mp hzr)⟩

lemma aux_rank_abs_exponent {a n s K : ℝ} (ha : 0 < a) (hn : 0 < n) (hs : a/2 ≤ s)
    (hs2 : 4 ≤ (a/2)*s) (hK : K ≤ n*s^2) (hK0 : 0 ≤ K) :
    (a^2/32)*n ≤ (a*n*s-4*n)^2/(4*(K+(a*n*s-4*n))) := by
  set v := a*n*s-4*n with hv
  have hv0 : (a/2)*n*s ≤ v := by
    rw [hv]; nlinarith [mul_le_mul_of_nonneg_left hs2 hn.le]
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hvpos : 0 < v := lt_of_lt_of_le (by positivity) hv0
  rw [le_div_iff₀ (by positivity)]
  have h1 : 0 ≤ (v - (a/2)*n*s) * (v + (a/2)*n*s - (a^2/8)*n) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_pos ha hn, mul_le_mul_of_nonneg_left hs ha.le]
  have h2 : 0 ≤ a^2*n^2*s*(2*s-a) := by
    apply mul_nonneg (by positivity); linarith
  nlinarith [mul_le_mul_of_nonneg_left hK (show 0 ≤ (a^2/8)*n by positivity)]

lemma aux_rank_absolute_n (n : ℕ) (hn : 8 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ)) {a : ℝ}
    (ha : 0 < a) (hs : a/2 ≤ Real.sqrt ((p : ℝ)*n))
    (hs2 : 4 ≤ (a/2)*Real.sqrt ((p : ℝ)*n))
    (hhalf : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) → n ≤ 2*M.pairs.card)
    (hchoose : ∀ m ∈ aux_deficitWindow n p,
      ((n.choose (n-m) : ℕ) : ℝ)^2 ≤ Real.exp ((a^2/64)*n)) :
    aux_rawMarketLaw n p {z : aux_rawMarketSample n | ∃ M : PartialMatching n,
      IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
      (a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) ≤
          |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
            (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1| ∨
       a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) ≤
          |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
            (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|)} ≤
      (aux_rawMarketLaw n p (aux_largeRawUnmatched n p) +
        aux_rawMarketLaw n p (aux_stableScoreTailEvent n p (1/2))) +
      ENNReal.ofReal (8*aux_logGammaMassConstant*(n : ℝ)^3*Real.exp (-(a^2/64)*n)) := by
  classical
  have : Finite (PartialMatching n) := (aux_model_finite n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  set w := a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) with hw
  set s := Real.sqrt ((p : ℝ)*n) with hsdef
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hsq : s^2 = (p : ℝ)*n := Real.sq_sqrt (by positivity)
  have hw4 : 4*(n : ℝ) < w := by
    rw [hw]; nlinarith [mul_le_mul_of_nonneg_left hs2 hnR.le]
  set S := aux_deficitWindow n p with hS
  have hterm (m : ℕ) (hm : m ∈ S) :
      (∑ M : {M : PartialMatching n // M.pairs.card = m},
        aux_rawMarketLaw n p ((aux_rawStableEvent M.val (aux_rankRegion p n m) ∩
          {z | w ≤ |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.1|}) ∪
         (aux_rawStableEvent M.val (aux_rankRegion p n m) ∩
          {z | w ≤ |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.2|}))) ≤
      ENNReal.ofReal (4*(n : ℝ)*(aux_logGammaMassConstant*Real.log (n : ℝ))*Real.exp (-(a^2/64)*n)) := by
    obtain ⟨hmr, hm0, hmhalf, hmu⟩ := Finset.mem_filter.mp hm
    have hmn : m ≤ n := by have := Finset.mem_range.mp hmr; omega
    obtain ⟨d, rfl⟩ : ∃ d, m = d+1 := ⟨m-1, by omega⟩
    have h1 := aux_rank_abs_term p hp (n := n) (d := d) hmn hmhalf (by omega) hw4
    refine h1.trans ?_
    set v := w - 4*(n : ℝ) with hv
    have hmR : ((d+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
    have hK : (p : ℝ)*((d+1 : ℕ) : ℝ)^2 ≤ (n : ℝ)*s^2 := by
      rw [hsq]
      have : ((d+1 : ℕ) : ℝ)^2 ≤ (n : ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmR 2
      nlinarith [mul_le_mul_of_nonneg_left this hp.le]
    have hexp := aux_rank_abs_exponent (a := a) (n := (n : ℝ)) (s := s) (K := (p : ℝ)*((d+1 : ℕ) : ℝ)^2)
      ha hnR hs hs2 hK (by positivity)
    have hvdef : a*(n : ℝ)*s - 4*n = v := by rw [hv, hw]; ring
    rw [hvdef] at hexp
    have hdelta : ENNReal.ofReal (2*(2*Real.exp (-v^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+v))))) ≤
        ENNReal.ofReal (2*(2*Real.exp (-((a^2/32)*n)))) := by
      apply ENNReal.ofReal_le_ofReal
      have : -v^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+v)) ≤ -((a^2/32)*n) := by
        rw [neg_div]; exact neg_le_neg hexp
      nlinarith [Real.exp_le_exp.mpr this]
    have hC : ((n.choose (n-(d+1)) : ℕ) : ENNReal)^2 ≤ ENNReal.ofReal (Real.exp ((a^2/64)*n)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hchoose _ hm)
    have hmE : ((d+1 : ℕ) : ENNReal) ≤ ENNReal.ofReal (n : ℝ) := by
      rw [ENNReal.ofReal_natCast]; exact_mod_cast hmn
    calc
      _ ≤ ENNReal.ofReal (2*(2*Real.exp (-((a^2/32)*n)))) *
          ((ENNReal.ofReal (Real.exp ((a^2/64)*n)) * ENNReal.ofReal (n : ℝ)) *
            ENNReal.ofReal (aux_logGammaMassConstant * Real.log (n : ℝ))) :=
        mul_le_mul' hdelta (mul_le_mul' (mul_le_mul' hC hmE) le_rfl)
      _ = ENNReal.ofReal (2*(2*Real.exp (-((a^2/32)*n))) * ((Real.exp ((a^2/64)*n) * n) *
            (aux_logGammaMassConstant * Real.log (n : ℝ)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
        congr 1
        have : Real.exp (-((a^2/32)*n)) * Real.exp ((a^2/64)*n) = Real.exp (-(a^2/64)*n) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = 4*(n : ℝ)*(aux_logGammaMassConstant*Real.log (n : ℝ)) *
              (Real.exp (-((a^2/32)*n)) * Real.exp ((a^2/64)*n)) := by ring
          _ = _ := by rw [this]
  set U : Set (aux_rawMarketSample n) := ((aux_largeRawUnmatched n p ∪ aux_stableScoreTailEvent n p (1/2)) ∪
      ⋃ m ∈ S, ⋃ M : {M : PartialMatching n // M.pairs.card = m},
        ((aux_rawStableEvent M.val (aux_rankRegion p n m) ∩
          {z | w ≤ |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.1|}) ∪
         (aux_rawStableEvent M.val (aux_rankRegion p n m) ∩
          {z | w ≤ |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.2|}))) with hU
  have hsub : {z : aux_rawMarketSample n | ∃ M : PartialMatching n,
      IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
      (w ≤ |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
            (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1| ∨
       w ≤ |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
            (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|)} ≤ᵐ[aux_rawMarketLaw n p] U := by
    filter_upwards [aux_market_edge_scores_ae n p] with z hZ hzs
    exact aux_rank_abs_subset (by omega) p w hhalf z ⟨hZ.1.2, hZ.2.2⟩ hzs
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_))
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ S, ENNReal.ofReal (4*(n : ℝ)*(aux_logGammaMassConstant*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n)) := Finset.sum_le_sum fun m hm =>
      (measure_iUnion_fintype_le _ _).trans (hterm m hm)
    _ = (S.card : ENNReal) * ENNReal.ofReal (4*(n : ℝ)*(aux_logGammaMassConstant*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n+1 : ℕ) : ENNReal) * ENNReal.ofReal (4*(n : ℝ)*(aux_logGammaMassConstant*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n)) := by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast (show S.card ≤ n+1 by
        rw [hS]; unfold aux_deficitWindow
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    _ = ENNReal.ofReal (((n : ℝ)+1) * (4*(n : ℝ)*(aux_logGammaMassConstant*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n))) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hlog : Real.log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos hnR).trans (by linarith)
      have hn1 : (n : ℝ)+1 ≤ 2*n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
      have he := Real.exp_nonneg (-(a^2/64)*n)
      calc _ ≤ (2*(n : ℝ)) * (4*(n : ℝ)*(aux_logGammaMassConstant*(n : ℝ))*Real.exp (-(a^2/64)*n)) := by
            apply mul_le_mul hn1 _ (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_right _ he
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hA) (by positivity)
        _ = _ := by ring

lemma aux_rank_absolute {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => aux_rawMarketLaw (ns i) (p i) {z : aux_rawMarketSample (ns i) |
      ∃ M : PartialMatching (ns i),
        IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
        (a*((ns i : ℝ)*Real.sqrt ((p i : ℝ)*(ns i : ℝ))) ≤
            |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
              (p i : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1| ∨
         a*((ns i : ℝ)*Real.sqrt ((p i : ℝ)*(ns i : ℝ))) ≤
            |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
              (p i : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|)}) atTop (𝓝 0) := by
  have h₀ := aux_raw_unmatched_limit hns p hc
  have h₁ := aux_shifted_concentration hns p hc (θ := 1/2) (by norm_num) (by norm_num)
  have ha2 : 0 < a^2/64 := by positivity
  have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
  have hlim := ((aux_nat_pow_mul_exp_neg_tendsto (a^2/64) ha2 3).comp hns).const_mul
    (8*aux_logGammaMassConstant)
  have hG : Tendsto (fun i => ENNReal.ofReal (8*aux_logGammaMassConstant*(ns i : ℝ)^3*
      Real.exp (-(a^2/64)*(ns i : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_assoc] using ENNReal.tendsto_ofReal hlim
  have hsum := (h₀.add h₁).add hG
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 8,
    hc.eventually_ge_atTop ((a/2)^2 + (8/a)^2 + 1), aux_unmatched_half_eventually p hc,
    aux_deficitWindow_choose_eventually hns p hc (a^2/64) ha2] with i hni hci hhalf hch
  have hcpos : 0 < (p i : ℝ)*(ns i : ℝ) := by
    have : (0 : ℝ) < (a/2)^2 + (8/a)^2 + 1 := by positivity
    linarith
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left hcpos (Nat.cast_nonneg _)
  have hs : a/2 ≤ Real.sqrt ((p i : ℝ)*(ns i : ℝ)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (8/a)])
  have hs2 : 4 ≤ (a/2)*Real.sqrt ((p i : ℝ)*(ns i : ℝ)) := by
    have h8 : 8/a ≤ Real.sqrt ((p i : ℝ)*(ns i : ℝ)) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a/2)])
    have : 8 ≤ a * Real.sqrt ((p i : ℝ)*(ns i : ℝ)) := by
      rwa [div_le_iff₀ ha, mul_comm] at h8
    linarith
  exact aux_rank_absolute_n (ns i) hni (p i) hp ha hs hs2 hhalf hch

lemma aux_sqrt_cube (p n : ℝ) (hn : 0 ≤ n) (hp : 0 ≤ p) :
    Real.sqrt (p * n^3) = n * Real.sqrt (p * n) := by
  rw [show p * n^3 = n^2 * (p * n) by ring, Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn]

lemma aux_below_endpoint {C : ℝ} (hC : 0 < C) (hC' : C < 9/4) :
    ∃ a : ℝ, 0 < a ∧ ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ (p : ∀ i, unitInterval),
      Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop →
      (∀ᶠ i in atTop, (p i : ℝ)*(ns i : ℝ) ≤ C*(Real.log (ns i))^2) →
      Tendsto (fun i => marketLaw (ns i) (p i)
        {ω | ∃ M : PartialMatching (ns i), IsPartialStable ω.1 ω.2 M ∧
          max |(totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p i : ℝ) * (ns i : ℝ)^3) - 3/2|
            |(totalHusbandRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p i : ℝ) * (ns i : ℝ)^3) - (3/2 : ℝ)⁻¹| ≤ a})
        atTop (𝓝 0) := by
  obtain ⟨h, v, hh, hv, hh', hαβ, hαC⟩ := aux_below_constants hC hC'
  refine ⟨h/2, half_pos hh, ?_⟩
  intro ns hns p hc hcC
  have h₀ := aux_raw_unmatched_limit hns p hc
  have h₁ := aux_rank_absolute hns p hc (a := h/2) (half_pos hh)
  have h₂ := aux_below_expected_bad hns p hc hC hcC hh hh' hv hαβ hαC
  have hsum := (h₀.add h₁).add h₂
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 1, hc.eventually_ge_atTop 1,
    aux_unmatched_half_eventually p hc] with i hni hci hhalf
  have hcpos : (0 : ℝ) < (p i : ℝ)*(ns i : ℝ) := by linarith
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left hcpos (Nat.cast_nonneg _)
  have hnR : (0 : ℝ) < ns i := by exact_mod_cast (show 0 < ns i by omega)
  rw [← (aux_market_from_edge_scores_law (ns i) (p i)).measure_preimage
    MeasurableSet.of_discrete.nullMeasurableSet]
  set A := aux_largeRawUnmatched (ns i) (p i) with hA
  set Bk := {z : aux_rawMarketSample (ns i) | ∃ M : PartialMatching (ns i),
      IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
      (h/2*((ns i : ℝ)*Real.sqrt ((p i : ℝ)*(ns i : ℝ))) ≤
          |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
            (p i : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1| ∨
       h/2*((ns i : ℝ)*Real.sqrt ((p i : ℝ)*(ns i : ℝ))) ≤
          |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
            (p i : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|)} with hBk
  set Cb := {z : aux_rawMarketSample (ns i) | ∃ M : PartialMatching (ns i),
      IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
        ns i ≤ 2*M.pairs.card ∧
        (3/2-h)*(ns i : ℝ)/Real.sqrt ((p i : ℝ)*(ns i)) ≤ ∑ e ∈ M.pairs, (z e).2.1 ∧
        ((3/2 : ℝ)⁻¹-h)*(ns i : ℝ)/Real.sqrt ((p i : ℝ)*(ns i)) ≤ ∑ e ∈ M.pairs, (z e).2.2} with hCb
  have hsub : (aux_marketFromEdgeScores ⁻¹' {ω : Profile (ns i) × Admissibility (ns i) |
      ∃ M : PartialMatching (ns i), IsPartialStable ω.1 ω.2 M ∧
        max |(totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p i : ℝ) * (ns i : ℝ)^3) - 3/2|
          |(totalHusbandRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p i : ℝ) * (ns i : ℝ)^3) - (3/2 : ℝ)⁻¹| ≤
            h/2}) ≤ᵐ[aux_rawMarketLaw (ns i) (p i)] ((A ∪ Bk) ∪ Cb : Set _) := by
    filter_upwards [aux_market_edge_scores_ae (ns i) (p i)] with z hZ hzs
    obtain ⟨M, hM, hend⟩ := hzs
    by_cases hlarge : z ∈ A
    · exact Or.inl (Or.inl hlarge)
    have hu : ((ns i - M.pairs.card : ℕ) : ℝ) ≤ (ns i : ℝ)*((p i : ℝ)*(ns i))^(-(1/4 : ℝ)) := by
      by_contra! ha
      exact hlarge ⟨M, hM, ha⟩
    have hm := hhalf M hu
    by_cases hrank : z ∈ Bk
    · exact Or.inl (Or.inr hrank)
    refine Or.inr ⟨M, hM, hm, ?_⟩
    simp only [hBk, Set.mem_setOf_eq, not_exists, not_and, not_or, not_le] at hrank
    obtain ⟨hW, hH⟩ := hrank M hM
    have hX : 0 ≤ ∑ e ∈ M.pairs, (z e).2.1 := Finset.sum_nonneg fun e _ => (hZ.1.2 e.1 e.2).1
    have hY : 0 ≤ ∑ e ∈ M.pairs, (z e).2.2 := Finset.sum_nonneg fun e _ => (hZ.2.2 e.2 e.1).1
    have hsq := aux_sqrt_cube (p i : ℝ) (ns i : ℝ) hnR.le hp.le
    rw [hsq] at hend
    exact aux_below_score_region (p := (p i : ℝ)) (n := (ns i : ℝ)) (m := (M.pairs.card : ℝ))
      (X := ∑ e ∈ M.pairs, (z e).2.1) (Y := ∑ e ∈ M.pairs, (z e).2.2)
      (W := (totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ))
      (H := (totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ))
      (h := h) hp hnR (Nat.cast_nonneg _) (by exact_mod_cast aux_matching_size_le M) hX hY
      hW.le hH.le hend
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))

lemma aux_refStats_measurable (m u : ℕ) (p : unitInterval) :
    Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_wifeCount (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2) ζ.2.2) ∧
    Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_husbandCount (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2) ζ.2.2) ∧
    Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_wifeMean p (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2)) ∧
    Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_husbandMean p (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2)) := by
  classical
  have hc1 (i : Fin m) : Measurable (fun ζ : aux_stableReferenceSample m u =>
      ((aux_scoreClamp (ζ.1.1 i) : unitInterval) : ℝ)) :=
    aux_scoreClamp_measurable.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have hc2 (i : Fin m) : Measurable (fun ζ : aux_stableReferenceSample m u =>
      ((aux_scoreClamp (ζ.1.2 i) : unitInterval) : ℝ)) :=
    aux_scoreClamp_measurable.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  have hw (e : aux_scoreOffDiagonal m u) : Measurable (fun ζ : aux_stableReferenceSample m u => ζ.2.2 e) :=
    (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
  have hwm (e : aux_scoreOffDiagonal m u) : MeasurableSet {ζ : aux_stableReferenceSample m u |
      (ζ.2.2 e).1 = true} := (measurable_fst.comp (hw e)) (measurableSet_singleton true)
  have hwx (e : aux_scoreOffDiagonal m u) : Measurable (fun ζ : aux_stableReferenceSample m u =>
      (ζ.2.2 e).2.1) := measurable_fst.comp (measurable_snd.comp (hw e))
  have hwy (e : aux_scoreOffDiagonal m u) : Measurable (fun ζ : aux_stableReferenceSample m u =>
      (ζ.2.2 e).2.2) := measurable_snd.comp (measurable_snd.comp (hw e))
  have hcountW : Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_wifeCount (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2) ζ.2.2) := by
    unfold aux_wifeCount
    refine Finset.measurable_sum _ fun k _ => ?_
    have : (fun ζ : aux_stableReferenceSample m u => aux_bernoulliValue
        (aux_rankAddition ((aux_scoreClamp ∘ ζ.1.1) k.1.1) ((aux_scoreClamp ∘ ζ.1.2) k.1.2))
        (ζ.2.2 (aux_mmEdge k.1.1 k.1.2 k.2))) = fun ζ => if ((ζ.2.2 (aux_mmEdge k.1.1 k.1.2 k.2)).1 = true ∧
          (ζ.2.2 (aux_mmEdge k.1.1 k.1.2 k.2)).2.1 < ((aux_scoreClamp (ζ.1.1 k.1.1) : unitInterval) : ℝ) ∧
          ((aux_scoreClamp (ζ.1.2 k.1.2) : unitInterval) : ℝ) ≤ (ζ.2.2 (aux_mmEdge k.1.1 k.1.2 k.2)).2.2)
          then (1 : ℝ) else 0 := by
      ext ζ
      simp only [aux_bernoulliValue, Set.indicator_apply, aux_rankAddition, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Ici, Function.comp_apply]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hwm _).inter ((measurableSet_lt (hwx _) (hc1 _)).inter (measurableSet_le (hc2 _) (hwy _)))
  have hcountH : Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_husbandCount (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2) ζ.2.2) := by
    unfold aux_husbandCount
    refine Finset.measurable_sum _ fun k _ => ?_
    have : (fun ζ : aux_stableReferenceSample m u => aux_bernoulliValue
        (aux_husbandAddition ((aux_scoreClamp ∘ ζ.1.1) k.1.2) ((aux_scoreClamp ∘ ζ.1.2) k.1.1))
        (ζ.2.2 (aux_mmEdge k.1.2 k.1.1 k.2.symm))) = fun ζ => if ((ζ.2.2 (aux_mmEdge k.1.2 k.1.1 k.2.symm)).1 = true ∧
          ((aux_scoreClamp (ζ.1.1 k.1.2) : unitInterval) : ℝ) ≤ (ζ.2.2 (aux_mmEdge k.1.2 k.1.1 k.2.symm)).2.1 ∧
          (ζ.2.2 (aux_mmEdge k.1.2 k.1.1 k.2.symm)).2.2 < ((aux_scoreClamp (ζ.1.2 k.1.1) : unitInterval) : ℝ))
          then (1 : ℝ) else 0 := by
      ext ζ
      simp only [aux_bernoulliValue, Set.indicator_apply, aux_husbandAddition, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Ici, Function.comp_apply]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hwm _).inter ((measurableSet_le (hc1 _) (hwx _)).inter (measurableSet_lt (hwy _) (hc2 _)))
  have hmeanW : Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_wifeMean p (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2)) := by
    unfold aux_wifeMean
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_const.mul (hc1 i)).mul (measurable_const.sub (hc2 j))).div
      (measurable_const.sub ((measurable_const.mul (hc1 i)).mul (hc2 j)))
  have hmeanH : Measurable (fun ζ : aux_stableReferenceSample m u =>
      aux_husbandMean p (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2)) := by
    unfold aux_husbandMean
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_const.mul (measurable_const.sub (hc1 j))).mul (hc2 i)).div
      (measurable_const.sub ((measurable_const.mul (hc1 j)).mul (hc2 i)))
  exact ⟨hcountW, hcountH, hmeanW, hmeanH⟩

def aux_refWifeRel (m u : ℕ) (p : unitInterval) (n : ℕ) (a K : ℝ) :
    Set (aux_stableReferenceSample m u) :=
  {ζ | K ≤ (p : ℝ) * ∑ i, ((aux_scoreClamp (ζ.1.1 i) : unitInterval) : ℝ) ∧
    a*((p : ℝ)*n*∑ i, ((aux_scoreClamp (ζ.1.1 i) : unitInterval) : ℝ)) - 4*n ≤
      |aux_wifeCount (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2) ζ.2.2 -
        aux_wifeMean p (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2)|}

def aux_refHusbandRel (m u : ℕ) (p : unitInterval) (n : ℕ) (a K : ℝ) :
    Set (aux_stableReferenceSample m u) :=
  {ζ | K ≤ (p : ℝ) * ∑ i, ((aux_scoreClamp (ζ.1.2 i) : unitInterval) : ℝ) ∧
    a*((p : ℝ)*n*∑ i, ((aux_scoreClamp (ζ.1.2 i) : unitInterval) : ℝ)) - 4*n ≤
      |aux_husbandCount (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2) ζ.2.2 -
        aux_husbandMean p (aux_scoreClamp ∘ ζ.1.1) (aux_scoreClamp ∘ ζ.1.2)|}

lemma aux_refRel_measurable (m u : ℕ) (p : unitInterval) (n : ℕ) (a K : ℝ) :
    MeasurableSet (aux_refWifeRel m u p n a K) ∧ MeasurableSet (aux_refHusbandRel m u p n a K) := by
  obtain ⟨hcW, hcH, hmW, hmH⟩ := aux_refStats_measurable m u p
  have hc1 (i : Fin m) : Measurable (fun ζ : aux_stableReferenceSample m u =>
      ((aux_scoreClamp (ζ.1.1 i) : unitInterval) : ℝ)) :=
    aux_scoreClamp_measurable.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have hc2 (i : Fin m) : Measurable (fun ζ : aux_stableReferenceSample m u =>
      ((aux_scoreClamp (ζ.1.2 i) : unitInterval) : ℝ)) :=
    aux_scoreClamp_measurable.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  have hX : Measurable (fun ζ : aux_stableReferenceSample m u =>
      ∑ i, ((aux_scoreClamp (ζ.1.1 i) : unitInterval) : ℝ)) := Finset.measurable_sum _ fun i _ => hc1 i
  have hY : Measurable (fun ζ : aux_stableReferenceSample m u =>
      ∑ i, ((aux_scoreClamp (ζ.1.2 i) : unitInterval) : ℝ)) := Finset.measurable_sum _ fun i _ => hc2 i
  refine ⟨(measurableSet_le measurable_const (measurable_const.mul hX)).inter
      (measurableSet_le ((measurable_const.mul ((measurable_const.mul measurable_const).mul hX)).sub
        measurable_const) (continuous_abs.measurable.comp (hcW.sub hmW))),
    (measurableSet_le measurable_const (measurable_const.mul hY)).inter
      (measurableSet_le ((measurable_const.mul ((measurable_const.mul measurable_const).mul hY)).sub
        measurable_const) (continuous_abs.measurable.comp (hcH.sub hmH)))⟩

lemma aux_rel_exponent {a n K Λ μ : ℝ} (ha : 0 < a) (hn : 0 < n) (hK : 8 ≤ a*K)
    (hΛ : n*K ≤ Λ) (hμ0 : 0 ≤ μ) (hμ : μ ≤ Λ) :
    (a^2*K/(16+8*a))*n ≤ (a*Λ-4*n)^2/(4*(μ+(a*Λ-4*n))) := by
  have hK0 : 0 < K := by
    by_contra h; push_neg at h; nlinarith
  have hΛ8 : 8*n ≤ a*Λ := by nlinarith [mul_le_mul_of_nonneg_left hΛ ha.le]
  have hΛ0 : 0 < Λ := by nlinarith [mul_pos hn hK0]
  set v := a*Λ-4*n with hv
  have hv0 : (a/2)*Λ ≤ v := by rw [hv]; nlinarith
  have hvpos : 0 < v := lt_of_lt_of_le (by positivity) hv0
  have hD : 0 < 16+8*a := by positivity
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hD]
  have h1 : a^2*K*n ≤ a^2*Λ := by nlinarith [mul_le_mul_of_nonneg_left hΛ (sq_nonneg a)]
  have h2 : a^2*K*n*(4*(μ+v)) ≤ a^2*Λ*(4*(Λ+v)) :=
    mul_le_mul h1 (by linarith) (by positivity) (by positivity)
  have ht : 0 ≤ v - (a/2)*Λ := by linarith
  have h3 : 0 ≤ (v - (a/2)*Λ)*(2*(4+2*a)*(a/2)*Λ - a^2*Λ) := by
    apply mul_nonneg ht; nlinarith [mul_pos ha hΛ0]
  nlinarith [mul_nonneg ht ht]

lemma aux_ref_wife_rel (m u n : ℕ) (hmn : m ≤ n) (hn : 0 < n) (p : unitInterval)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) {a K : ℝ} (ha : 0 < a) (hK : 8 ≤ a*K) :
    aux_stableReferenceLaw m u p (aux_stableReferenceEvent B ∩ aux_refWifeRel m u p n a K) ≤
      ENNReal.ofReal (2*Real.exp (-((a^2*K/(16+8*a))*n))) *
        aux_stableReferenceLaw m u p (aux_stableReferenceEvent B) := by
  refine aux_stable_reference_dev p B hB _ (aux_refRel_measurable m u p n a K).1 _
    ENNReal.ofReal_ne_top fun xy _ => ?_
  by_cases hvalid : K ≤ (p : ℝ) * ∑ i, ((aux_scoreClamp (xy.1 i) : unitInterval) : ℝ)
  · set Xc := ∑ i, ((aux_scoreClamp (xy.1 i) : unitInterval) : ℝ) with hXc
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hK0 : 0 < K := by by_contra h; push_neg at h; nlinarith
    have hΛ : (n : ℝ)*K ≤ (p : ℝ)*n*Xc := by nlinarith [mul_le_mul_of_nonneg_left hvalid hnR.le]
    have hbnd : aux_wifeMean p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) ≤ (p : ℝ)*m*Xc :=
      (aux_wifeMean_bounds p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2)).2
    have hμle : aux_wifeMean p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) ≤ (p : ℝ)*n*Xc := by
      refine hbnd.trans ?_
      have hX0 : 0 ≤ Xc := Finset.sum_nonneg fun i _ => (aux_scoreClamp (xy.1 i)).2.1
      have hmR : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have := mul_le_mul_of_nonneg_right hmR (mul_nonneg p.2.1 hX0)
      nlinarith
    have hμ0 := aux_wifeMean_nonneg p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2)
    have hexp := aux_rel_exponent (a := a) (n := (n : ℝ)) (K := K) (Λ := (p : ℝ)*n*Xc) ha hnR hK hΛ hμ0 hμle
    have hvpos : 0 < a*((p : ℝ)*n*Xc) - 4*n := by nlinarith [mul_le_mul_of_nonneg_left hΛ ha.le]
    have hset : {off | (xy, ((fun _ : Fin m => true), off)) ∈ aux_refWifeRel m u p n a K} =
        {off | a*((p : ℝ)*n*Xc) - 4*n ≤ |aux_wifeCount (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) off -
          aux_wifeMean p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2)|} :=
      Set.ext fun off => ⟨fun h => h.2, fun h => ⟨hvalid, h⟩⟩
    rw [hset, Set.inter_comm]
    refine (aux_wife_slice_dev p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) hvpos).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have : -(a*((p : ℝ)*n*Xc) - 4*n)^2/(4*(aux_wifeMean p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) +
        (a*((p : ℝ)*n*Xc) - 4*n))) ≤ -((a^2*K/(16+8*a))*n) := by
      rw [neg_div]; exact neg_le_neg hexp
    nlinarith [Real.exp_le_exp.mpr this]
  · have hset : {off | (xy, ((fun _ : Fin m => true), off)) ∈ aux_refWifeRel m u p n a K} = ∅ :=
      Set.eq_empty_of_forall_notMem fun off h => hvalid h.1
    rw [hset]; simp

lemma aux_ref_husband_rel (m u n : ℕ) (hmn : m ≤ n) (hn : 0 < n) (p : unitInterval)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) {a K : ℝ} (ha : 0 < a) (hK : 8 ≤ a*K) :
    aux_stableReferenceLaw m u p (aux_stableReferenceEvent B ∩ aux_refHusbandRel m u p n a K) ≤
      ENNReal.ofReal (2*Real.exp (-((a^2*K/(16+8*a))*n))) *
        aux_stableReferenceLaw m u p (aux_stableReferenceEvent B) := by
  refine aux_stable_reference_dev p B hB _ (aux_refRel_measurable m u p n a K).2 _
    ENNReal.ofReal_ne_top fun xy _ => ?_
  by_cases hvalid : K ≤ (p : ℝ) * ∑ i, ((aux_scoreClamp (xy.2 i) : unitInterval) : ℝ)
  · set Yc := ∑ i, ((aux_scoreClamp (xy.2 i) : unitInterval) : ℝ) with hYc
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hK0 : 0 < K := by by_contra h; push_neg at h; nlinarith
    have hΛ : (n : ℝ)*K ≤ (p : ℝ)*n*Yc := by nlinarith [mul_le_mul_of_nonneg_left hvalid hnR.le]
    have hbnd : aux_wifeMean p (aux_scoreClamp ∘ xy.2) (aux_scoreClamp ∘ xy.1) ≤ (p : ℝ)*m*Yc :=
      (aux_wifeMean_bounds p (aux_scoreClamp ∘ xy.2) (aux_scoreClamp ∘ xy.1)).2
    have hμle : aux_husbandMean p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) ≤ (p : ℝ)*n*Yc := by
      rw [aux_husbandMean_eq]
      refine hbnd.trans ?_
      have hY0 : 0 ≤ Yc := Finset.sum_nonneg fun i _ => (aux_scoreClamp (xy.2 i)).2.1
      have hmR : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have := mul_le_mul_of_nonneg_right hmR (mul_nonneg p.2.1 hY0)
      nlinarith
    have hμ0 : 0 ≤ aux_husbandMean p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) := by
      rw [aux_husbandMean_eq]; exact aux_wifeMean_nonneg _ _ _
    have hexp := aux_rel_exponent (a := a) (n := (n : ℝ)) (K := K) (Λ := (p : ℝ)*n*Yc) ha hnR hK hΛ hμ0 hμle
    have hvpos : 0 < a*((p : ℝ)*n*Yc) - 4*n := by nlinarith [mul_le_mul_of_nonneg_left hΛ ha.le]
    have hset : {off | (xy, ((fun _ : Fin m => true), off)) ∈ aux_refHusbandRel m u p n a K} =
        {off | a*((p : ℝ)*n*Yc) - 4*n ≤ |aux_husbandCount (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) off -
          aux_husbandMean p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2)|} :=
      Set.ext fun off => ⟨fun h => h.2, fun h => ⟨hvalid, h⟩⟩
    rw [hset, Set.inter_comm]
    refine (aux_husband_slice_dev p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) hvpos).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have : -(a*((p : ℝ)*n*Yc) - 4*n)^2/(4*(aux_husbandMean p (aux_scoreClamp ∘ xy.1) (aux_scoreClamp ∘ xy.2) +
        (a*((p : ℝ)*n*Yc) - 4*n))) ≤ -((a^2*K/(16+8*a))*n) := by
      rw [neg_div]; exact neg_le_neg hexp
    nlinarith [Real.exp_le_exp.mpr this]
  · have hset : {off | (xy, ((fun _ : Fin m => true), off)) ∈ aux_refHusbandRel m u p n a K} = ∅ :=
      Set.eq_empty_of_forall_notMem fun off h => hvalid h.1
    rw [hset]; simp

lemma aux_raw_stable_wife_rel_le_ref {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hBreg : ∀ xy ∈ B, (p : ℝ) * xy.1 * xy.2 ≤ 2*n)
    {a K : ℝ} :
    (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p)
      (aux_rawStableEvent M B ∩ {z | K ≤ (p : ℝ) * ∑ e ∈ M.pairs, (z e).2.1 ∧
        a*((p : ℝ)*n*∑ e ∈ M.pairs, (z e).2.1) ≤ |(totalWifeRank (aux_marketFromEdgeScores z).1
        (aux_marketFromEdgeScores z).2 M : ℝ) - (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1|}) ≤
      aux_stableReferenceLaw M.pairs.card (n - M.pairs.card) p
        (aux_stableReferenceEvent B ∩ aux_refWifeRel M.pairs.card (n - M.pairs.card) p n a K) := by
  classical
  obtain ⟨f, g, hlabels, hF⟩ := aux_raw_ref_map n p M
  have h := (aux_stable_reference_event_measurable (m := M.pairs.card) (u := n - M.pairs.card) hB).inter
    (aux_refRel_measurable M.pairs.card (n - M.pairs.card) p n a K).1
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [aux_market_edge_scores_ae n p] with z hZ hz
  refine ⟨aux_stable_reference_contains M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz.1, ?_⟩
  have hM := hz.1.1
  have hWf := aux_wife_rank_formula M f g hlabels z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hM
  have hXs := aux_pairs_sum_eq M f g hlabels (fun e => (z e).2.1)
  have hYs := aux_pairs_sum_eq M f g hlabels (fun e => (z e).2.2)
  show K ≤ (p : ℝ) * ∑ i : Fin M.pairs.card, ((aux_scoreClamp ((z (f.symm (.inl i), g.symm (.inl i))).2.1) : unitInterval) : ℝ) ∧
    a*((p : ℝ)*n*∑ i : Fin M.pairs.card, ((aux_scoreClamp ((z (f.symm (.inl i), g.symm (.inl i))).2.1) : unitInterval) : ℝ)) - 4*n ≤
    |aux_wifeCount (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) -
      aux_wifeMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)|
  have hbnd := aux_wifeMean_bounds p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
    (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
  have hcx : ∑ i : Fin M.pairs.card, (((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.1 := by
    rw [hXs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact aux_scoreClamp_eq (hZ.1.2 _ _)
  have hcy : ∑ i : Fin M.pairs.card, (((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.2 := by
    rw [hYs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact aux_scoreClamp_eq (hZ.2.2 _ _)
  dsimp only at hbnd
  rw [hcx, hcy] at hbnd
  have hbnd' : (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.1) - (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.1) -
      (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.1) * (∑ e ∈ M.pairs, (z e).2.2) ≤
      aux_wifeMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ∧
      aux_wifeMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ≤
        (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.1) := hbnd
  have hcx' : ∑ i : Fin M.pairs.card, ((aux_scoreClamp ((z (f.symm (.inl i), g.symm (.inl i))).2.1) : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.1 := hcx
  rw [hcx']
  set cnt := aux_wifeCount (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) with hcnt
  set μ := aux_wifeMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) with hμ
  set Xs := ∑ e ∈ M.pairs, (z e).2.1 with hXsd
  set Ys := ∑ e ∈ M.pairs, (z e).2.2 with hYsd
  have hXsm : Xs ≤ M.pairs.card := by
    rw [hXs]
    calc _ ≤ ∑ _i : Fin M.pairs.card, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hZ.1.2 _ _).2
      _ = _ := by simp
  have hXs0 : 0 ≤ Xs := by rw [hXsd]; exact Finset.sum_nonneg fun e _ => (hZ.1.2 e.1 e.2).1
  have hmn : (M.pairs.card : ℝ) ≤ n := by exact_mod_cast aux_matching_size_le M
  have hreg : (p : ℝ) * Xs * Ys ≤ 2*n := hBreg _ hz.1.2
  have hp0 := p.2.1
  have hp1 := p.2.2
  have hpX : (p : ℝ) * Xs ≤ n := (mul_le_of_le_one_left hXs0 hp1).trans (hXsm.trans hmn)
  have hW : a*((p : ℝ)*n*Xs) ≤ |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
      (p : ℝ) * M.pairs.card * Xs| := hz.2.2
  rw [hWf] at hW
  refine ⟨hz.2.1, ?_⟩
  by_contra hcon
  push_neg at hcon
  have ht : |(M.pairs.card : ℝ) + cnt - (p : ℝ) * M.pairs.card * Xs| < a*((p : ℝ)*n*Xs) := by
    rw [abs_lt] at hcon ⊢
    constructor <;> nlinarith [hbnd'.1, hbnd'.2, hcon.1, hcon.2, hreg, hpX, hXsm, hmn, Nat.cast_nonneg (α := ℝ) M.pairs.card]
  exact absurd hW (not_le.mpr ht)

lemma aux_raw_stable_husband_rel_le_ref {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hBreg : ∀ xy ∈ B, (p : ℝ) * xy.1 * xy.2 ≤ 2*n)
    {a K : ℝ} :
    (Measure.pi fun _ : Fin n × Fin n => aux_edgeLaw p)
      (aux_rawStableEvent M B ∩ {z | K ≤ (p : ℝ) * ∑ e ∈ M.pairs, (z e).2.2 ∧
        a*((p : ℝ)*n*∑ e ∈ M.pairs, (z e).2.2) ≤ |(totalHusbandRank (aux_marketFromEdgeScores z).1
        (aux_marketFromEdgeScores z).2 M : ℝ) - (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|}) ≤
      aux_stableReferenceLaw M.pairs.card (n - M.pairs.card) p
        (aux_stableReferenceEvent B ∩ aux_refHusbandRel M.pairs.card (n - M.pairs.card) p n a K) := by
  classical
  obtain ⟨f, g, hlabels, hF⟩ := aux_raw_ref_map n p M
  have h := (aux_stable_reference_event_measurable (m := M.pairs.card) (u := n - M.pairs.card) hB).inter
    (aux_refRel_measurable M.pairs.card (n - M.pairs.card) p n a K).2
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [aux_market_edge_scores_ae n p] with z hZ hz
  refine ⟨aux_stable_reference_contains M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz.1, ?_⟩
  have hM := hz.1.1
  have hWf := aux_husband_rank_formula M f g hlabels z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hM
  have hXs := aux_pairs_sum_eq M f g hlabels (fun e => (z e).2.1)
  have hYs := aux_pairs_sum_eq M f g hlabels (fun e => (z e).2.2)
  show K ≤ (p : ℝ) * ∑ i : Fin M.pairs.card, ((aux_scoreClamp ((z (f.symm (.inl i), g.symm (.inl i))).2.2) : unitInterval) : ℝ) ∧
    a*((p : ℝ)*n*∑ i : Fin M.pairs.card, ((aux_scoreClamp ((z (f.symm (.inl i), g.symm (.inl i))).2.2) : unitInterval) : ℝ)) - 4*n ≤
    |aux_husbandCount (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) -
      aux_husbandMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)|
  have hbnd := aux_wifeMean_bounds p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
    (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
  have hcx : ∑ i : Fin M.pairs.card, (((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.1 := by
    rw [hXs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact aux_scoreClamp_eq (hZ.1.2 _ _)
  have hcy : ∑ i : Fin M.pairs.card, (((aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.2 := by
    rw [hYs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact aux_scoreClamp_eq (hZ.2.2 _ _)
  dsimp only at hbnd
  rw [hcx, hcy] at hbnd
  have hbnd' : (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.2) - (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.2) -
      (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.2) * (∑ e ∈ M.pairs, (z e).2.1) ≤
      aux_husbandMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ∧
      aux_husbandMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ≤
        (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.2) := by
    rw [aux_husbandMean_eq]; exact hbnd
  have hcy' : ∑ i : Fin M.pairs.card, ((aux_scoreClamp ((z (f.symm (.inl i), g.symm (.inl i))).2.2) : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.2 := hcy
  rw [hcy']
  set cnt := aux_husbandCount (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) with hcnt
  set μ := aux_husbandMean p (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (aux_scoreClamp ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) with hμ
  set Xs := ∑ e ∈ M.pairs, (z e).2.1 with hXsd
  set Ys := ∑ e ∈ M.pairs, (z e).2.2 with hYsd
  have hXsm : Xs ≤ M.pairs.card := by
    rw [hXs]
    calc _ ≤ ∑ _i : Fin M.pairs.card, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hZ.1.2 _ _).2
      _ = _ := by simp
  have hXs0 : 0 ≤ Xs := by rw [hXsd]; exact Finset.sum_nonneg fun e _ => (hZ.1.2 e.1 e.2).1
  have hYsm : Ys ≤ M.pairs.card := by
    rw [hYs]
    calc _ ≤ ∑ _i : Fin M.pairs.card, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hZ.2.2 _ _).2
      _ = _ := by simp
  have hYs0 : 0 ≤ Ys := by rw [hYsd]; exact Finset.sum_nonneg fun e _ => (hZ.2.2 e.2 e.1).1
  have hmn : (M.pairs.card : ℝ) ≤ n := by exact_mod_cast aux_matching_size_le M
  have hreg : (p : ℝ) * Xs * Ys ≤ 2*n := hBreg _ hz.1.2
  have hp0 := p.2.1
  have hp1 := p.2.2
  have hpX : (p : ℝ) * Ys ≤ n := (mul_le_of_le_one_left hYs0 hp1).trans (hYsm.trans hmn)
  have hW : a*((p : ℝ)*n*Ys) ≤ |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) -
      (p : ℝ) * M.pairs.card * Ys| := hz.2.2
  rw [hWf] at hW
  refine ⟨hz.2.1, ?_⟩
  by_contra hcon
  push_neg at hcon
  have ht : |(M.pairs.card : ℝ) + cnt - (p : ℝ) * M.pairs.card * Ys| < a*((p : ℝ)*n*Ys) := by
    rw [abs_lt] at hcon ⊢
    constructor <;> nlinarith [hbnd'.1, hbnd'.2, hcon.1, hcon.2, hreg, hpX, hYsm, hmn, Nat.cast_nonneg (α := ℝ) M.pairs.card]
  exact absurd hW (not_le.mpr ht)

lemma aux_rel_abs {W D a : ℝ} (hD : 0 < D) (h : a < |W/D - 1|) : a*D < |W - D| := by
  have e : W/D - 1 = (W - D)/D := by field_simp
  rw [e, abs_div, abs_of_pos hD, lt_div_iff₀ hD] at h
  exact h

lemma aux_above_rank_relative_subset {n : ℕ} (hn : 0 < n) (p : unitInterval) {a K θ : ℝ}
    (ha : 0 < a) (hθ : θ ≤ 1/2) (hθa : θ ≤ a) (hK : 0 < K)
    (z : aux_rawMarketSample n)
    (hZ : (∀ i j, (z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j i, (z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1))
    (hz : ∃ M : PartialMatching n,
      IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
      M.pairs.card = n ∧
      ¬ (0 < ∑ e ∈ M.pairs, (z e).2.1 ∧ 0 < ∑ e ∈ M.pairs, (z e).2.2 ∧
        |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
          ((p : ℝ)*n*∑ e ∈ M.pairs, (z e).2.1) - 1| ≤ a ∧
        |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
          ((p : ℝ)*n*∑ e ∈ M.pairs, (z e).2.2) - 1| ≤ a ∧
        |(p : ℝ) * (∑ e ∈ M.pairs, (z e).2.1) * (∑ e ∈ M.pairs, (z e).2.2) / n - 1| ≤ a)) :
    z ∈ ({z : aux_rawMarketSample n | ∃ M : PartialMatching n,
        IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
          M.pairs.card = n ∧
          ((p : ℝ) * ∑ e ∈ M.pairs, (z e).2.1 ≤ K ∨ (p : ℝ) * ∑ e ∈ M.pairs, (z e).2.2 ≤ K)} ∪
      aux_stableScoreTailEvent n p θ) ∪
      ⋃ M : {M : PartialMatching n // M.pairs.card = n},
        ((aux_rawStableEvent M.val (aux_rankRegion p n n) ∩
          {z | K ≤ (p : ℝ) * ∑ e ∈ M.val.pairs, (z e).2.1 ∧
            a*((p : ℝ)*n*∑ e ∈ M.val.pairs, (z e).2.1) ≤
            |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
              (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.1|}) ∪
         (aux_rawStableEvent M.val (aux_rankRegion p n n) ∩
          {z | K ≤ (p : ℝ) * ∑ e ∈ M.val.pairs, (z e).2.2 ∧
            a*((p : ℝ)*n*∑ e ∈ M.val.pairs, (z e).2.2) ≤
            |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
              (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.2|})) := by
  obtain ⟨M, hM, hcard, hbad⟩ := hz
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcR : (M.pairs.card : ℝ) = n := by exact_mod_cast hcard
  set Xs := ∑ e ∈ M.pairs, (z e).2.1 with hXs
  set Ys := ∑ e ∈ M.pairs, (z e).2.2 with hYs
  have hX0 : 0 ≤ Xs := Finset.sum_nonneg fun e _ => (hZ.1 e.1 e.2).1
  have hY0 : 0 ≤ Ys := Finset.sum_nonneg fun e _ => (hZ.2 e.2 e.1).1
  by_cases hsmall : (p : ℝ) * Xs ≤ K ∨ (p : ℝ) * Ys ≤ K
  · exact Or.inl (Or.inl ⟨M, hM, hcard, hsmall⟩)
  push_neg at hsmall
  have hpX : 0 < (p : ℝ) * Xs := hK.trans hsmall.1
  have hpY : 0 < (p : ℝ) * Ys := hK.trans hsmall.2
  have hp0 : 0 < (p : ℝ) := by
    rcases (p.2.1).eq_or_lt with h | h
    · rw [← h] at hpX; simp at hpX
    · exact h
  have hXpos : 0 < Xs := pos_of_mul_pos_right hpX hp0.le
  have hYpos : 0 < Ys := pos_of_mul_pos_right hpY hp0.le
  by_cases htail : |(p : ℝ) * Xs * Ys / n - 1| ≤ θ
  · have hzone : |(p : ℝ) * Xs * Ys / n - 1| ≤ a := htail.trans hθa
    have hpn : 0 < (p : ℝ) * n * Xs := by positivity
    have hpn' : 0 < (p : ℝ) * n * Ys := by positivity
    have hT : (p : ℝ) * Xs * Ys ≤ (1+1/2)*n := by
      have h1 := (abs_le.mp htail).2
      have h2 : (p : ℝ) * Xs * Ys / n ≤ 1 + θ := by linarith
      rw [div_le_iff₀ hnR] at h2
      nlinarith
    have hreg : (Xs, Ys) ∈ aux_rankRegion p n n := ⟨hX0, hY0, by simpa using hT⟩
    have hmem : ∀ T : Set (aux_rawMarketSample n), z ∈ T →
        z ∈ ⋃ M : {M : PartialMatching n // M.pairs.card = n}, T := fun T hT' => by
      exact Set.mem_iUnion.mpr ⟨⟨M, hcard⟩, hT'⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨M, hcard⟩, ?_⟩)
    by_cases hW : |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
          ((p : ℝ)*n*Xs) - 1| ≤ a
    · have hH : ¬ |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
          ((p : ℝ)*n*Ys) - 1| ≤ a := fun hH => hbad ⟨hXpos, hYpos, hW, hH, hzone⟩
      refine Or.inr ⟨⟨hM, hreg⟩, hsmall.2.le, ?_⟩
      push_neg at hH
      rw [hcR]
      exact (aux_rel_abs hpn' hH).le
    · push_neg at hW
      refine Or.inl ⟨⟨hM, hreg⟩, hsmall.1.le, ?_⟩
      rw [hcR]
      exact (aux_rel_abs hpn hW).le
  · push_neg at htail
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨⟨M, hcard⟩, hM, ?_⟩⟩))
    simp only [Nat.sub_self, Nat.cast_zero, add_zero]
    show (1+θ)*(n : ℝ) < _ ∨ _ < (1-θ)*(n : ℝ)
    rcases lt_abs.mp htail with h | h
    · left
      have : 1 + θ < (p : ℝ) * Xs * Ys / n := by linarith
      rwa [lt_div_iff₀ hnR] at this
    · right
      have : (p : ℝ) * Xs * Ys / n < 1 - θ := by linarith
      rwa [div_lt_iff₀ hnR] at this

lemma aux_rankRegion_breg (p : unitInterval) {n m : ℕ} (hmn : m ≤ n) :
    ∀ xy ∈ aux_rankRegion p n m, (p : ℝ) * xy.1 * xy.2 ≤ 2*n := by
  rintro ⟨x, y⟩ ⟨hx, hy, hz⟩
  have hu : (0 : ℝ) ≤ ((n-m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmle : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hp0 := p.2.1
  show (p : ℝ) * x * y ≤ 2*n
  nlinarith [mul_nonneg (mul_nonneg hp0 hx) hu, mul_nonneg (mul_nonneg hp0 hu) hy,
    mul_nonneg (mul_nonneg hp0 hu) hu]

lemma aux_above_rank_relative_n (n : ℕ) (hn : 4 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    {a K θ : ℝ} (ha : 0 < a) (hK8 : 8 ≤ a*K) (hθ : θ ≤ 1/2) (hθa : θ ≤ a) :
    aux_rawMarketLaw n p {z : aux_rawMarketSample n | ∃ M : PartialMatching n,
      IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
      M.pairs.card = n ∧
      ¬ (0 < ∑ e ∈ M.pairs, (z e).2.1 ∧ 0 < ∑ e ∈ M.pairs, (z e).2.2 ∧
        |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
          ((p : ℝ)*n*∑ e ∈ M.pairs, (z e).2.1) - 1| ≤ a ∧
        |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
          ((p : ℝ)*n*∑ e ∈ M.pairs, (z e).2.2) - 1| ≤ a ∧
        |(p : ℝ) * (∑ e ∈ M.pairs, (z e).2.1) * (∑ e ∈ M.pairs, (z e).2.2) / n - 1| ≤ a)} ≤
      (aux_rawMarketLaw n p {z : aux_rawMarketSample n | ∃ M : PartialMatching n,
          IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
          M.pairs.card = n ∧
          ((p : ℝ) * ∑ e ∈ M.pairs, (z e).2.1 ≤ K ∨ (p : ℝ) * ∑ e ∈ M.pairs, (z e).2.2 ≤ K)} +
        aux_rawMarketLaw n p (aux_stableScoreTailEvent n p θ)) +
      ENNReal.ofReal (4*aux_logGammaMassConstant*(n : ℝ)^2*Real.exp (-((a^2*K/(16+8*a))*n))) := by
  classical
  have hK : 0 < K := by by_contra h; push_neg at h; nlinarith
  have : Finite (PartialMatching n) := (aux_model_finite n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set Ev : {M : PartialMatching n // M.pairs.card = n} → Set (aux_rawMarketSample n) := fun M =>
    ((aux_rawStableEvent M.val (aux_rankRegion p n n) ∩
          {z | K ≤ (p : ℝ) * ∑ e ∈ M.val.pairs, (z e).2.1 ∧
            a*((p : ℝ)*n*∑ e ∈ M.val.pairs, (z e).2.1) ≤
            |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
              (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.1|}) ∪
         (aux_rawStableEvent M.val (aux_rankRegion p n n) ∩
          {z | K ≤ (p : ℝ) * ∑ e ∈ M.val.pairs, (z e).2.2 ∧
            a*((p : ℝ)*n*∑ e ∈ M.val.pairs, (z e).2.2) ≤
            |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M.val : ℝ) -
              (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.2|})) with hEv
  refine (measure_mono_ae (t := ({z : aux_rawMarketSample n | ∃ M : PartialMatching n,
          IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
          M.pairs.card = n ∧
          ((p : ℝ) * ∑ e ∈ M.pairs, (z e).2.1 ≤ K ∨ (p : ℝ) * ∑ e ∈ M.pairs, (z e).2.2 ≤ K)} ∪
        aux_stableScoreTailEvent n p θ) ∪ ⋃ M : {M : PartialMatching n // M.pairs.card = n}, Ev M) ?_).trans
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_))
  · filter_upwards [aux_market_edge_scores_ae n p] with z hZ hzs
    exact aux_above_rank_relative_subset (by omega) p ha hθ hθa hK z ⟨hZ.1.2, hZ.2.2⟩ hzs
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    obtain ⟨d, rfl⟩ : ∃ d, n = d+1 := ⟨n-1, by omega⟩
    have hmeas := aux_rankRegion_measurable p (d+1) (d+1)
    refine (aux_dev_moment p hp (d+1) d le_rfl (Set.Iic ((1+1/2)*((d+1 : ℕ) : ℝ))) measurableSet_Iic
      (aux_rankRegion p (d+1) (d+1)) hmeas (fun xy hxy => hxy.2.2) Ev
      (ENNReal.ofReal (2*(2*Real.exp (-((a^2*K/(16+8*a))*((d+1 : ℕ) : ℝ)))))) ?_).trans ?_
    · intro M
      have hmle : M.val.pairs.card ≤ d+1 := aux_matching_size_le M.val
      have h1 := aux_raw_stable_wife_rel_le_ref p M.val _ hmeas
        (aux_rankRegion_breg p le_rfl) (a := a) (K := K)
      have h2 := aux_raw_stable_husband_rel_le_ref p M.val _ hmeas
        (aux_rankRegion_breg p le_rfl) (a := a) (K := K)
      refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have hW := aux_ref_wife_rel M.val.pairs.card (d+1 - M.val.pairs.card) (d+1) hmle (by omega) p
        (aux_rankRegion p (d+1) (d+1)) hmeas ha hK8
      have hH := aux_ref_husband_rel M.val.pairs.card (d+1 - M.val.pairs.card) (d+1) hmle (by omega) p
        (aux_rankRegion p (d+1) (d+1)) hmeas ha hK8
      refine (add_le_add hW hH).trans_eq ?_
      rw [← add_mul, aux_two_ofReal _ (Real.exp_nonneg _)]
    · have hlg := aux_log_gamma_mass_bound (m := d+1) (n := d+1) (by omega) (by omega) (p := (p : ℝ)) ⟨hp, p.2.2⟩
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        ((lintegral_mono_set Set.inter_subset_right).trans hlg))).trans ?_
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul]
      have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
      have hL : 0 ≤ Real.log ((d+1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d+1 by omega))
      have hlog : Real.log ((d+1 : ℕ) : ℝ) ≤ ((d+1 : ℕ) : ℝ) :=
        (Real.log_le_sub_one_of_pos hnR).trans (by linarith)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have he := Real.exp_nonneg (-((a^2*K/(16+8*a))*((d+1 : ℕ) : ℝ)))
      calc 2*(2*Real.exp (-((a^2*K/(16+8*a))*((d+1 : ℕ) : ℝ)))) *
          (((d+1 : ℕ) : ℝ) * (aux_logGammaMassConstant * Real.log ((d+1 : ℕ) : ℝ))) ≤
          2*(2*Real.exp (-((a^2*K/(16+8*a))*((d+1 : ℕ) : ℝ)))) *
          (((d+1 : ℕ) : ℝ) * (aux_logGammaMassConstant * ((d+1 : ℕ) : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hA) (by positivity)
        _ = _ := by ring

lemma aux_above_rank_relative {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => aux_rawMarketLaw (ns i) (p i) {z : aux_rawMarketSample (ns i) |
      ∃ M : PartialMatching (ns i),
      IsPartialStable (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M ∧
      M.pairs.card = ns i ∧
      ¬ (0 < ∑ e ∈ M.pairs, (z e).2.1 ∧ 0 < ∑ e ∈ M.pairs, (z e).2.2 ∧
        |(totalWifeRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
          ((p i : ℝ)*(ns i : ℝ)*∑ e ∈ M.pairs, (z e).2.1) - 1| ≤ a ∧
        |(totalHusbandRank (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M : ℝ) /
          ((p i : ℝ)*(ns i : ℝ)*∑ e ∈ M.pairs, (z e).2.2) - 1| ≤ a ∧
        |(p i : ℝ) * (∑ e ∈ M.pairs, (z e).2.1) * (∑ e ∈ M.pairs, (z e).2.2) / (ns i : ℝ) - 1| ≤ a)})
      atTop (𝓝 0) := by
  set K := 8/a with hKdef
  have hK : 0 < K := by positivity
  have hK8 : 8 ≤ a*K := by
    have : a*K = 8 := by rw [hKdef]; field_simp
    exact this.ge
  set θ := min a (1/2) with hθdef
  have hθ0 : 0 < θ := lt_min ha (by norm_num)
  have hθ1 : θ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hE0 : 0 < a^2*K/(16+8*a) := by positivity
  have h₀ := aux_above_score_large hns p hc hK
  have h₁ := aux_shifted_concentration hns p hc hθ0 hθ1
  have hA : 0 ≤ aux_logGammaMassConstant := by unfold aux_logGammaMassConstant; positivity
  have hlim := ((aux_nat_pow_mul_exp_neg_tendsto (a^2*K/(16+8*a)) hE0 2).comp hns).const_mul
    (4*aux_logGammaMassConstant)
  have hG : Tendsto (fun i => ENNReal.ofReal (4*aux_logGammaMassConstant*(ns i : ℝ)^2*
      Real.exp (-((a^2*K/(16+8*a))*(ns i : ℝ))))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal hlim
    simp only [Function.comp_apply, mul_zero, ENNReal.ofReal_zero] at this
    refine this.congr fun i => ?_
    congr 1
    rw [neg_mul]; ring
  have hsum := (h₀.add h₁).add hG
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 4, hc.eventually_ge_atTop 1] with i hni hci
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left (by linarith [hci]) (Nat.cast_nonneg _)
  exact aux_above_rank_relative_n (ns i) hni (p i) hp ha hK8 (min_le_right _ _) (min_le_left _ _)

lemma aux_grid_index {g Δ : ℝ} {N : ℕ} (hΔ : 0 < Δ) (hg : 0 < g) (hgN : g ≤ N*Δ) :
    ∃ k ∈ Finset.range N, (k : ℝ)*Δ < g ∧ g ≤ ((k : ℝ)+1)*Δ := by
  have hq : 0 < g/Δ := div_pos hg hΔ
  have hqN : g/Δ ≤ N := by rw [div_le_iff₀ hΔ]; linarith
  have hc : 0 < ⌈g/Δ⌉₊ := Nat.ceil_pos.mpr hq
  refine ⟨⌈g/Δ⌉₊ - 1, Finset.mem_range.mpr (by have := Nat.ceil_le.mpr hqN; omega), ?_, ?_⟩
  · have h1 := Nat.ceil_lt_add_one hq.le
    have h2 : ((⌈g/Δ⌉₊ - 1 : ℕ) : ℝ) = (⌈g/Δ⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h2]
    have : (⌈g/Δ⌉₊ : ℝ) - 1 < g/Δ := by linarith
    rw [lt_div_iff₀ hΔ] at this
    exact this
  · have h2 : ((⌈g/Δ⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈g/Δ⌉₊ : ℝ) := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h2]
    have := Nat.le_ceil (g/Δ)
    rw [div_le_iff₀ hΔ] at this
    exact this

lemma aux_cycle_row_cover {κ : Type*} (x : unitInterval) (y : κ → unitInterval)
    (j : κ) (N : ℕ) (hN : 0 < N) (hx : (x : ℝ) < 1) (row : κ → Bool × ℝ × ℝ)
    (hrow : aux_cycleRowMinimal x y row j) (hle : (row j).2.1 ≤ 1) :
    ∃ k ∈ Finset.range N, row j ∈ aux_cycleGapEvent x (y j)
        (Set.Ioc ((k : ℝ)*((1-(x : ℝ))/N)) (((k : ℝ)+1)*((1-(x : ℝ))/N))) ∧
      ∀ l, l ≠ j → row l ∉ aux_cycleGapEvent x (y l) (Set.Ioc 0 ((k : ℝ)*((1-(x : ℝ))/N))) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hΔ : 0 < (1-(x : ℝ))/N := div_pos (by linarith) hNR
  obtain ⟨⟨h1, ⟨h2, _⟩, h4⟩, hmin⟩ := hrow
  have hg : 0 < (row j).2.1 - x := by linarith
  have hgN : (row j).2.1 - x ≤ N*((1-(x : ℝ))/N) := by
    rw [mul_div_cancel₀ _ hNR.ne']; linarith
  obtain ⟨k, hk, hk1, hk2⟩ := aux_grid_index hΔ hg hgN
  refine ⟨k, hk, ⟨h1, ⟨h2, ⟨hk1, hk2⟩⟩, h4⟩, fun l hl hmem => ?_⟩
  obtain ⟨hm1, ⟨hm2, hm3⟩, hm4⟩ := hmem
  have := hmin l ⟨hm1, ⟨hm2, Set.mem_univ _⟩, hm4⟩
  have h5 : (row l).2.1 - x ≤ k*((1-(x : ℝ))/N) := hm3.2
  linarith

lemma aux_one_sub_ofReal_le {s : ℝ} (hs : 0 ≤ s) :
    1 - ENNReal.ofReal s ≤ ENNReal.ofReal (Real.exp (-s)) := by
  by_cases h : s ≤ 1
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hs]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-s)])
  · push_neg at h
    rw [tsub_eq_zero_of_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h.le)]
    exact zero_le'

lemma aux_cycle_row_slab {κ : Type*} [Fintype κ] [DecidableEq κ] (p : unitInterval)
    (x : unitInterval) (y : κ → unitInterval) (hpos : ∀ l, 0 < 1-(p : ℝ)*(x : ℝ)*(y l : ℝ))
    (j : κ) (N k : ℕ) (hN : 0 < N) (hx : (x : ℝ) < 1) (hk : k < N) :
    (Measure.pi (fun l : κ => aux_cycleConditionalEdge p x (y l)))
      (Set.univ.pi fun l => if l = j then
        aux_cycleGapEvent x (y j) (Set.Ioc ((k : ℝ)*((1-(x : ℝ))/N)) (((k : ℝ)+1)*((1-(x : ℝ))/N)))
        else (aux_cycleGapEvent x (y l) (Set.Ioc 0 ((k : ℝ)*((1-(x : ℝ))/N))))ᶜ) ≤
      ENNReal.ofReal ((p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) * ((1-(x : ℝ))/N) *
        Real.exp (-(k*((1-(x : ℝ))/N))*∑ l ∈ Finset.univ.erase j,
          (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)))) := by
  classical
  have := aux_unitScore_probability
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hΔ : 0 < (1-(x : ℝ))/N := div_pos (by linarith) hNR
  have hkN : ((k : ℝ)+1) ≤ N := by exact_mod_cast hk
  have hkΔ : (k : ℝ)*((1-(x : ℝ))/N) ≤ 1-(x : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hNR]; nlinarith
  have hk1Δ : ((k : ℝ)+1)*((1-(x : ℝ))/N) ≤ 1-(x : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hNR]; nlinarith
  have hk0 : 0 ≤ (k : ℝ)*((1-(x : ℝ))/N) := by positivity
  have hprob (l : κ) := aux_cycle_conditional_edge_probability p x (y l) (hpos l)
  rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), if_pos rfl]
  have hj : aux_cycleConditionalEdge p x (y j)
      (aux_cycleGapEvent x (y j) (Set.Ioc ((k : ℝ)*((1-(x : ℝ))/N)) (((k : ℝ)+1)*((1-(x : ℝ))/N)))) =
      ENNReal.ofReal ((p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ))) *
        ENNReal.ofReal ((1-(x : ℝ))/N) := by
    rw [aux_cycleConditionalEdge, aux_cycle_candidate_density p x (y j) (hpos j) measurableSet_Ioc
      (Set.Ioc_subset_Ioc hk0 hk1Δ), Real.volume_Ioc]
    congr 2
    ring
  have hl (l : κ) (hl : l ∈ Finset.univ.erase j) :
      aux_cycleConditionalEdge p x (y l) ((aux_cycleGapEvent x (y l) (Set.Ioc 0 ((k : ℝ)*((1-(x : ℝ))/N))))ᶜ) ≤
        ENNReal.ofReal (Real.exp (-((p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) *
          ((k : ℝ)*((1-(x : ℝ))/N))))) := by
    rw [measure_compl (aux_cycle_gap_event_measurable x (y l) measurableSet_Ioc) (measure_ne_top _ _),
      measure_univ, aux_cycle_candidate_cdf p x (y l) (hpos l) hk0 hkΔ]
    exact aux_one_sub_ofReal_le (by
      have := hpos l
      have : 0 ≤ (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) :=
        div_nonneg (mul_nonneg p.2.1 (y l).2.1) (hpos l).le
      positivity)
  rw [hj]
  have ha0 : 0 ≤ (p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) :=
    div_nonneg (mul_nonneg p.2.1 (y j).2.1) (hpos j).le
  calc
    _ ≤ (ENNReal.ofReal ((p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ))) *
          ENNReal.ofReal ((1-(x : ℝ))/N)) *
        ∏ l ∈ Finset.univ.erase j, ENNReal.ofReal (Real.exp (-((p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) *
          ((k : ℝ)*((1-(x : ℝ))/N))))) :=
      mul_le_mul' le_rfl (Finset.prod_le_prod' fun l hl' => by
        rw [if_neg (Finset.ne_of_mem_erase hl')]; exact hl l hl')
    _ = _ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum,
        ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul (mul_nonneg ha0 hΔ.le)]
      have key : ∑ l ∈ Finset.univ.erase j, -((p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) *
          ((k : ℝ)*((1-(x : ℝ))/N))) = -((k : ℝ)*((1-(x : ℝ))/N)) * ∑ l ∈ Finset.univ.erase j,
          (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
      rw [key]

lemma aux_exp_geom_sum {A Δ : ℝ} (hA : 0 < A) (hΔ : 0 < Δ) (N : ℕ) :
    Δ * ∑ k ∈ Finset.range N, Real.exp (-((k : ℝ)*Δ)*A) ≤ 1/A + Δ := by
  set s := A*Δ with hs
  have hs0 : 0 < s := mul_pos hA hΔ
  set r := Real.exp (-s) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  have hterm (k : ℕ) : Real.exp (-((k : ℝ)*Δ)*A) = r^k := by
    rw [hr, ← Real.exp_nat_mul]; congr 1; rw [hs]; ring
  simp_rw [hterm]
  have hgeo : ∑ k ∈ Finset.range N, r^k ≤ 1/(1-r) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr0.le hr1
    rwa [← Finset.range_eq_Ico, pow_zero] at this
  have hr' : r ≤ 1/(1+s) := by
    rw [le_div_iff₀ (by linarith), hr]
    have := Real.add_one_le_exp s
    calc Real.exp (-s) * (1+s) ≤ Real.exp (-s) * Real.exp s :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have h1r : s/(1+s) ≤ 1 - r := by
    have : r ≤ 1/(1+s) := hr'
    have e : 1 - 1/(1+s) = s/(1+s) := by field_simp; ring
    linarith
  calc Δ * ∑ k ∈ Finset.range N, r^k ≤ Δ * (1/(1-r)) :=
        mul_le_mul_of_nonneg_left hgeo hΔ.le
    _ ≤ Δ * ((1+s)/s) := by
        apply mul_le_mul_of_nonneg_left _ hΔ.le
        rw [div_le_div_iff₀ (by linarith) hs0]
        have := mul_le_mul_of_nonneg_left h1r (by linarith : (0:ℝ) ≤ 1+s)
        have e : (1+s)*(s/(1+s)) = s := by field_simp
        nlinarith
    _ = 1/A + Δ := by rw [hs]; field_simp

lemma aux_cycle_edge_gt_one_null (p : unitInterval) (x y : unitInterval)
    (hpos : 0 < 1-(p : ℝ)*(x : ℝ)*(y : ℝ)) :
    aux_cycleConditionalEdge p x y {r | 1 < r.2.1} = 0 := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  have hNB : MeasurableSet (aux_nonBlockingEdge (some x) (some y)) := aux_nonBlockingEdge_measurable _ _
  have hT : MeasurableSet {r : Bool × ℝ × ℝ | 1 < r.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have h0 : aux_edgeLaw p {r : Bool × ℝ × ℝ | 1 < r.2.1} = 0 := by
    have : {r : Bool × ℝ × ℝ | 1 < r.2.1} = Set.univ ×ˢ (Set.Ioi (1 : ℝ) ×ˢ Set.univ) := by
      ext r; simp
    rw [this, aux_edgeLaw, Measure.prod_prod, Measure.prod_prod]
    have : aux_unitScore (Set.Ioi 1) = 0 := by
      rw [aux_unitScore, Measure.restrict_apply measurableSet_Ioi]
      have : Set.Ioi (1 : ℝ) ∩ Set.Icc 0 1 = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false, not_and, not_le]; intro h1 h2; linarith
      rw [this]; simp
    rw [this]; simp
  rw [aux_cycleConditionalEdge, ProbabilityTheory.cond_apply hNB]
  rw [measure_mono_null Set.inter_subset_right h0]; simp

lemma aux_cycle_row_dest {κ : Type*} [Fintype κ] [DecidableEq κ] (p : unitInterval)
    (x : unitInterval) (y : κ → unitInterval) (hpos : ∀ l, 0 < 1-(p : ℝ)*(x : ℝ)*(y l : ℝ))
    (hx : (x : ℝ) < 1) (j : κ)
    (hA : 0 < ∑ l ∈ Finset.univ.erase j, (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ))) :
    (Measure.pi (fun l : κ => aux_cycleConditionalEdge p x (y l)))
      {row | aux_cycleRowMinimal x y row j} ≤
      ENNReal.ofReal ((p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) /
        ∑ l ∈ Finset.univ.erase j, (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ))) := by
  classical
  have := aux_unitScore_probability
  have hprob (l : κ) := aux_cycle_conditional_edge_probability p x (y l) (hpos l)
  set μ := Measure.pi (fun l : κ => aux_cycleConditionalEdge p x (y l)) with hμ
  set a := (p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) with ha
  set A := ∑ l ∈ Finset.univ.erase j, (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) with hAdef
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg p.2.1 (y j).2.1) (hpos j).le
  have hT : MeasurableSet {r : Bool × ℝ × ℝ | 1 < r.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have hbad : μ {row | 1 < (row j).2.1} = 0 := by
    have : {row : κ → Bool × ℝ × ℝ | 1 < (row j).2.1} = Function.eval j ⁻¹' {r | 1 < r.2.1} := rfl
    rw [this, (measurePreserving_eval (fun l : κ => aux_cycleConditionalEdge p x (y l)) j).measure_preimage
      hT.nullMeasurableSet]
    exact aux_cycle_edge_gt_one_null p x (y j) (hpos j)
  have hN : ∀ N : ℕ, 0 < N → μ {row | aux_cycleRowMinimal x y row j} ≤
      ENNReal.ofReal (a*(1/A + (1-(x : ℝ))/N)) := by
    intro N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hΔ : 0 < (1-(x : ℝ))/N := div_pos (by linarith) hNR
    set S : ℕ → Set (κ → Bool × ℝ × ℝ) := fun k => Set.univ.pi fun l => if l = j then
        aux_cycleGapEvent x (y j) (Set.Ioc ((k : ℝ)*((1-(x : ℝ))/N)) (((k : ℝ)+1)*((1-(x : ℝ))/N)))
        else (aux_cycleGapEvent x (y l) (Set.Ioc 0 ((k : ℝ)*((1-(x : ℝ))/N))))ᶜ with hS
    have hsub : {row | aux_cycleRowMinimal x y row j} ⊆
        (⋃ k ∈ Finset.range N, S k) ∪ {row | 1 < (row j).2.1} := by
      intro row hrow
      by_cases hle : (row j).2.1 ≤ 1
      · obtain ⟨k, hk, h1, h2⟩ := aux_cycle_row_cover x y j N hN hx row hrow hle
        refine Or.inl (Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩)
        intro l _
        by_cases hl : l = j
        · subst hl; simpa using h1
        · simpa [hl] using h2 l hl
      · exact Or.inr (not_le.mp hle)
    calc
      _ ≤ μ ((⋃ k ∈ Finset.range N, S k) ∪ {row | 1 < (row j).2.1}) := measure_mono hsub
      _ ≤ μ (⋃ k ∈ Finset.range N, S k) + μ {row | 1 < (row j).2.1} := measure_union_le _ _
      _ = μ (⋃ k ∈ Finset.range N, S k) := by rw [hbad, add_zero]
      _ ≤ ∑ k ∈ Finset.range N, μ (S k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (a * ((1-(x : ℝ))/N) *
          Real.exp (-((k : ℝ)*((1-(x : ℝ))/N))*A)) :=
        Finset.sum_le_sum fun k hk => aux_cycle_row_slab p x y hpos j N k hN hx (Finset.mem_range.mp hk)
      _ = ENNReal.ofReal (∑ k ∈ Finset.range N, a * ((1-(x : ℝ))/N) *
          Real.exp (-((k : ℝ)*((1-(x : ℝ))/N))*A)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro k _
        have := Real.exp_nonneg (-((k : ℝ)*((1-(x : ℝ))/N))*A)
        positivity
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have := aux_exp_geom_sum hA hΔ N
        rw [← Finset.mul_sum] at *
        calc a * ((1-(x : ℝ))/N) * ∑ k ∈ Finset.range N, Real.exp (-((k : ℝ)*((1-(x : ℝ))/N))*A) ≤
            a * (1/A + (1-(x : ℝ))/N) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith [this]) ha0
          _ = _ := rfl
  -- pass to the limit
  have hlim : Tendsto (fun N : ℕ => a*(1/A + (1-(x : ℝ))/((N+1 : ℕ) : ℝ))) atTop (𝓝 (a*(1/A + 0))) := by
    refine Tendsto.const_mul _ (tendsto_const_nhds.add ?_)
    exact tendsto_const_div_atTop_nhds_zero_nat (1-(x : ℝ)) |>.comp (tendsto_add_atTop_nat 1)
  have e : a*(1/A + 0) = a/A := by ring
  rw [e] at hlim
  have h := (ENNReal.tendsto_ofReal hlim)
  refine ge_of_tendsto' h fun N => hN (N+1) (Nat.succ_pos _) |>.trans_eq ?_
  rfl

lemma aux_cycle_destination_bound {κ : Type*} [Fintype κ] [DecidableEq κ] (p : unitInterval)
    (hp : 0 < (p : ℝ)) (x : unitInterval) (y : κ → unitInterval)
    (hpos : ∀ l, 0 < 1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) {k₀ : ℝ} (hk₀ : (x : ℝ) ≤ k₀) (hk₀1 : k₀ < 1)
    (j : κ) {T : ℝ} (hT : 1 < T) (hY : T ≤ ∑ l, (y l : ℝ)) :
    (Measure.pi (fun l : κ => aux_cycleConditionalEdge p x (y l)))
      {row | aux_cycleRowMinimal x y row j} ≤
      ENNReal.ofReal ((y j : ℝ) / ((1-k₀)*(T-1))) := by
  classical
  have hx1 : (x : ℝ) < 1 := lt_of_le_of_lt hk₀ hk₀1
  have hyj : (y j : ℝ) ≤ 1 := (y j).2.2
  have hsum : T - 1 ≤ ∑ l ∈ Finset.univ.erase j, (y l : ℝ) := by
    have := Finset.sum_erase_add Finset.univ (fun l => (y l : ℝ)) (Finset.mem_univ j)
    linarith
  have hAge : (p : ℝ)*(T-1) ≤ ∑ l ∈ Finset.univ.erase j,
      (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) := by
    calc (p : ℝ)*(T-1) ≤ (p : ℝ)*∑ l ∈ Finset.univ.erase j, (y l : ℝ) :=
          mul_le_mul_of_nonneg_left hsum hp.le
      _ = ∑ l ∈ Finset.univ.erase j, (p : ℝ)*(y l : ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun l _ => by
          have hd := hpos l
          have hd1 : 1-(p : ℝ)*(x : ℝ)*(y l : ℝ) ≤ 1 := by
            nlinarith [mul_nonneg (mul_nonneg p.2.1 x.2.1) (y l).2.1]
          rw [le_div_iff₀ hd]
          nlinarith [mul_nonneg p.2.1 (y l).2.1]
  have hApos : 0 < ∑ l ∈ Finset.univ.erase j, (p : ℝ)*(y l : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y l : ℝ)) :=
    lt_of_lt_of_le (mul_pos hp (by linarith)) hAge
  refine (aux_cycle_row_dest p x y hpos hx1 j hApos).trans (ENNReal.ofReal_le_ofReal ?_)
  have haj : (p : ℝ)*(y j : ℝ)/(1-(p : ℝ)*(x : ℝ)*(y j : ℝ)) ≤ (p : ℝ)*(y j : ℝ)/(1-k₀) := by
    apply div_le_div_of_nonneg_left (mul_nonneg p.2.1 (y j).2.1) (by linarith)
    have : (p : ℝ)*(x : ℝ)*(y j : ℝ) ≤ (x : ℝ) := by
      nlinarith [mul_le_mul p.2.2 (y j).2.2 (y j).2.1 zero_le_one, x.2.1, p.2.1, (y j).2.1,
        mul_nonneg x.2.1 (y j).2.1, mul_nonneg p.2.1 x.2.1]
    linarith
  have h1k : 0 < 1-k₀ := by linarith
  have hT1 : 0 < T-1 := by linarith
  calc _ ≤ ((p : ℝ)*(y j : ℝ)/(1-k₀)) / ((p : ℝ)*(T-1)) :=
        div_le_div₀ (div_nonneg (mul_nonneg p.2.1 (y j).2.1) h1k.le) haj
          (mul_pos hp hT1) hAge
    _ = _ := by field_simp

lemma aux_cycle_bigset_card {n : ℕ} (x : Fin n → unitInterval) {c : ℝ} (hc : 0 < c)
    (hX : ∑ i, (x i : ℝ) ≤ 3*n/Real.sqrt c) :
    (((Finset.univ.filter fun i => c^(-(1/4 : ℝ)) < (x i : ℝ)).card : ℕ) : ℝ) ≤
      3*n*c^(-(1/4 : ℝ)) := by
  set B := Finset.univ.filter fun i => c^(-(1/4 : ℝ)) < (x i : ℝ) with hB
  have hk : 0 < c^(-(1/4 : ℝ)) := Real.rpow_pos_of_pos hc _
  have h1 : (B.card : ℝ) * c^(-(1/4 : ℝ)) ≤ ∑ i, (x i : ℝ) := by
    calc (B.card : ℝ) * c^(-(1/4 : ℝ)) = ∑ _i ∈ B, c^(-(1/4 : ℝ)) := by simp [mul_comm]
      _ ≤ ∑ i ∈ B, (x i : ℝ) := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i, (x i : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => (x i).2.1)
  have hs : Real.sqrt c = c^(1/2 : ℝ) := Real.sqrt_eq_rpow c
  have hk2 : (c^(-(1/4 : ℝ)))^2 = (Real.sqrt c)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, hs, ← Real.rpow_neg hc.le]; norm_num
  have h3 : (B.card : ℝ) * c^(-(1/4 : ℝ)) ≤ 3*n*c^(-(1/4 : ℝ)) * c^(-(1/4 : ℝ)) := by
    calc _ ≤ 3*n/Real.sqrt c := h1.trans hX
      _ = 3*n*(c^(-(1/4 : ℝ)))^2 := by rw [hk2, div_eq_mul_inv]
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 hk

lemma aux_subset_chernoff {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (D : ∀ i, Ω i → ℝ) (hD : ∀ i, Measurable (D i))
    {l : ℝ} (hl : 0 ≤ l) (hint : ∀ i, Integrable (fun ω => Real.exp (l * D i ω)) (μ i))
    (hmgf : ∀ i, ∫ ω, Real.exp (l * D i ω) ∂μ i ≤ 2) (S : Finset (Fin n)) (t : ℝ) :
    (Measure.pi μ).real {ω | t ≤ ∑ i ∈ S, D i (ω i)} ≤ Real.exp (-l*t) * 2^S.card := by
  classical
  let P := Measure.pi μ
  have hY (i : Fin n) : Measurable (fun ω : (i : Fin n) → Ω i => D i (ω i)) := (hD i).comp (measurable_pi_apply i)
  have hind : ProbabilityTheory.iIndepFun (fun i (ω : (i : Fin n) → Ω i) => D i (ω i)) P :=
    ProbabilityTheory.iIndepFun_pi (fun i => (hD i).aemeasurable)
  have hintP (i : Fin n) : Integrable (fun ω : (i : Fin n) → Ω i => Real.exp (l * D i (ω i))) P := by
    have := (measurePreserving_eval μ i).integrable_comp_of_integrable (hint i)
    exact this
  have hsum : (∑ i ∈ S, fun ω : (i : Fin n) → Ω i => D i (ω i)) = fun ω => ∑ i ∈ S, D i (ω i) := by
    ext ω; simp
  have hI := hind.integrable_exp_mul_sum (t := l) hY (s := S) (fun i _ => hintP i)
  have hch := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := P)
    (X := ∑ i ∈ S, fun ω : (i : Fin n) → Ω i => D i (ω i)) t hl hI
  rw [hsum] at hch
  refine hch.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  have := hind.mgf_sum (t := l) hY S
  rw [hsum] at this
  rw [this]
  calc ∏ i ∈ S, ProbabilityTheory.mgf (fun ω : (i : Fin n) → Ω i => D i (ω i)) P l ≤ ∏ _i ∈ S, (2 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact integral_nonneg fun _ => (Real.exp_pos _).le
        · intro i _
          unfold ProbabilityTheory.mgf
          have h := integral_map (μ := P) (measurable_pi_apply i).aemeasurable
            (f := fun x => Real.exp (l * D i x))
            ((hint i).1.mono_measure (by rw [(measurePreserving_eval μ i).map_eq]))
          rw [(measurePreserving_eval μ i).map_eq] at h
          rw [← h]
          exact hmgf i
    _ = 2^S.card := by simp

lemma aux_small_ratio_exists (d : ℝ) (hd : 0 < d) :
    ∃ ρ > 0, ρ ≤ d/96 ∧ ∀ n u : ℕ, 0 < n → u ≤ n → (u : ℝ)/n ≤ ρ →
      (n.choose u : ℝ)^2 ≤ Real.exp ((d/24)*n) := by
  obtain ⟨ρ, hρ, h⟩ := aux_choose_square_small_ratio (d/24) (by positivity)
  exact ⟨min ρ (d/96), lt_min hρ (by positivity), min_le_right _ _, fun n u hn hu hr =>
    h n u hn hu (hr.trans (min_le_left _ _))⟩

lemma aux_small_sum_tail {n : ℕ} (hn : 0 < n) {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (D : ∀ i, Ω i → ℝ)
    (hD : ∀ i, Measurable (D i)) {d ρ l t : ℝ} (hd : 0 < d) (hρ : 0 < ρ) (hρd : ρ ≤ d/96)
    (hch : ∀ n u : ℕ, 0 < n → u ≤ n → (u : ℝ)/n ≤ ρ → (n.choose u : ℝ)^2 ≤ Real.exp ((d/24)*n))
    (hl : 0 ≤ l) (hint : ∀ i, Integrable (fun ω => Real.exp (l * D i ω)) (μ i))
    (hmgf : ∀ i, ∫ ω, Real.exp (l * D i ω) ∂μ i ≤ 2) (hlt : d*n/24 ≤ l*t) :
    (Measure.pi μ).real {ω | ∃ S : Finset (Fin n), (S.card : ℝ) ≤ ρ*n ∧
      t ≤ ∑ i ∈ S, D i (ω i)} ≤ ((n : ℝ)+1)*Real.exp (-(d*n/96)) := by
  classical
  let P := Measure.pi μ
  let F : Finset (Finset (Fin n)) := Finset.univ.filter fun S => (S.card : ℝ) ≤ ρ*n
  have hsets : {ω : (i : Fin n) → Ω i | ∃ S : Finset (Fin n), (S.card : ℝ) ≤ ρ*n ∧ t ≤ ∑ i ∈ S, D i (ω i)} =
      ⋃ S ∈ F, {ω | t ≤ ∑ i ∈ S, D i (ω i)} := by
    ext ω; simp [F]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm (S : Finset (Fin n)) (hS : S ∈ F) :
      P.real {ω | t ≤ ∑ i ∈ S, D i (ω i)} ≤ Real.exp (-(d*n/24) + d*n/96) := by
    have hSc : (S.card : ℝ) ≤ ρ*n := (Finset.mem_filter.mp hS).2
    refine (aux_subset_chernoff μ D hD hl hint hmgf S t).trans ?_
    have h2 : (2 : ℝ)^S.card ≤ Real.exp (d*n/96) := by
      calc (2 : ℝ)^S.card ≤ (Real.exp 1)^S.card := by
            apply pow_le_pow_left₀ (by norm_num)
            have := Real.add_one_le_exp (1:ℝ); linarith [Real.exp_one_gt_d9]
        _ = Real.exp (S.card) := by rw [← Real.exp_nat_mul]; simp
        _ ≤ Real.exp (d*n/96) := Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-l*t) * 2^S.card ≤ Real.exp (-(d*n/24)) * Real.exp (d*n/96) :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h2 (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]
  have hcard : (F.card : ℝ) ≤ ((n : ℝ)+1)*Real.exp (d*n/48) := by
    have hF : F ⊆ ((Finset.range (n+1)).filter (fun k : ℕ => (k : ℝ) ≤ ρ*n)).biUnion
        (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
      intro S hS
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_powersetCard]
      refine ⟨S.card, ⟨by have := Finset.card_le_univ S; simp at this; omega, (Finset.mem_filter.mp hS).2⟩,
        Finset.subset_univ _, rfl⟩
    have h1 := Finset.card_le_card hF
    refine (Nat.cast_le.mpr (h1.trans Finset.card_biUnion_le)).trans ?_
    push_cast
    calc ∑ k ∈ (Finset.range (n+1)).filter (fun k : ℕ => (k : ℝ) ≤ ρ*n),
          ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).card : ℝ)
        ≤ ∑ _k ∈ (Finset.range (n+1)).filter (fun k : ℕ => (k : ℝ) ≤ ρ*n), Real.exp (d*n/48) := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          have := hch n k hn (by have := Finset.mem_range.mp hk1; omega)
            (by rw [div_le_iff₀ hnR]; linarith)
          have h2 : (n.choose k : ℝ) ≤ Real.exp (d*n/48) := by
            apply le_of_sq_le_sq _ (Real.exp_nonneg _)
            calc (n.choose k : ℝ)^2 ≤ Real.exp ((d/24)*n) := this
              _ = (Real.exp (d*n/48))^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          exact h2
      _ ≤ ((n : ℝ)+1) * Real.exp (d*n/48) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          have : ((Finset.range (n+1)).filter (fun k : ℕ => (k : ℝ) ≤ ρ*n)).card ≤ n+1 :=
            (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
          exact_mod_cast this
  rw [hsets]
  calc P.real (⋃ S ∈ F, {ω | t ≤ ∑ i ∈ S, D i (ω i)}) ≤ ∑ S ∈ F, P.real {ω | t ≤ ∑ i ∈ S, D i (ω i)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ F, Real.exp (-(d*n/24) + d*n/96) := Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * Real.exp (-(d*n/24) + d*n/96) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((n : ℝ)+1)*Real.exp (d*n/48)) * Real.exp (-(d*n/24) + d*n/96) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma aux_cycle_small_tail (d : ℝ) (hd : 0 < d) :
    ∃ ρ > 0, ∀ {n : ℕ}, 144 ≤ n → ∀ (p : unitInterval), 0 < (p : ℝ) →
      ∀ (x y : Fin n → unitInterval),
      (∀ i, ∀ j ∈ Finset.univ.erase i, 0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) →
      (n : ℝ)/(6*Real.sqrt ((p : ℝ)*n)) ≤ ∑ j, (y j : ℝ) →
      (Measure.pi (fun i : Fin n => aux_cycleRowLaw p (x i)
          (fun j : (Finset.univ.erase i : Finset (Fin n)) => y j))).real
        {rows | ∃ S : Finset (Fin n), (S.card : ℝ) ≤ ρ*n ∧
          d*n/Real.sqrt ((p : ℝ)*n) ≤ ∑ i ∈ S, aux_cycleMinGap (x i)
            (fun j : (Finset.univ.erase i : Finset (Fin n)) => y j) (rows i)} ≤
        ((n : ℝ)+1)*Real.exp (-(d*n/96)) := by
  obtain ⟨ρ, hρ, hρd, hch⟩ := aux_small_ratio_exists d hd
  refine ⟨ρ, hρ, fun {n} hn p hp x y hpos hY => ?_⟩
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hs : 0 < Real.sqrt ((p : ℝ)*n) := Real.sqrt_pos.mpr (by positivity)
  set z := fun (i : Fin n) (j : (Finset.univ.erase i : Finset (Fin n))) => (y j : unitInterval) with hz
  have hprob (i : Fin n) : IsProbabilityMeasure (aux_cycleRowLaw p (x i) (z i)) := by
    have (j : (Finset.univ.erase i : Finset (Fin n))) :
        IsProbabilityMeasure (aux_cycleConditionalEdge p (x i) (z i j)) :=
      aux_cycle_conditional_edge_probability p (x i) (z i j) (hpos i j j.2)
    unfold aux_cycleRowLaw; infer_instance
  set r := (p : ℝ)*((∑ j, (y j : ℝ))-1) with hr
  have hbig := aux_cycle_gap_rate_large hn p hp hY
  have hr0 : 0 ≤ r/2 := by
    have : 0 < Real.sqrt ((p : ℝ)*n)/24 := by positivity
    rw [hr]; linarith
  have hint (i : Fin n) : Integrable (fun ω => Real.exp (r/2 * aux_cycleMinGap (x i) (z i) ω))
      (aux_cycleRowLaw p (x i) (z i)) ∧
      ∫ ω, Real.exp (r/2 * aux_cycleMinGap (x i) (z i) ω) ∂aux_cycleRowLaw p (x i) (z i) ≤ 2 := by
    have hm := (aux_cycle_gap_mgf hn p hp (x i) y i (hpos i) hY).2
    have hmeas : Measurable (fun ω => Real.exp (r/2 * aux_cycleMinGap (x i) (z i) ω)) :=
      (Real.measurable_exp.comp ((aux_cycle_min_gap_measurable (x i) (z i)).const_mul _))
    have hnn : 0 ≤ᵐ[aux_cycleRowLaw p (x i) (z i)] fun ω => Real.exp (r/2 * aux_cycleMinGap (x i) (z i) ω) :=
      Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
    have hfin : HasFiniteIntegral (fun ω => Real.exp (r/2 * aux_cycleMinGap (x i) (z i) ω))
        (aux_cycleRowLaw p (x i) (z i)) := by
      rw [hasFiniteIntegral_iff_ofReal hnn]
      exact lt_of_le_of_lt hm (by norm_num)
    refine ⟨⟨hmeas.aestronglyMeasurable, hfin⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (hm.trans (by norm_num))
  refine (aux_small_sum_tail hn0 (fun i => aux_cycleRowLaw p (x i) (z i))
    (fun i => aux_cycleMinGap (x i) (z i)) (fun i => aux_cycle_min_gap_measurable (x i) (z i))
    hd hρ hρd hch hr0 (fun i => (hint i).1) (fun i => (hint i).2) ?_)
  have : d*n/24 = (Real.sqrt ((p : ℝ)*n)/24) * (d*n/Real.sqrt ((p : ℝ)*n)) := by field_simp
  rw [this]
  exact mul_le_mul (by rw [hr]; linarith) le_rfl (by positivity) hr0

def aux_SparseDiameterLimit : Prop :=
  ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ (p : ∀ i, unitInterval) {c₀ : ℝ}, 0 < c₀ →
    Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop (𝓝 c₀) →
    ∀ v > 0, Tendsto (fun i => marketLaw (ns i) (p i) {ω | v ≤ aux_marketRankDiameter (p i) ω})
      atTop (𝓝 0)

lemma aux_sparse_zero_ns {ns : ℕ → ℕ} {p : ∀ i, unitInterval}
    (hc : Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop (𝓝 0)) {a : ℝ} (ha : a < 3 / 2) :
    Tendsto (fun i => marketLaw (ns i) (p i) (hyperbolaEvent (ns i) (p i) a)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hc).div_const (3 / 2 - a)
  have h' : Tendsto (fun i => ENNReal.ofReal (Real.sqrt ((p i : ℝ) * (ns i : ℝ)) / (3 / 2 - a)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => bot_le) (fun i => aux_sparse_zero_bound (ns i) (p i) ha)

lemma aux_sparse_positive_ns {ns : ℕ → ℕ} {p : ∀ i, unitInterval} {a : ℝ} (ha : a < 5 / 12)
    (hlim : ∀ v > 0, Tendsto (fun i => marketLaw (ns i) (p i)
      {ω | v ≤ aux_marketRankDiameter (p i) ω}) atTop (𝓝 0)) :
    Tendsto (fun i => marketLaw (ns i) (p i) (hyperbolaEvent (ns i) (p i) a)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hlim (5 / 6 - 2*a) (by linarith)) (fun _ => bot_le) fun i => measure_mono ?_
  intro ω hω
  obtain ⟨M, N, hM, hN, hx⟩ := aux_hyperbola_forces_diameter hω
  refine hx.trans ?_
  change _ ≤ (aux_wifeRankDiameter ω.1 ω.2).toReal / Real.sqrt ((p i : ℝ) * ((ns i : ℕ) : ℝ)^3)
  exact div_le_div_of_nonneg_right (aux_wife_rank_difference_le_diameter hM hN) (Real.sqrt_nonneg _)

lemma aux_hyperbola_endpoint {n : ℕ} {p : unitInterval} {ε : ℝ}
    {ω : Profile n × Admissibility n} (h : ω ∈ hyperbolaEvent n p ε) :
    ∃ M : PartialMatching n, IsPartialStable ω.1 ω.2 M ∧
      max |(totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p : ℝ) * (n : ℝ)^3) - 3/2|
        |(totalHusbandRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p : ℝ) * (n : ℝ)^3) - (3/2 : ℝ)⁻¹| ≤ ε := by
  obtain ⟨_, _, _, he⟩ := h
  obtain ⟨M, hM, hm⟩ := he (3 / 2) ⟨by norm_num, le_rfl⟩
  exact ⟨M, hM, hm⟩

lemma aux_lower_sequence_of (hsp : aux_SparseDiameterLimit) {C : ℝ} (hC : 0 < C) (hC' : C < 9/4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ (p : ∀ i, unitInterval),
      (∀ᶠ i in atTop, (p i : ℝ)*(ns i : ℝ) ≤ C*(Real.log (ns i))^2) →
      Tendsto (fun i => marketLaw (ns i) (p i) (hyperbolaEvent (ns i) (p i) ε)) atTop (𝓝 0) := by
  obtain ⟨a, ha, hend⟩ := aux_below_endpoint hC hC'
  refine ⟨min a (1/12), lt_min ha (by norm_num), fun {ns} hns p hcC => ?_⟩
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  set c : ℕ → ℝ := fun k => (p (φ k) : ℝ) * (ns (φ k) : ℝ) with hc
  by_cases hcinf : Tendsto c atTop atTop
  · refine ⟨id, ?_⟩
    have := hend (hns.comp hφ) (fun k => p (φ k)) hcinf (hφ.eventually hcC)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le) fun k => ?_
    apply measure_mono
    intro ω hω
    obtain ⟨M, hM, hmax⟩ := aux_hyperbola_endpoint hω
    exact ⟨M, hM, hmax.trans (min_le_left _ _)⟩
  · -- c is bounded along a subsequence
    have hfreq : ∃ B : ℝ, ∃ᶠ k in atTop, c k ≤ B := by
      by_contra hcon
      push_neg at hcon
      apply hcinf
      refine tendsto_atTop.mpr fun B => ?_
      filter_upwards [hcon B] with k hk
      exact hk.le
    obtain ⟨B, hB⟩ := hfreq
    obtain ⟨ψ, hψ, hψB⟩ := Filter.extraction_of_frequently_atTop hB
    refine ⟨ψ, ?_⟩
    have hε : min a (1/12) < 5/12 := (min_le_right _ _).trans_lt (by norm_num)
    have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
    refine aux_sparse_bounded (c := fun k => c (ψ k))
      (prob := fun k => marketLaw (ns (φ (ψ k))) (p (φ (ψ k)))
        (hyperbolaEvent (ns (φ (ψ k))) (p (φ (ψ k))) (min a (1/12)))) B
      (fun k => ⟨mul_nonneg (p _).2.1 (Nat.cast_nonneg _), hψB k⟩) ?_ ?_
    · intro s hs hs0
      exact aux_sparse_zero_ns (ns := fun k => ns (φ (ψ (s k)))) (p := fun k => p (φ (ψ (s k))))
        hs0 (by linarith [hε])
    · intro s hs d hd hsd
      have hns' : Tendsto (fun k => ns (φ (ψ (s k)))) atTop atTop :=
        hns.comp (hφ.comp (hψt.comp hs.tendsto_atTop))
      exact aux_sparse_positive_ns (ns := fun k => ns (φ (ψ (s k)))) (p := fun k => p (φ (ψ (s k)))) hε
        (hsp hns' (fun k => p (φ (ψ (s k)))) hd hsd)

def aux_UpperSeq : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop →
    ∀ (p : ∀ i, unitInterval),
      (∀ᶠ i in atTop, (9/4 : ℝ)*(1+δ)*(Real.log (ns i))^2 ≤ (p i : ℝ)*(ns i : ℝ)) →
      Tendsto (fun i => marketLaw (ns i) (p i) (hyperbolaEvent (ns i) (p i) ε)ᶜ) atTop (𝓝 0)

lemma aux_main_of (hU : aux_UpperSeq) (hsp : aux_SparseDiameterLimit) :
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
  refine ⟨aux_pStar, ?_, ?_⟩
  · filter_upwards [aux_threshold_choice] with n hn
    exact hn.2.1
  · intro δ hδ
    obtain ⟨hC0, hC1, hreg⟩ := aux_threshold_regions hδ
    refine ⟨fun ε hε => ?_, ?_⟩
    · refine aux_sequence_to_isup (fun n (p : {p : unitInterval // (aux_pStar n : ℝ) +
          δ * min (aux_pStar n : ℝ) (1 - (aux_pStar n : ℝ)) ≤ (p : ℝ)}) =>
            marketLaw n p.1 (hyperbolaEvent n p.1 ε)ᶜ) ?_
      intro ns hns p
      have hns' : Tendsto ns atTop atTop := hns.tendsto_atTop
      refine hU δ hδ.1 ε hε hns' (fun i => (p i).1) ?_
      filter_upwards [hns'.eventually hreg] with i hi
      exact (hi (p i).1).1 (p i).2
    · obtain ⟨ε, hε, hlow⟩ := aux_lower_sequence_of hsp hC0 hC1
      refine ⟨ε, hε, ?_⟩
      refine aux_sequence_to_isup (fun n (p : {p : unitInterval // (p : ℝ) ≤ (aux_pStar n : ℝ) -
          δ * min (aux_pStar n : ℝ) (1 - (aux_pStar n : ℝ))}) =>
            marketLaw n p.1 (hyperbolaEvent n p.1 ε)) ?_
      intro ns hns p
      have hns' : Tendsto ns atTop atTop := hns.tendsto_atTop
      refine hlow hns' (fun i => (p i).1) ?_
      filter_upwards [hns'.eventually hreg] with i hi
      exact (hi (p i).1).2 (p i).2

lemma aux_inj_perm_extend {ℓ n : ℕ} (f g : Fin ℓ ↪ Fin n) :
    ∃ π : Equiv.Perm (Fin n), ∀ k, π (f k) = g k := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  exact ⟨π, hπ⟩

lemma aux_uniform_of_invariant {ℓ n : ℕ} [MeasurableSpace (Fin ℓ ↪ Fin n)]
    (ν : Measure (Fin ℓ ↪ Fin n))
    (hinv : ∀ (π : Equiv.Perm (Fin n)) (f : Fin ℓ ↪ Fin n),
      ν {f} = ν {f.trans π.toEmbedding}) (f g : Fin ℓ ↪ Fin n) : ν {f} = ν {g} := by
  obtain ⟨π, hπ⟩ := aux_inj_perm_extend f g
  rw [hinv π f]
  congr 2
  ext k; simp [hπ]

lemma aux_uniform_mass {ℓ n : ℕ} [MeasurableSpace (Fin ℓ ↪ Fin n)]
    [MeasurableSingletonClass (Fin ℓ ↪ Fin n)] (ν : Measure (Fin ℓ ↪ Fin n))
    (hinv : ∀ (π : Equiv.Perm (Fin n)) (f : Fin ℓ ↪ Fin n),
      ν {f} = ν {f.trans π.toEmbedding}) (f : Fin ℓ ↪ Fin n) :
    ν {f} * (n.descFactorial ℓ : ENNReal) = ν Set.univ := by
  have h1 : ν Set.univ = ∑ g : Fin ℓ ↪ Fin n, ν {g} := by
    rw [sum_measure_singleton, Finset.coe_univ]
  rw [h1, Finset.sum_congr rfl (fun g _ => aux_uniform_of_invariant ν hinv g f)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, mul_comm]

lemma aux_row_relabel_law (n : ℕ) (p : unitInterval) (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun r : Fin n → Bool × ℝ × ℝ => fun w => r (π w))
      (Measure.pi fun _ : Fin n => aux_edgeLaw p) (Measure.pi fun _ : Fin n => aux_edgeLaw p) := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _, ?_⟩
  have h := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Fin n => aux_edgeLaw p) π.injective
  simpa only [Measure.infinitePi_eq_pi] using h

lemma aux_row_relabel_event (n : ℕ) (p : unitInterval) (π : Equiv.Perm (Fin n))
    (E : Set (Fin n → Bool × ℝ × ℝ)) (hE : MeasurableSet E) :
    (Measure.pi fun _ : Fin n => aux_edgeLaw p) ((fun r => fun w => r (π w)) ⁻¹' E) =
      (Measure.pi fun _ : Fin n => aux_edgeLaw p) E :=
  (aux_row_relabel_law n p π).measure_preimage hE.nullMeasurableSet

def aux_sortedAllowed {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Fin n → Bool) : List (Fin n) :=
  (List.ofFn σ).filter A

noncomputable def aux_rowAllowed {n : ℕ} (r : Fin n → Bool × ℝ × ℝ) : List (Fin n) :=
  aux_sortedAllowed (Tuple.sort fun w => (r w).2.1) (fun w => (r w).1)

lemma aux_sorted_allowed_nodup {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Fin n → Bool) :
    (aux_sortedAllowed σ A).Nodup :=
  (List.nodup_ofFn_ofInjective σ.injective).filter _

lemma aux_mem_sorted_allowed {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Fin n → Bool) (w : Fin n) :
    w ∈ aux_sortedAllowed σ A ↔ A w = true := by
  simp [aux_sortedAllowed, σ.surjective w]

lemma aux_row_allowed_measurable {n : ℕ} [MeasurableSpace (List (Fin n))] :
    Measurable (@aux_rowAllowed n) := by
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hS : Measurable (fun r : Fin n → Bool × ℝ × ℝ => Tuple.sort fun w => (r w).2.1) :=
    (aux_sort_measurable n).comp (measurable_pi_iff.mpr fun _ =>
      measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _)))
  have hA : Measurable (fun r : Fin n → Bool × ℝ × ℝ => fun w => (r w).1) :=
    measurable_pi_iff.mpr fun _ => measurable_fst.comp (measurable_pi_apply _)
  have hF : Measurable (fun z : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      aux_sortedAllowed z.1 z.2) := Measurable.of_discrete
  exact hF.comp (hS.prodMk hA)

lemma aux_row_allowed_relabel {n : ℕ} (r : Fin n → Bool × ℝ × ℝ)
    (π : Equiv.Perm (Fin n)) (hr : Function.Injective (fun w => (r w).2.1)) :
    aux_rowAllowed (fun w => r (π w)) = (aux_rowAllowed r).map π.symm := by
  let x : Fin n → ℝ := fun w => (r w).2.1
  let A : Fin n → Bool := fun w => (r w).1
  have hs : Tuple.sort (x ∘ π) = (Tuple.sort x).trans π.symm := by
    apply Equiv.ext
    intro i
    apply π.injective
    apply hr
    simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using
      congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := x) (σ := π)) i
  change aux_sortedAllowed (Tuple.sort (x ∘ π)) (A ∘ π) =
    (aux_sortedAllowed (Tuple.sort x) A).map π.symm
  rw [hs]
  change (List.ofFn (π.symm ∘ Tuple.sort x)).filter (A ∘ π) =
    ((List.ofFn (Tuple.sort x)).filter A).map π.symm
  rw [← List.map_ofFn, List.filter_map]
  congr 1
  simp [Function.comp_def]

lemma aux_row_score_no_ties (n : ℕ) (p : unitInterval) :
    ∀ᵐ r : Fin n → Bool × ℝ × ℝ ∂Measure.pi (fun _ : Fin n => aux_edgeLaw p),
      Function.Injective (fun w => (r w).2.1) := by
  have := aux_unitScore_probability
  have : NullSingletonClass aux_unitScore := ⟨aux_score_singleton_null⟩
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  have hproj : MeasurePreserving (fun z : Bool × ℝ × ℝ => z.2.1) (aux_edgeLaw p) aux_unitScore :=
    (measurePreserving_fst (μ := aux_unitScore) (ν := aux_unitScore)).comp
      (by unfold aux_edgeLaw; exact measurePreserving_snd)
  have hrow : MeasurePreserving (fun r : Fin n → Bool × ℝ × ℝ => fun w => (r w).2.1)
      (Measure.pi fun _ : Fin n => aux_edgeLaw p) (Measure.pi fun _ : Fin n => aux_unitScore) :=
    measurePreserving_pi _ _ fun _ => hproj
  exact hrow.quasiMeasurePreserving.ae (aux_scores_no_ties aux_unitScore)

lemma aux_row_allowed_mass_invariant {n ℓ : ℕ} (p : unitInterval)
    (π : Equiv.Perm (Fin n)) (f : Fin ℓ ↪ Fin n) :
    let μ := Measure.pi fun _ : Fin n => aux_edgeLaw p
    μ {r | aux_rowAllowed r = List.ofFn f} =
      μ {r | aux_rowAllowed r = List.ofFn (f.trans π.toEmbedding)} := by
  let : MeasurableSpace (List (Fin n)) := ⊤
  let E := {r : Fin n → Bool × ℝ × ℝ | aux_rowAllowed r = List.ofFn f}
  have hE : MeasurableSet E := aux_row_allowed_measurable (measurableSet_singleton _)
  dsimp only
  rw [← aux_row_relabel_event n p π E hE]
  apply measure_congr
  filter_upwards [aux_row_score_no_ties n p] with r hr
  change (aux_rowAllowed (fun w => r (π w)) = List.ofFn f) ↔
    (aux_rowAllowed r = List.ofFn (f.trans π.toEmbedding))
  rw [aux_row_allowed_relabel r π hr]
  have he : List.ofFn (f.trans π.toEmbedding) = (List.ofFn f).map π := by
    rw [List.map_ofFn]
    rfl
  rw [he]
  constructor
  · intro h
    have hh := congrArg (List.map π) h
    simpa [List.map_map, Function.comp_def] using hh
  · intro h
    rw [h]
    simp [Function.comp_def]

lemma aux_ofFn_embedding_range {n ℓ : ℕ} :
    Set.range (fun f : Fin ℓ ↪ Fin n => List.ofFn f) =
      {l | l.length = ℓ ∧ l.Nodup} := by
  ext l
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨List.length_ofFn, List.nodup_ofFn_ofInjective f.injective⟩
  · intro hl
    change l.length = ℓ ∧ l.Nodup at hl
    obtain ⟨hlen, hnodup⟩ := hl
    subst ℓ
    exact ⟨⟨l.get, hnodup.injective_get⟩, List.ofFn_get l⟩

lemma aux_row_allowed_length_mass {n ℓ : ℕ} (p : unitInterval) (f : Fin ℓ ↪ Fin n) :
    let μ := Measure.pi fun _ : Fin n => aux_edgeLaw p
    μ {r | aux_rowAllowed r = List.ofFn f} * (n.descFactorial ℓ : ENNReal) =
      μ {r | (aux_rowAllowed r).length = ℓ} := by
  let : MeasurableSpace (List (Fin n)) := ⊤
  let : MeasurableSpace (Fin ℓ ↪ Fin n) := ⊤
  let μ := Measure.pi fun _ : Fin n => aux_edgeLaw p
  let g : (Fin ℓ ↪ Fin n) → List (Fin n) := fun f => List.ofFn f
  have hg : MeasurableEmbedding g :=
    ⟨fun a b hab => by
      apply Function.Embedding.ext
      intro i
      exact congrFun (List.ofFn_injective hab) i, Measurable.of_discrete, fun _ _ => trivial⟩
  let ν := (μ.map aux_rowAllowed).comap g
  have hsing (a : Fin ℓ ↪ Fin n) : ν {a} =
      μ {r | aux_rowAllowed r = List.ofFn a} := by
    dsimp only [ν]
    rw [hg.comap_apply _ _, Set.image_singleton,
      Measure.map_apply aux_row_allowed_measurable (measurableSet_singleton _)]
    rfl
  have huniv : ν Set.univ = μ {r | (aux_rowAllowed r).length = ℓ} := by
    dsimp only [ν]
    rw [hg.comap_apply _ _, Set.image_univ, aux_ofFn_embedding_range,
      Measure.map_apply aux_row_allowed_measurable (by trivial)]
    congr 1
    ext r
    exact and_iff_left (aux_sorted_allowed_nodup _ _)
  change μ {r | aux_rowAllowed r = List.ofFn f} * (n.descFactorial ℓ : ENNReal) =
    μ {r | (aux_rowAllowed r).length = ℓ}
  rw [← huniv, ← hsing]
  exact aux_uniform_mass ν (fun π a => by
    rw [hsing, hsing]
    exact aux_row_allowed_mass_invariant p π a) f

lemma aux_row_allowed_cond_mass {n ℓ : ℕ} (p : unitInterval) (f : Fin ℓ ↪ Fin n)
    (hpos : (Measure.pi fun _ : Fin n => aux_edgeLaw p)
      {r | (aux_rowAllowed r).length = ℓ} ≠ 0) :
    let μ := Measure.pi fun _ : Fin n => aux_edgeLaw p
    ProbabilityTheory.cond μ {r | (aux_rowAllowed r).length = ℓ}
      {r | aux_rowAllowed r = List.ofFn f} = (n.descFactorial ℓ : ENNReal)⁻¹ := by
  let : MeasurableSpace (List (Fin n)) := ⊤
  let μ := Measure.pi fun _ : Fin n => aux_edgeLaw p
  let E := {r : Fin n → Bool × ℝ × ℝ | (aux_rowAllowed r).length = ℓ}
  let T := {r : Fin n → Bool × ℝ × ℝ | aux_rowAllowed r = List.ofFn f}
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  have hE : MeasurableSet E :=
    aux_row_allowed_measurable (t := {l | l.length = ℓ}) (by trivial)
  have hT : T ⊆ E := fun r (hr : aux_rowAllowed r = List.ofFn f) => by
    simp [E, hr]
  have hcard : (n.descFactorial ℓ : ENNReal) ≠ 0 := by
    intro h
    apply hpos
    simpa [h] using (aux_row_allowed_length_mass p f).symm
  change ProbabilityTheory.cond μ E T = _
  have hTpos : μ T ≠ 0 := by
    intro hz
    apply hpos
    change μ E = 0
    have hmass : μ T * (n.descFactorial ℓ : ENNReal) = μ E := aux_row_allowed_length_mass p f
    rw [← hmass, hz, zero_mul]
  rw [ProbabilityTheory.cond_apply hE, Set.inter_eq_right.mpr hT,
    ← aux_row_allowed_length_mass p f, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inr hcard), mul_comm (μ T)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hTpos (measure_ne_top μ T), mul_one]

noncomputable def aux_proposerEdgeLaw (p : unitInterval) : Measure (Bool × ℝ) :=
  (ProbabilityTheory.bernoulliMeasure true false p).prod aux_unitScore

lemma aux_proposer_row_measurable {n : ℕ} [MeasurableSpace (List (Fin n))] :
    Measurable (fun r : Fin n → Bool × ℝ =>
      aux_sortedAllowed (Tuple.sort fun j => (r j).2) (fun j => (r j).1)) := by
  change Measurable (aux_rowAllowed ∘ fun r : Fin n → Bool × ℝ => fun j =>
    ((r j).1, (r j).2, (0 : ℝ)))
  exact aux_row_allowed_measurable.comp (measurable_pi_iff.mpr fun j =>
    ((measurable_pi_apply j).fst).prodMk (((measurable_pi_apply j).snd).prodMk measurable_const))

lemma aux_da_row_events_factor {n : ℕ} (p : unitInterval)
    [MeasurableSpace (List (Fin n))] (S : Fin n → Set (List (Fin n)))
    (hS : ∀ i, MeasurableSet (S i)) (H : Set (Fin n → Fin n → ℝ)) (hH : MeasurableSet H) :
    aux_rawMarketLaw n p
      {z | (∀ i, aux_rowAllowed (fun j => z (i,j)) ∈ S i) ∧
        (fun j i => (z (i,j)).2.2) ∈ H} =
        (∏ i, (Measure.pi fun _ : Fin n => aux_edgeLaw p) (aux_rowAllowed ⁻¹' S i)) *
          aux_scoreRows n H := by
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_proposerEdgeLaw p) := by unfold aux_proposerEdgeLaw; infer_instance
  have : IsProbabilityMeasure (aux_scoreRows n) := by unfold aux_scoreRows; infer_instance
  let I := Fin n × Fin n
  let e : (Bool × ℝ) × ℝ ≃ᵐ Bool × ℝ × ℝ := MeasurableEquiv.prodAssoc
  have h₁ : MeasurePreserving e.symm (aux_edgeLaw p) ((aux_proposerEdgeLaw p).prod aux_unitScore) :=
    MeasurePreserving.symm e (measurePreserving_prodAssoc _ _ _)
  have h₂ := measurePreserving_pi (ι := I) (fun _ => aux_edgeLaw p)
    (fun _ => (aux_proposerEdgeLaw p).prod aux_unitScore) (fun _ => h₁)
  have h₃ := measurePreserving_arrowProdEquivProdArrow (Bool × ℝ) ℝ I
    (fun _ => aux_proposerEdgeLaw p) (fun _ => aux_unitScore)
  have h₄ := (aux_score_edge_curry_law n).comp (aux_score_edge_swap_law n)
  let L : (I → Bool × ℝ) → Fin n → List (Fin n) := fun z i =>
    aux_sortedAllowed (Tuple.sort fun j => (z (i,j)).2) (fun j => (z (i,j)).1)
  have hm : Measurable L := by
    apply measurable_pi_iff.mpr
    intro i
    exact aux_proposer_row_measurable.comp (measurable_pi_iff.mpr fun j =>
      measurable_pi_apply (i,j))
  let A := L ⁻¹' Set.univ.pi S
  have hA : MeasurableSet A := hm (MeasurableSet.univ_pi hS)
  have h := ((MeasurePreserving.id _).prod h₄).comp (h₃.comp h₂)
  calc
    _ = ((Measure.pi fun _ : I => aux_proposerEdgeLaw p).prod (aux_scoreRows n)) (A ×ˢ H) := by
      rw [← h.measure_preimage (hA.prod hH).nullMeasurableSet]
      congr 1
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, A, Set.mem_univ_pi, Set.mem_ofPred_eq]
      rfl
    _ = (Measure.pi fun _ : I => aux_proposerEdgeLaw p) A * aux_scoreRows n H := Measure.prod_prod A H
    _ = _ := by
      congr 1
      have hrow (i : Fin n) : (Measure.pi fun _ : Fin n => aux_edgeLaw p)
          (aux_rowAllowed ⁻¹' S i) = (Measure.pi fun _ : Fin n => aux_proposerEdgeLaw p)
          ((fun r => aux_sortedAllowed (Tuple.sort fun j => (r j).2) (fun j => (r j).1)) ⁻¹' S i) := by
        have hp := measurePreserving_pi (ι := Fin n) _ _ fun _ =>
          (measurePreserving_fst (μ := aux_proposerEdgeLaw p) (ν := aux_unitScore)).comp h₁
        rw [← hp.measure_preimage]
        · rfl
        · exact (aux_proposer_row_measurable (hS i)).nullMeasurableSet
      let μ := Measure.pi fun _ : Fin n => aux_proposerEdgeLaw p
      let F (i : Fin n) := (fun r : Fin n → Bool × ℝ =>
        aux_sortedAllowed (Tuple.sort fun j => (r j).2) (fun j => (r j).1)) ⁻¹' S i
      have hF (i : Fin n) : MeasurableSet (F i) :=
        aux_proposer_row_measurable (hS i)
      have hc : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin n) (Bool × ℝ))
          (Measure.pi fun _ : I => aux_proposerEdgeLaw p) (Measure.pi fun _ : Fin n => μ) := by
        refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
        have h' := Measure.infinitePi_map_curry (fun (_ _ : Fin n) => aux_proposerEdgeLaw p)
        simpa only [Measure.infinitePi_eq_pi] using h'
      rw [← show (MeasurableEquiv.curry (Fin n) (Fin n) (Bool × ℝ)) ⁻¹' Set.univ.pi F = A by
        ext z; simp [A, F, L, MeasurableEquiv.curry, Equiv.curry]]
      rw [hc.measure_preimage (MeasurableSet.univ_pi hF).nullMeasurableSet, Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ => (hrow i).symm

lemma aux_da_list_law {n : ℕ} (p : unitInterval) (ℓ : Fin n → ℕ)
    (f : (i : Fin n) → Fin (ℓ i) ↪ Fin n)
    (H : Set (Fin n → Fin n → ℝ)) (hH : MeasurableSet H)
    (hpos : aux_rawMarketLaw n p
      {z | (∀ i, (aux_rowAllowed (fun j => z (i,j))).length = ℓ i) ∧
        (fun j i => (z (i,j)).2.2) ∈ H} ≠ 0) :
    ProbabilityTheory.cond (aux_rawMarketLaw n p)
      {z | (∀ i, (aux_rowAllowed (fun j => z (i,j))).length = ℓ i) ∧
        (fun j i => (z (i,j)).2.2) ∈ H}
      {z | ∀ i, aux_rowAllowed (fun j => z (i,j)) = List.ofFn (f i)} =
      ∏ i, (n.descFactorial (ℓ i) : ENNReal)⁻¹ := by
  let : MeasurableSpace (List (Fin n)) := ⊤
  let R := fun (z : aux_rawMarketSample n) i => aux_rowAllowed (fun j => z (i,j))
  let W := fun (z : aux_rawMarketSample n) j i => (z (i,j)).2.2
  let S (i : Fin n) : Set (List (Fin n)) := {l | l.length = ℓ i}
  let T (i : Fin n) : Set (List (Fin n)) := {List.ofFn (f i)}
  let E := {z | (∀ i, R z i ∈ S i) ∧ W z ∈ H}
  let F := {z | ∀ i, R z i ∈ T i}
  let μ := aux_rawMarketLaw n p
  change μ E ≠ 0 at hpos
  let ν := Measure.pi fun _ : Fin n => aux_edgeLaw p
  have := aux_unitScore_probability
  have : IsProbabilityMeasure (aux_edgeLaw p) := by unfold aux_edgeLaw; infer_instance
  have : IsProbabilityMeasure μ := by unfold μ aux_rawMarketLaw; infer_instance
  have hR : Measurable R := measurable_pi_iff.mpr fun i =>
    aux_row_allowed_measurable.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j))
  have hW : Measurable W := measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (i,j)).snd.snd
  have hE : MeasurableSet E := (hR (MeasurableSet.univ_pi (fun i => show MeasurableSet (S i) from trivial))).inter
    (hW hH) |>.congr (by ext z; simp [E])
  have h₁ : μ E = (∏ i, ν (aux_rowAllowed ⁻¹' S i)) * aux_scoreRows n H :=
    aux_da_row_events_factor p S (fun _ => trivial) H hH
  have h₂ : μ (E ∩ F) = (∏ i, ν (aux_rowAllowed ⁻¹' T i)) * aux_scoreRows n H := by
    rw [show E ∩ F = {z | (∀ i, R z i ∈ T i) ∧ W z ∈ H} by
      ext z
      simp only [E, F, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h =>
        ⟨⟨fun i => by simp [S, show R z i = List.ofFn (f i) from h.1 i], h.2⟩,h.1⟩⟩]
    exact aux_da_row_events_factor p T (fun _ => trivial) H hH
  have hrow (i : Fin n) : ν (aux_rowAllowed ⁻¹' T i) =
      ν (aux_rowAllowed ⁻¹' S i) * (n.descFactorial (ℓ i) : ENNReal)⁻¹ := by
    have hmass : ν (aux_rowAllowed ⁻¹' T i) * (n.descFactorial (ℓ i) : ENNReal) =
        ν (aux_rowAllowed ⁻¹' S i) := aux_row_allowed_length_mass p (f i)
    have hpos' : ν (aux_rowAllowed ⁻¹' S i) ≠ 0 := fun hz =>
      hpos (by rw [h₁, Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul])
    have hcard : (n.descFactorial (ℓ i) : ENNReal) ≠ 0 := by
      intro hz
      exact hpos' (by rw [← hmass, hz, mul_zero])
    exact (ENNReal.eq_div_iff hcard (ENNReal.natCast_ne_top _)).2 <| by
      rw [mul_comm]
      exact hmass
  change ProbabilityTheory.cond μ E F = _
  rw [ProbabilityTheory.cond_apply hE, h₂]
  simp_rw [hrow, Finset.prod_mul_distrib]
  calc
    _ = ((μ E)⁻¹ * ((∏ i, ν (aux_rowAllowed ⁻¹' S i)) * aux_scoreRows n H)) *
        ∏ i, (n.descFactorial (ℓ i) : ENNReal)⁻¹ := by ac_rfl
    _ = _ := by rw [← h₁, ENNReal.inv_mul_cancel hpos (measure_ne_top μ E), one_mul]

def aux_marketAllowed {n : ℕ} (P : Profile n) (A : Admissibility n)
    (i : Fin n) : List (Fin n) :=
  aux_sortedAllowed (P.manRank i).symm (fun j => A (i,j))

lemma aux_market_allowed_from_scores {n : ℕ} (z : aux_rawMarketSample n) (i : Fin n) :
    aux_marketAllowed (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 i =
      aux_rowAllowed (fun j => z (i,j)) := rfl

def aux_cycleGoodDest {ι : Type*} (B : Finset ι) [DecidableEq ι] : List ι → List ι
  | i :: j :: rest =>
    if i ∈ B then aux_cycleGoodDest B (j :: rest) else j :: aux_cycleGoodDest B (j :: rest)
  | _ => []

lemma aux_cycle_good_sublist {ι : Type*} [DecidableEq ι] (B : Finset ι) :
    ∀ l : List ι, List.Sublist (aux_cycleGoodDest B l) l.tail
  | [] => .slnil
  | [i] => .slnil
  | i :: j :: rest => by
    rw [aux_cycleGoodDest, List.tail_cons]
    by_cases hi : i ∈ B
    · rw [if_pos hi]
      exact (aux_cycle_good_sublist B (j :: rest)).cons j
    · rw [if_neg hi]
      exact (aux_cycle_good_sublist B (j :: rest)).cons_cons j

lemma aux_cycle_good_length {ι : Type*} [DecidableEq ι] (B : Finset ι) :
    ∀ l : List ι, (aux_cycleGoodDest B l).length + (l.dropLast.filter (· ∈ B)).length =
      l.length - 1
  | [] => by simp [aux_cycleGoodDest]
  | [i] => by simp [aux_cycleGoodDest]
  | i :: j :: rest => by
    have ih := aux_cycle_good_length B (j :: rest)
    rw [aux_cycleGoodDest]
    by_cases hi : i ∈ B
    · simp [hi] at *
      omega
    · simp [hi] at *
      omega

lemma aux_cycle_good_count {ι : Type*} [DecidableEq ι] (B : Finset ι) {l : List ι}
    (hl : l.Nodup) :
    l.length - 1 - B.card ≤ (aux_cycleGoodDest B l).length := by
  have hsub : (l.dropLast.filter (· ∈ B)).toFinset ⊆ B := by
    intro x hx
    simpa using (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  have hn : (l.dropLast.filter (· ∈ B)).Nodup := ((List.dropLast_sublist l).nodup hl).filter _
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hn] at hc
  have h := aux_cycle_good_length B l
  omega

def aux_cycleBadCompatible {ι : Type*} (B : Finset ι) (d : ι → Option ι) (l : List ι) : Prop :=
  l.IsChain (fun i j => i ∈ B → d i = some j)

lemma aux_cycle_good_prefix_unique {ι : Type*} [DecidableEq ι] (B : Finset ι)
    (d : ι → Option ι) (s : ι) (l m : List ι) (word : List ι)
    (hlen : l.length = m.length)
    (hl : aux_cycleBadCompatible B d (s :: l)) (hm : aux_cycleBadCompatible B d (s :: m))
    (h₁ : aux_cycleGoodDest B (s :: l) <+: word) (h₂ : aux_cycleGoodDest B (s :: m) <+: word) :
    l = m := by
  induction l generalizing m s word with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a l ih =>
    cases m with
    | nil => simp at hlen
    | cons b m =>
      have hlen' : l.length = m.length := Nat.succ.inj hlen
      simp only [aux_cycleBadCompatible, List.isChain_cons_cons] at hl hm
      rw [aux_cycleGoodDest] at h₁ h₂
      by_cases hs : s ∈ B
      · rw [if_pos hs] at h₁ h₂
        have hab := Option.some.inj ((hl.1 hs).symm.trans (hm.1 hs))
        subst b
        rw [ih a m word hlen' hl.2 hm.2 h₁ h₂]
      · rw [if_neg hs] at h₁ h₂
        cases word with
        | nil => simp at h₁
        | cons w ws =>
          simp only [List.cons_prefix_cons] at h₁ h₂
          have hab := h₁.1.trans h₂.1.symm
          subst b
          rw [ih a m ws hlen' hl.2 hm.2 h₁.2 h₂.2]

noncomputable def aux_cyclePathWeight {ι : Type*} (a : ι → ι → ENNReal) : List ι → ENNReal
  | i :: j :: rest => a i j * aux_cyclePathWeight a (j :: rest)
  | _ => 1

open Classical in
lemma aux_cycle_path_weight_compare {ι : Type*} [DecidableEq ι]
    (B : Finset ι) (d : ι → Option ι) (π : ι → ENNReal) (l : List ι) :
    aux_cyclePathWeight (fun i j => if i ∈ B then if d i = some j then 1 else 0 else π j) l =
      if aux_cycleBadCompatible B d l then (aux_cycleGoodDest B l |>.map π).prod else 0 := by
  classical
  induction l with
  | nil => simp [aux_cyclePathWeight, aux_cycleBadCompatible, aux_cycleGoodDest]
  | cons i l ih =>
    cases l with
    | nil => simp [aux_cyclePathWeight, aux_cycleBadCompatible, aux_cycleGoodDest]
    | cons j l =>
      rw [aux_cyclePathWeight, ih, aux_cycleGoodDest]
      have he : aux_cycleBadCompatible B d (i :: j :: l) ↔
          (i ∈ B → d i = some j) ∧ aux_cycleBadCompatible B d (j :: l) :=
        List.isChain_cons_cons
      by_cases hi : i ∈ B
      · by_cases hj : d i = some j <;> simp [hi,hj,he]
      · by_cases h : aux_cycleBadCompatible B d (j :: l) <;> simp [hi,h,he]

lemma aux_cycle_path_weight_prod {ι : Type*} (a : ι → ι → ENNReal) :
    ∀ {k : ℕ} (path : Fin (k+1) → ι),
      aux_cyclePathWeight a (List.ofFn path) =
        ∏ i : Fin k, a (path i.castSucc) (path i.succ) := by
  intro k
  induction k with
  | zero =>
    intro path
    simp [List.ofFn_succ, aux_cyclePathWeight]
  | succ k ih =>
    intro path
    rw [Fin.prod_univ_succ, List.ofFn_succ]
    conv_lhs => arg 2; arg 2; rw [List.ofFn_succ]
    let tail : Fin (k+1) → ι := fun i => path i.succ
    rw [aux_cyclePathWeight, show path (Fin.succ 0) :: List.ofFn (fun i : Fin k => path i.succ.succ) =
      List.ofFn tail from (List.ofFn_succ (f := tail)).symm, ih]
    rfl

lemma aux_cycle_prefix_distinct {ι : Type*} [DecidableEq ι] (B : Finset ι)
    {l word : List ι} (hl : l.Nodup)
    (hword : aux_cycleGoodDest B l <+: word) {J : ℕ} (hJ : J ≤ l.length - 1 - B.card) :
    (word.take J).Nodup := by
  have hsub := aux_cycle_good_sublist B l
  have hd : (aux_cycleGoodDest B l).Nodup := hsub.nodup (hl.sublist (List.tail_sublist _))
  obtain ⟨rest, rfl⟩ := hword
  have hle := hJ.trans (aux_cycle_good_count B hl)
  rw [List.take_append_of_le_length hle]
  exact (List.take_sublist _ _).nodup hd

lemma aux_cycle_word_take {ι : Type*} {j k : ℕ} (h : j ≤ k) (word : Fin k → ι) :
    (List.ofFn word).take j = List.ofFn (fun i : Fin j => word (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro n hn hn'
    simp

lemma aux_cycle_word_projection {ι : Type*} [MeasurableSpace ι] (ν : Measure ι)
    [IsProbabilityMeasure ν] {j k : ℕ} (h : j ≤ k) :
    MeasurePreserving (fun x : Fin k → ι => fun i : Fin j => x (Fin.castLE h i))
      (Measure.pi fun _ : Fin k => ν) (Measure.pi fun _ : Fin j => ν) := by
  refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _, ?_⟩
  have hh := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin k => ν)
    (Fin.castLE_injective h)
  simpa only [Measure.infinitePi_eq_pi] using hh

lemma aux_cycle_word_prefix_mass {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ν : Measure ι) [IsProbabilityMeasure ν] (k : ℕ) (l : List ι) (hl : l.length ≤ k) :
    (Measure.pi fun _ : Fin k => ν) {w | l <+: List.ofFn w} = (l.map (fun i => ν {i})).prod := by
  rw [show {w : Fin k → ι | l <+: List.ofFn w} =
      (fun w : Fin k → ι => fun i : Fin l.length => w (Fin.castLE hl i)) ⁻¹' {l.get} by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      List.prefix_iff_eq_take, aux_cycle_word_take hl]
    constructor
    · intro h
      apply List.ofFn_injective
      rw [List.ofFn_get, ← h]
    · intro h
      rw [h, List.ofFn_get]]
  rw [(aux_cycle_word_projection ν hl).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    Measure.pi_singleton]
  conv_rhs => rw [← List.ofFn_get l, List.map_ofFn, List.prod_ofFn]
  rfl

open Classical in
lemma aux_cycle_fixed_exception_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
    (μ : Measure Ω) (ν : Measure ι) [IsProbabilityMeasure ν]
    (B : Finset ι) (d : ι → Option ι) (dest : ι → Ω → Option ι)
    (s : ι) (k : ℕ) (C : ENNReal)
    (hcmp : ∀ f : Fin (k+1) ↪ ι,
      μ (aux_rotationPathEvent dest f) ≤ C *
        aux_cyclePathWeight (fun i j => if i ∈ B then if d i = some j then 1 else 0 else ν {j})
          (List.ofFn f)) :
    μ (⋃ f : {f : Fin (k+1) ↪ ι // f 0 = s}, aux_rotationPathEvent dest f.1) ≤
      C * (Measure.pi fun _ : Fin (k - B.card) => ν) {w | Function.Injective w} := by
  let J := k - B.card
  let F := {f : Fin (k+1) ↪ ι // f 0 = s}
  let wordLaw := Measure.pi fun _ : Fin k => ν
  let G (f : F) := if aux_cycleBadCompatible B d (List.ofFn f.1) then
      {w : Fin k → ι | aux_cycleGoodDest B (List.ofFn f.1) <+: List.ofFn w} else ∅
  have hGm (f : F) : MeasurableSet (G f) := (Set.to_countable _).measurableSet
  have hmass (f : F) : μ (aux_rotationPathEvent dest f.1) ≤ C * wordLaw (G f) := by
    refine (hcmp f.1).trans ?_
    rw [aux_cycle_path_weight_compare]
    by_cases h : aux_cycleBadCompatible B d (List.ofFn f.1)
    · simp only [if_pos h, G]
      rw [aux_cycle_word_prefix_mass]
      simpa using (aux_cycle_good_sublist B (List.ofFn f.1)).length_le
    · simp only [G, if_neg h, measure_empty, mul_zero, le_refl]
  have hdis : Pairwise (fun f g : F => Disjoint (G f) (G g)) := by
    intro f g hfg
    apply Set.disjoint_left.mpr
    intro w hf hg
    have hf' : aux_cycleBadCompatible B d (List.ofFn f.1) := by
      by_contra hn; simp only [G, if_neg hn, Set.mem_empty_iff_false] at hf
    have hg' : aux_cycleBadCompatible B d (List.ofFn g.1) := by
      by_contra hn; simp only [G, if_neg hn, Set.mem_empty_iff_false] at hg
    simp only [G, if_pos hf'] at hf
    simp only [G, if_pos hg'] at hg
    rw [List.ofFn_succ, f.2] at hf hf'
    rw [List.ofFn_succ, g.2] at hg hg'
    have he := aux_cycle_good_prefix_unique B d s _ _ (List.ofFn w)
      (by simp) hf' hg' hf hg
    apply hfg
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact Fin.cases (f.2.trans g.2.symm) (congrFun (List.ofFn_injective he)) i
  have hsub : (⋃ f : F, G f) ⊆
      (fun w : Fin k → ι => fun i : Fin J => w (Fin.castLE (Nat.sub_le k B.card) i)) ⁻¹'
        {w | Function.Injective w} := by
    intro w hw
    obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hw
    have hf' : aux_cycleBadCompatible B d (List.ofFn f.1) := by
      by_contra hn; simp only [G, if_neg hn, Set.mem_empty_iff_false] at hf
    simp only [G, if_pos hf'] at hf
    have hd := aux_cycle_prefix_distinct B (List.nodup_ofFn_ofInjective f.1.injective)
      (show aux_cycleGoodDest B (List.ofFn f.1) <+: List.ofFn w from hf) (J := J) (by simp [J])
    rw [aux_cycle_word_take (Nat.sub_le k B.card), List.nodup_ofFn] at hd
    exact hd
  calc
    _ ≤ ∑ f : F, μ (aux_rotationPathEvent dest f.1) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ f : F, C * wordLaw (G f) := Finset.sum_le_sum fun f _ => hmass f
    _ = C * wordLaw (⋃ f : F, G f) := by rw [measure_iUnion hdis hGm, tsum_fintype, Finset.mul_sum]
    _ ≤ _ := by
      refine mul_le_mul' le_rfl ((measure_mono hsub).trans_eq ?_)
      exact (aux_cycle_word_projection ν (Nat.sub_le k B.card)).measure_preimage
        ((Set.to_countable _).measurableSet.nullMeasurableSet)

open Classical in
lemma aux_cycle_frozen_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace (Option ι)]
    [MeasurableSingletonClass (Option ι)]
    (μ : ι → Measure (Option ι)) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure ι) [IsProbabilityMeasure ν] (B : Finset ι) (d : ι → Option ι)
    (hB : ∀ i ∈ B, μ i {d i} ≠ 0) (C : ENNReal) (hC : 1 ≤ C)
    (hgood : ∀ i ∉ B, ∀ j, μ i {some j} ≤ C * ν {j}) (s : ι) (k : ℕ) :
    ProbabilityTheory.cond (Measure.pi μ)
      (Set.univ.pi fun i => if i ∈ B then {d i} else Set.univ)
      (⋃ f : {f : Fin (k+1) ↪ ι // f 0 = s}, aux_rotationPathEvent (fun i z => z i) f.1) ≤
      C ^ k * (Measure.pi fun _ : Fin (k - B.card) => ν) {w | Function.Injective w} := by
  let E (i : ι) : Set (Option ι) := if i ∈ B then {d i} else Set.univ
  have hE (i : ι) : MeasurableSet (E i) := by by_cases h : i ∈ B <;> simp [E,h]
  let η (i : ι) := ProbabilityTheory.cond (μ i) (E i)
  have hη (i : ι) : IsProbabilityMeasure (η i) := by
    apply ProbabilityTheory.cond_isProbabilityMeasure
    by_cases hi : i ∈ B
    · simpa [E,hi] using hB i hi
    · simp [E,hi]
  rw [aux_restrict_product μ E hE]
  refine aux_cycle_fixed_exception_bound _ ν B d _ s k _ ?_
  intro f
  have hi : ProbabilityTheory.iIndepFun (fun i (z : ι → Option ι) => z i) (Measure.pi η) :=
    ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
  have hpow : C ^ k = ∏ _ : Fin k, C := by simp
  rw [aux_rotation_path_mass hi f f.injective, aux_cycle_path_weight_prod, hpow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun a _ => ?_
  let i := f a.castSucc
  let j := f a.succ
  change (Measure.pi η) (Function.eval i ⁻¹' {some j}) ≤
    C * (if i ∈ B then if d i = some j then 1 else 0 else ν {j})
  rw [(measurePreserving_eval η i).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  by_cases hb : i ∈ B
  · rw [if_pos hb]
    change ProbabilityTheory.cond (μ i) (E i) {some j} ≤ _
    simp only [E, if_pos hb]
    by_cases hj : d i = some j
    · rw [if_pos hj, mul_one, ← hj, ProbabilityTheory.cond_apply_self (hB i hb) (measure_ne_top _ _)]
      exact hC
    · rw [if_neg hj, mul_zero, ProbabilityTheory.cond_apply (measurableSet_singleton _),
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr hj), measure_empty, mul_zero]
  · rw [if_neg hb]
    simpa [η,E,hb] using hgood i hb j

lemma aux_cycle_product_path_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace (Option ι)]
    [MeasurableSingletonClass (Option ι)]
    (μ : ι → Measure (Option ι)) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure ι) [IsProbabilityMeasure ν] (B : Finset ι)
    (C : ENNReal) (hC : 1 ≤ C) (hgood : ∀ i ∉ B, ∀ j, μ i {some j} ≤ C * ν {j}) (k : ℕ) :
    (Measure.pi μ) (⋃ f : Fin (k+1) ↪ ι, aux_rotationPathEvent (fun i z => z i) f) ≤
      (Fintype.card ι : ENNReal) * (C ^ k *
        (Measure.pi fun _ : Fin (k - B.card) => ν) {w | Function.Injective w}) := by
  classical
  let rowLaw := Measure.pi μ
  let T (s : ι) := ⋃ f : {f : Fin (k+1) ↪ ι // f 0 = s},
    aux_rotationPathEvent (fun i (z : ι → Option ι) => z i) f.1
  let D := B → Option ι
  let d (g : D) (i : ι) := if h : i ∈ B then g ⟨i,h⟩ else none
  let E (g : D) := Set.univ.pi fun i => if i ∈ B then {d g i} else Set.univ
  let L := C ^ k * (Measure.pi fun _ : Fin (k - B.card) => ν) {w | Function.Injective w}
  have hE (g : D) : MeasurableSet (E g) := .univ_pi fun i => by
    by_cases h : i ∈ B <;> simp [h]
  have hmem (g : D) (z : ι → Option ι) :
      z ∈ E g ↔ (fun i : B => z i) = g := by
    constructor
    · intro hz
      funext i
      simpa [E,d,i.2] using (Set.mem_univ_pi.mp hz) i
    · intro h
      apply Set.mem_univ_pi.mpr
      intro i
      by_cases hi : i ∈ B
      · simpa [d,hi] using congrFun h ⟨i,hi⟩
      · simp [hi]
  have hcover : (⋃ g : D, E g) = Set.univ := by
    ext z
    exact ⟨fun _ => trivial, fun _ => Set.mem_iUnion.mpr ⟨_,(hmem _ _).2 rfl⟩⟩
  have hd : Pairwise (fun g h : D => Disjoint (E g) (E h)) := by
    intro g h hne
    exact Set.disjoint_left.mpr fun z hg hh => hne (((hmem _ _).mp hg).symm.trans ((hmem _ _).mp hh))
  have hT (s : ι) : rowLaw (T s) ≤ L := by
    have hpart : T s = ⋃ g : D, E g ∩ T s := by
      rw [← Set.iUnion_inter, hcover, Set.univ_inter]
    have hp (g : D) : rowLaw (E g ∩ T s) ≤ L * rowLaw (E g) := by
      by_cases hzero : rowLaw (E g) = 0
      · rw [measure_inter_null_of_null_left, hzero, mul_zero]
        exact hzero
      · have hB (i : ι) (hi : i ∈ B) : μ i {d g i} ≠ 0 := by
          intro hz
          apply hzero
          change (Measure.pi μ) (Set.univ.pi fun i => if i ∈ B then {d g i} else Set.univ) = 0
          rw [Measure.pi_pi]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hi] using hz)
        rw [← ProbabilityTheory.cond_mul_eq_inter (hE g) (T s) rowLaw]
        exact mul_le_mul' (aux_cycle_frozen_row_bound μ ν B (d g) hB C hC hgood s k) le_rfl
    calc
      _ = rowLaw (⋃ g : D, E g ∩ T s) := congrArg rowLaw hpart
      _ ≤ ∑ g : D, rowLaw (E g ∩ T s) := measure_iUnion_fintype_le rowLaw _
      _ ≤ ∑ g : D, L * rowLaw (E g) := Finset.sum_le_sum fun g _ => hp g
      _ = L := by
        have ht : ∑ g : D, rowLaw (E g) = 1 := by
          calc
            _ = ∑' g : D, rowLaw (E g) := (tsum_fintype _).symm
            _ = rowLaw (⋃ g : D, E g) := (measure_iUnion hd hE).symm
            _ = 1 := by rw [hcover, measure_univ]
        rw [← Finset.mul_sum, ht, mul_one]
  change rowLaw _ ≤ _
  rw [show (⋃ f : Fin (k+1) ↪ ι, aux_rotationPathEvent (fun i z => z i) f) = ⋃ s, T s by
    ext z
    simp only [T, Set.mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨f,hf⟩ => ⟨f 0,f,rfl,hf⟩, fun ⟨_,f,_,hf⟩ => ⟨f,hf⟩⟩]
  exact (measure_iUnion_fintype_le _ _).trans (by
    calc
      _ ≤ ∑ _ : ι, L := Finset.sum_le_sum fun s _ => hT s
      _ = _ := by simp [nsmul_eq_mul, L])

lemma aux_cycle_long_path_exp {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k ≤ n)
    [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    [MeasurableSpace (Option (Fin n))] [MeasurableSingletonClass (Option (Fin n))]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (dest : Fin n → Ω → Option (Fin n))
    (hd : ∀ i, Measurable (dest i)) (hi : ProbabilityTheory.iIndepFun dest μ)
    (B : Finset (Fin n)) (ν : Measure (Fin n)) [IsProbabilityMeasure ν]
    {ρ C : ℝ} (hρ : 0 < ρ) (hC : 1 ≤ C) (hCe : C ≤ Real.exp (ρ^2/24))
    (h₁ : ρ*n/2 ≤ ((k-B.card : ℕ) : ℝ)) (h₂ : ρ*n/3 ≤ ((k-B.card : ℕ) : ℝ)-1)
    (hgood : ∀ i ∉ B, ∀ j, μ (dest i ⁻¹' {some j}) ≤ ENNReal.ofReal C * ν {j}) :
    μ (⋃ f : Fin (k+1) ↪ Fin n, aux_rotationPathEvent dest f) ≤
      ENNReal.ofReal ((n : ℝ) * Real.exp (-(ρ^2*(n : ℝ)/24))) := by
  let law (i : Fin n) := μ.map (dest i)
  have hl (i : Fin n) : IsProbabilityMeasure (law i) :=
    (inferInstance)
  let F (z : Ω) (i : Fin n) := dest i z
  have hF : MeasurePreserving F μ (Measure.pi law) :=
    ⟨measurable_pi_iff.mpr hd, hi.map_fun_eq_pi_map (fun i => (hd i).aemeasurable)⟩
  let G := ⋃ f : Fin (k+1) ↪ Fin n, aux_rotationPathEvent (fun i (z : Fin n → Option (Fin n)) => z i) f
  have hG : MeasurableSet G := (Set.to_countable _).measurableSet
  have he : (⋃ f : Fin (k+1) ↪ Fin n, aux_rotationPathEvent dest f) = F ⁻¹' G := by
    ext z
    simp [G, F, aux_rotationPathEvent]
  rw [he, hF.measure_preimage hG.nullMeasurableSet]
  refine (aux_cycle_product_path_bound law ν B (ENNReal.ofReal C)
    (by simpa using ENNReal.ofReal_le_ofReal hC) (fun i hbi j => by
      change μ.map (dest i) {some j} ≤ _
      rw [Measure.map_apply (hd i) (measurableSet_singleton _)]
      exact hgood i hbi j) k).trans ?_
  have htail := aux_distinct_picks_linear (k-B.card) n hn ((Nat.sub_le _ _).trans hk) hρ h₁ h₂ ν
  have hCnon : 0 ≤ C := zero_le_one.trans hC
  have hpow : C ^ k ≤ Real.exp (ρ^2*(n : ℝ)/24) := by
    calc
      _ ≤ Real.exp (ρ^2/24)^k := pow_le_pow_left₀ hCnon hCe _
      _ = Real.exp ((k : ℝ)*(ρ^2/24)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have hh : (k : ℝ) ≤ n := by exact_mod_cast hk
        nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ρ)])
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl htail)).trans ?_
  rw [Fintype.card_fin, ← ENNReal.ofReal_pow hCnon, ← ENNReal.ofReal_mul (pow_nonneg hCnon _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  calc
    _ ≤ Real.exp (ρ^2*(n : ℝ)/24) * Real.exp (-(ρ^2*(n : ℝ)/12)) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

noncomputable def aux_cycleNameLaw {n : ℕ} [MeasurableSpace (Fin n)] (y : Fin n → unitInterval) :
    Measure (Fin n) :=
  ∑ i, ENNReal.ofReal ((y i : ℝ) / ∑ j, (y j : ℝ)) • Measure.dirac i

lemma aux_cycle_name_mass {n : ℕ} [MeasurableSpace (Fin n)] [MeasurableSingletonClass (Fin n)]
    (y : Fin n → unitInterval) (i : Fin n) :
    aux_cycleNameLaw y {i} = ENNReal.ofReal ((y i : ℝ) / ∑ j, (y j : ℝ)) := by
  classical
  rw [aux_cycleNameLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply, Set.mem_singleton_iff, mul_ite, Pi.one_apply, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

lemma aux_cycle_name_probability {n : ℕ} [MeasurableSpace (Fin n)]
    (y : Fin n → unitInterval) (hY : 0 < ∑ j, (y j : ℝ)) :
    IsProbabilityMeasure (aux_cycleNameLaw y) := by
  constructor
  simp only [aux_cycleNameLaw, Measure.finsetSum_apply,
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (y i).2.1 hY.le),
    ← Finset.sum_div, div_self hY.ne', ENNReal.ofReal_one]

noncomputable def aux_cycleOffdiagDestination {n : ℕ} (i : Fin n) (x : unitInterval)
    (y : Fin n → unitInterval) (row : {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) : Option (Fin n) :=
  open Classical in
  if h : ∃ j, aux_cycleRowMinimal x (fun k : {j : Fin n // j ≠ i} => y k) row j
  then some h.choose.val else none

lemma aux_cycle_offdiag_dest_sound {n : ℕ} (i : Fin n) (x : unitInterval)
    (y : Fin n → unitInterval) (row : {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) (j : Fin n)
    (hj : aux_cycleOffdiagDestination i x y row = some j) :
    ∃ h : j ≠ i, aux_cycleRowMinimal x (fun k : {j : Fin n // j ≠ i} => y k) row ⟨j,h⟩ := by
  classical
  unfold aux_cycleOffdiagDestination at hj
  split at hj
  next h =>
    have he := Option.some.inj hj
    subst j
    exact ⟨h.choose.property,h.choose_spec⟩
  next => contradiction

lemma aux_cycle_offdiag_dest_measurable {n : ℕ} [MeasurableSpace (Option (Fin n))]
    (i : Fin n) (x : unitInterval) (y : Fin n → unitInterval) :
    Measurable (aux_cycleOffdiagDestination i x y) := by
  classical
  let κ := {j : Fin n // j ≠ i}
  let Z (row : κ → Bool × ℝ × ℝ) (j : κ) := aux_cycleRowMinimal x (fun k : κ => y k) row j
  have hZ : Measurable Z := by
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_to_prop
    simpa only [Set.preimage_singleton_true] using aux_cycle_row_minimal_measurable x _ j
  let f (z : κ → Prop) : Option (Fin n) := if h : ∃ j, z j then some h.choose.val else none
  have hf : Measurable f := fun t _ => (Set.to_countable (f ⁻¹' t)).measurableSet
  exact hf.comp hZ

lemma aux_cycle_offdiag_score_sum {n : ℕ} (y : Fin n → unitInterval) (i : Fin n) :
    (∑ j : Fin n, (y j : ℝ)) - 1 ≤ ∑ j : {j : Fin n // j ≠ i}, (y j : ℝ) := by
  classical
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, (y j : ℝ) := by
      have he := Finset.sum_erase_add Finset.univ (fun j => (y j : ℝ)) (Finset.mem_univ i)
      linarith [(y i).2.2]
    _ = _ := by
      symm
      refine Finset.sum_bij (fun j _ => j.val) (fun j _ => by simp [j.2])
        (fun j _ v _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
      intro j hj
      exact ⟨⟨j,Finset.ne_of_mem_erase hj⟩,Finset.mem_univ _,rfl⟩

noncomputable def aux_cycleOffdiagRowLaw {n : ℕ} (p : unitInterval)
    (x : Fin n → unitInterval) (y : Fin n → unitInterval) (i : Fin n) :
    Measure ({j : Fin n // j ≠ i} → Bool × ℝ × ℝ) :=
  Measure.pi fun j => aux_cycleConditionalEdge p (x i) (y j)

lemma aux_cycle_offdiag_row_destination_bound {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (x y : Fin n → unitInterval) (i j : Fin n)
    (hpos : ∀ v : {j : Fin n // j ≠ i}, 0 < 1-(p : ℝ)*(x i : ℝ)*(y v : ℝ))
    {u : ℝ} (hu : u < 1) (hx : (x i : ℝ) ≤ u) (hY : 2 < ∑ j, (y j : ℝ)) :
    aux_cycleOffdiagRowLaw p x y i {row | aux_cycleOffdiagDestination i (x i) y row = some j} ≤
      ENNReal.ofReal ((y j : ℝ)/((1-u)*((∑ j, (y j : ℝ))-2))) := by
  by_cases hij : j = i
  · rw [show {row | aux_cycleOffdiagDestination i (x i) y row = some j} = ∅ by
      ext row
      exact ⟨fun h => ((aux_cycle_offdiag_dest_sound i (x i) y row j h).choose hij).elim,
        fun h => h.elim⟩, measure_empty]
    exact bot_le
  · have hsub : {row | aux_cycleOffdiagDestination i (x i) y row = some j} ⊆
        {row | aux_cycleRowMinimal (x i) (fun v : {j : Fin n // j ≠ i} => y v) row ⟨j,hij⟩} := by
      intro row hr
      exact (aux_cycle_offdiag_dest_sound i (x i) y row j hr).choose_spec
    refine (measure_mono hsub).trans ?_
    have hb := aux_cycle_destination_bound p hp (x i) (fun v : {j : Fin n // j ≠ i} => y v)
      hpos hx hu ⟨j,hij⟩ (T := (∑ j, (y j : ℝ))-1) (by linarith)
      (aux_cycle_offdiag_score_sum y i)
    rw [show (∑ j, (y j : ℝ)) - 1 - 1 = (∑ j, (y j : ℝ)) - 2 by ring] at hb
    exact hb

noncomputable def aux_cycleOffdiagJointLaw {n : ℕ} (p : unitInterval)
    (x y : Fin n → unitInterval) : Measure ((i : Fin n) → {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) :=
  Measure.pi (aux_cycleOffdiagRowLaw p x y)

lemma aux_cycle_offdiag_long_path_bound {n : ℕ} (hn : 0 < n) (p : unitInterval) (hp : 0 < (p : ℝ))
    (x y : Fin n → unitInterval)
    (hpos : ∀ (i : Fin n) (j : {j : Fin n // j ≠ i}), 0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))
    {u ρ : ℝ} (hu : u < 1) (hρ : 0 < ρ) (hY : 2 < ∑ j, (y j : ℝ))
    (hC : (∑ j, (y j : ℝ))/((1-u)*((∑ j, (y j : ℝ))-2)) ≤ Real.exp (ρ^2/24))
    (k : ℕ) (hk : k ≤ n) (B : Finset (Fin n)) (hx : ∀ i ∉ B, (x i : ℝ) ≤ u)
    (h₁ : ρ*n/2 ≤ ((k-B.card : ℕ) : ℝ)) (h₂ : ρ*n/3 ≤ ((k-B.card : ℕ) : ℝ)-1) :
    aux_cycleOffdiagJointLaw p x y
      (⋃ f : Fin (k+1) ↪ Fin n,
        aux_rotationPathEvent (fun i z => aux_cycleOffdiagDestination i (x i) y (z i)) f) ≤
      ENNReal.ofReal ((n : ℝ) * Real.exp (-(ρ^2*(n : ℝ)/24))) := by
  let : MeasurableSpace (Fin n) := ⊤
  let : MeasurableSpace (Option (Fin n)) := ⊤
  let Y := ∑ j, (y j : ℝ)
  let ν := aux_cycleNameLaw y
  have : IsProbabilityMeasure ν := aux_cycle_name_probability y (by linarith only [hY])
  have hpr (i : Fin n) (j : {j : Fin n // j ≠ i}) :
      IsProbabilityMeasure (aux_cycleConditionalEdge p (x i) (y j)) :=
    aux_cycle_conditional_edge_probability p (x i) (y j) (hpos i j)
  have hr (i : Fin n) : IsProbabilityMeasure (aux_cycleOffdiagRowLaw p x y i) := by
    unfold aux_cycleOffdiagRowLaw
    infer_instance
  have : IsProbabilityMeasure (aux_cycleOffdiagJointLaw p x y) := by
    unfold aux_cycleOffdiagJointLaw
    infer_instance
  have hmeas (i : Fin n) : Measurable (aux_cycleOffdiagDestination i (x i) y) :=
    aux_cycle_offdiag_dest_measurable i (x i) y
  have hind : ProbabilityTheory.iIndepFun
      (fun i z => aux_cycleOffdiagDestination i (x i) y (z i)) (aux_cycleOffdiagJointLaw p x y) :=
    ProbabilityTheory.iIndepFun_pi fun i => (hmeas i).aemeasurable
  refine aux_cycle_long_path_exp hn k hk _ _ (fun i => (hmeas i).comp (measurable_pi_apply i))
    hind B ν hρ (Real.one_le_exp (by positivity)) le_rfl h₁ h₂ ?_
  intro i hi j
  change aux_cycleOffdiagJointLaw p x y
    (Function.eval i ⁻¹' {row | aux_cycleOffdiagDestination i (x i) y row = some j}) ≤ _
  have hE : MeasurableSet {row | aux_cycleOffdiagDestination i (x i) y row = some j} :=
    hmeas i (measurableSet_singleton _)
  unfold aux_cycleOffdiagJointLaw
  rw [(measurePreserving_eval (aux_cycleOffdiagRowLaw p x y) i).measure_preimage hE.nullMeasurableSet]
  refine (aux_cycle_offdiag_row_destination_bound p hp x y i j (hpos i) hu (hx i hi) hY).trans ?_
  change _ ≤ ENNReal.ofReal _ * aux_cycleNameLaw y {j}
  rw [aux_cycle_name_mass, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change (y j : ℝ)/((1-u)*(Y-2)) ≤ _
  have hpY : 0 < Y := by linarith only [hY]
  calc
    _ = (Y/((1-u)*(Y-2))) * ((y j : ℝ)/Y) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (div_nonneg (y j).2.1 hpY.le)

lemma aux_cycle_long_index {n b : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hn : 12 ≤ ρ * n) (hb : (b : ℝ) ≤ ρ * n / 4) :
    let k := ⌈ρ * n⌉₊ - 1
    k ≤ n ∧ ρ*n/2 ≤ ((k-b : ℕ) : ℝ) ∧ ρ*n/3 ≤ ((k-b : ℕ) : ℝ)-1 := by
  let z := ⌈ρ * n⌉₊
  have hz : ρ * n ≤ (z : ℝ) := Nat.le_ceil _
  have hz₁ : 1 ≤ z := by exact_mod_cast (show (1 : ℝ) ≤ z by linarith)
  have hz₂ : z ≤ n := Nat.ceil_le.mpr (show ρ * (n : ℝ) ≤ n from
    mul_le_of_le_one_left (Nat.cast_nonneg n) hρ)
  have hzb : b ≤ z - 1 := by
    rw [Nat.le_sub_iff_add_le hz₁]
    exact_mod_cast (show (b : ℝ) + 1 ≤ z by linarith)
  have hc : ((z-1-b : ℕ) : ℝ) = (z : ℝ)-1-b := by
    rw [Nat.cast_sub hzb, Nat.cast_sub hz₁, Nat.cast_one]
  change z - 1 ≤ n ∧ _ ∧ _
  exact ⟨(Nat.sub_le _ _).trans hz₂, by rw [hc]; linarith, by rw [hc]; linarith⟩

lemma aux_cycle_long_factor {u Y ρ : ℝ} (hY : 2 < Y)
    (hu : u ≤ 1 - Real.exp (-(ρ^2/48))) (hY' : 2/Y ≤ 1 - Real.exp (-(ρ^2/48))) :
    Y/((1-u)*(Y-2)) ≤ Real.exp (ρ^2/24) := by
  have ha : 0 < Real.exp (-(ρ^2/48)) := Real.exp_pos _
  have hu' : 0 < 1-u := by linarith
  have hYN : 0 < Y := by linarith
  have hmul : Real.exp (-(ρ^2/48)) * Real.exp (-(ρ^2/48)) ≤
      (1-u) * (1 - 2/Y) := mul_le_mul (by linarith) (by linarith)
      ha.le hu'.le
  have he : (1-u)*(Y-2) = ((1-u)*(1-2/Y))*Y := by field_simp
  apply (div_le_iff₀ (mul_pos hu' (by linarith))).2
  rw [he, ← mul_assoc]
  refine le_mul_of_one_le_left hYN.le ?_
  calc
    1 = Real.exp (ρ^2/24) * (Real.exp (-(ρ^2/48)) * Real.exp (-(ρ^2/48))) := by
      rw [← Real.exp_add, ← Real.exp_add, show ρ^2/24 + (-(ρ^2/48) + -(ρ^2/48)) = 0 by ring, Real.exp_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)

lemma aux_cycle_long_tail {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∀ᶠ i in atTop, ∀ x y : Fin (ns i) → unitInterval,
      (∑ j, (x j : ℝ)) ≤ 3 * (ns i : ℝ) / Real.sqrt ((p i : ℝ) * ns i) →
      (ns i : ℝ) / (6 * Real.sqrt ((p i : ℝ) * ns i)) ≤ (∑ j, (y j : ℝ)) →
      (∀ (m : Fin (ns i)) (j : {j : Fin (ns i) // j ≠ m}),
         0 < 1 - (p i : ℝ)*(x m : ℝ)*(y j : ℝ)) →
      aux_cycleOffdiagJointLaw (p i) x y
        (⋃ f : Fin (⌈ρ * (ns i : ℝ)⌉₊ - 1 + 1) ↪ Fin (ns i),
          aux_rotationPathEvent (fun m z => aux_cycleOffdiagDestination m (x m) y (z m)) f) ≤
        ENNReal.ofReal ((ns i : ℝ) * Real.exp (-(ρ^2*(ns i : ℝ)/24))) := by
  let a := 1 - Real.exp (-(ρ^2/48))
  have ha : 0 < a := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (by positivity)))
  have hu := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hc
  have hn : Tendsto (fun i => (ns i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hns
  have hs := Real.tendsto_sqrt_atTop.comp hn
  filter_upwards [(tendsto_order.mp hu).2 a ha,
    (tendsto_order.mp hu).2 (ρ/12) (by positivity),
    (tendsto_atTop.mp hs) (max 18 (12/a)),
    (tendsto_atTop.mp (hn.const_mul_atTop hρ)) 12,
    (tendsto_atTop.mp hc) 1] with i hiu hiu' his hin hic x y hX hY hpos
  let n := ns i
  let c : ℝ := (p i : ℝ)*n
  let u := c^(-(1/4 : ℝ))
  let B := Finset.univ.filter fun m => u < (x m : ℝ)
  let Y := ∑ j, (y j : ℝ)
  have hcp : 0 < c := zero_lt_one.trans_le hic
  have hcn : c ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) (p i).2.2
  have hnp : 0 < (n : ℝ) := hcp.trans_le hcn
  have hp : 0 < (p i : ℝ) := (mul_pos_iff_of_pos_right hnp).mp hcp
  have hsY : Real.sqrt n / 6 ≤ Y := by
    refine le_trans ?_ hY
    apply (le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos_of_pos hcp))).mpr
    calc
      _ = Real.sqrt n * Real.sqrt c := by ring
      _ ≤ Real.sqrt n * Real.sqrt n :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcn) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hY₂ : 2 < Y := by
    have hh := le_max_left (18 : ℝ) (12/a) |>.trans his
    change 18 ≤ Real.sqrt n at hh
    linarith
  have hYa : 2 / Y ≤ a := by
    have hsn := le_max_right (18 : ℝ) (12/a) |>.trans his
    change 12 / a ≤ Real.sqrt n at hsn
    have hh := (div_le_iff₀ ha).mp hsn
    apply (div_le_iff₀ (by linarith : 0 < Y)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsY ha.le]
  have hB : (B.card : ℝ) ≤ ρ*n/4 := by
    have h := aux_cycle_bigset_card x hcp hX
    change (B.card : ℝ) ≤ 3 * n * u at h
    refine h.trans ?_
    change u < ρ / 12 at hiu'
    nlinarith [mul_le_mul_of_nonneg_left hiu'.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  obtain ⟨hk,h₁,h₂⟩ := aux_cycle_long_index hρ'.le hin hB
  have hu₁ : u < 1 := by
    change u < a at hiu
    exact hiu.trans (by dsimp [a]; linarith [Real.exp_pos (-(ρ^2/48))])
  exact aux_cycle_offdiag_long_path_bound (by exact_mod_cast hnp) (p i) hp x y hpos hu₁ hρ hY₂
    (aux_cycle_long_factor hY₂ hiu.le hYa) _ hk B
    (fun m hm => le_of_not_gt fun hh => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)) h₁ h₂

lemma aux_cycle_path_of_permutation {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (dest : ι → Ω → Option ι) {z : Ω} (σ : Equiv.Perm ι) (hσ : σ.IsCycle)
    (hnext : ∀ i ∈ σ.support, dest i z = some (σ i)) (k : ℕ) (hk : k+1 ≤ σ.support.card) :
    z ∈ ⋃ f : Fin (k+1) ↪ ι, aux_rotationPathEvent dest f := by
  obtain ⟨x,hx⟩ := hσ.nonempty_support
  let path : Fin (k+1) → ι := fun i => (σ ^ (i : ℕ)) x
  have hinj : Function.Injective path := by
    intro i j he
    have hp : σ ^ (i : ℕ) = σ ^ (j : ℕ) := hσ.pow_eq_pow_iff.mpr
      ⟨x,Equiv.Perm.mem_support.mp hx,he⟩
    apply Fin.ext
    rw [pow_inj_mod] at hp
    rw [Nat.mod_eq_of_lt (i.isLt.trans_le (hk.trans_eq hσ.orderOf.symm)),
      Nat.mod_eq_of_lt (j.isLt.trans_le (hk.trans_eq hσ.orderOf.symm))] at hp
    exact hp
  refine Set.mem_iUnion.mpr ⟨⟨path,hinj⟩,?_⟩
  intro i
  have he : σ (path i.castSucc) = path i.succ := by
    change σ ((σ ^ (i : ℕ)) x) = (σ ^ ((i : ℕ)+1)) x
    rw [pow_succ', Equiv.Perm.mul_apply]
  change dest (path i.castSucc) z = some (path i.succ)
  rw [← he]
  exact hnext _ (Equiv.Perm.pow_apply_mem_support.mpr hx)

lemma aux_cycle_long_event_le_path {Ω : Type*} {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (hn : 0 < n)
    (dest : Fin n → Ω → Option (Fin n)) :
    {z | ∃ σ : Equiv.Perm (Fin n), σ.IsCycle ∧ ρ*(n : ℝ) ≤ (σ.support.card : ℝ) ∧
       ∀ i ∈ σ.support, dest i z = some (σ i)} ⊆
      ⋃ f : Fin (⌈ρ*(n : ℝ)⌉₊-1+1) ↪ Fin n, aux_rotationPathEvent dest f := by
  intro z hz
  obtain ⟨σ,hσ,hcard,hnext⟩ := hz
  have hceil : ⌈ρ*(n : ℝ)⌉₊ ≤ σ.support.card := Nat.ceil_le.mpr hcard
  have h₀ : 1 ≤ ⌈ρ*(n : ℝ)⌉₊ := Nat.one_le_ceil_iff.mpr
    (mul_pos hρ (by exact_mod_cast hn))
  exact aux_cycle_path_of_permutation dest σ hσ hnext _ (by omega)

/- L_rotation_jump -/

lemma aux_cycle_row_min_gap_of_minimal {κ : Type*} [Fintype κ] (x : unitInterval)
    (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) (j : κ)
    (hj : aux_cycleRowMinimal x y row j) :
    aux_cycleMinGap x y row = (row j).2.1 - (x : ℝ) := by
  classical
  let S := aux_cycleRowGaps x y row
  have hm : (row j).2.1-(x : ℝ) ∈ S := (aux_cycle_row_gaps_mem x y row _).2 ⟨j,hj.1,rfl⟩
  have hS : S.Nonempty := ⟨_,hm⟩
  change (if h : S.Nonempty then S.min' h else 0) = _
  rw [dif_pos hS]
  apply le_antisymm (Finset.min'_le _ _ hm)
  obtain ⟨l,hl,he⟩ := (aux_cycle_row_gaps_mem x y row _).mp (Finset.min'_mem S hS)
  exact he ▸ sub_le_sub_right (hj.2 _ hl) _

lemma aux_cycle_offdiag_dest_of_minimal {n : ℕ} (i : Fin n) (x : unitInterval)
    (y : Fin n → unitInterval) (row : {j : Fin n // j ≠ i} → Bool × ℝ × ℝ)
    (hinj : Function.Injective fun j => (row j).2.1) (j : {j : Fin n // j ≠ i})
    (hj : aux_cycleRowMinimal x (fun l : {j : Fin n // j ≠ i} => y l) row j) :
    aux_cycleOffdiagDestination i x y row = some j.val := by
  classical
  unfold aux_cycleOffdiagDestination
  split
  next h =>
    rw [aux_cycle_row_minimal_unique x _ row hinj h.choose_spec hj]
  next h => exact (h ⟨j,hj⟩).elim

def aux_cycleMarketRows {n : ℕ} (z : aux_rawMarketSample n) (M : Matching n)
    (i : Fin n) (j : {j : Fin n // j ≠ i}) : Bool × ℝ × ℝ :=
  z (i,M j)

lemma aux_rotation_candidate_score {n : ℕ} (z : aux_rawMarketSample n) (M : Matching n)
    (hX : ∀ m, Function.Injective fun w => (z (m,w)).2.1)
    (hY : ∀ w, Function.Injective fun m => (z (m,w)).2.2)
    (hcX : ∀ m, (z (m,M m)).2.1 ∈ Set.Icc 0 1)
    (hcY : ∀ m, (z (m,M m)).2.2 ∈ Set.Icc 0 1)
    (i j : Fin n) :
    aux_rotationCandidate (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M i (M j) ↔
      z (i,M j) ∈ aux_cycleGapEvent (aux_scoreClamp (z (i,M i)).2.1)
        (aux_scoreClamp (z (j,M j)).2.2) Set.univ := by
  have hx := aux_bfs_sort_rank_lt (fun w => (z (i,w)).2.1) (hX i) (M i) (M j)
  have hy := aux_bfs_sort_rank_lt (fun m => (z (m,M j)).2.2) (hY (M j)) i j
  simp only [aux_rotationCandidate, aux_marketFromEdgeScores, aux_scoreProfile,
    Equiv.symm_apply_apply, hx, hy, aux_cycleGapEvent, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_univ, and_true, Set.mem_Iio, Set.mem_ofPred_eq, aux_scoreClamp_eq (hcX i),
    aux_scoreClamp_eq (hcY j)]

lemma aux_rotation_normalized_transfer {W W' X X' c n a : ℝ} (hc : 0 < c) (hn : 0 < n)
    (hW : |W-c*X| ≤ (a/4)*n*Real.sqrt c)
    (hW' : |W'-c*X'| ≤ (a/4)*n*Real.sqrt c)
    (hX : X'-X ≤ (a/2)*n/Real.sqrt c) :
    W'/(n*Real.sqrt c) - W/(n*Real.sqrt c) ≤ a := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hh : c * (X'-X) ≤ (a/2)*n*Real.sqrt c := by
    calc
      _ ≤ c * ((a/2)*n/Real.sqrt c) := mul_le_mul_of_nonneg_left hX hc.le
      _ = (Real.sqrt c)^2 * ((a/2)*n/Real.sqrt c) := by rw [Real.sq_sqrt hc.le]
      _ = _ := by field_simp
  rw [← sub_div, div_le_iff₀ (mul_pos hn hs)]
  have hleft := neg_le_of_abs_le hW
  have hright := le_of_abs_le hW'
  linarith

lemma aux_rotation_successor_score {n : ℕ} (z : aux_rawMarketSample n) (M : Matching n)
    (hX : ∀ m, Function.Injective fun w => (z (m,w)).2.1)
    (hY : ∀ w, Function.Injective fun m => (z (m,w)).2.2)
    (hcX : ∀ m, (z (m,M m)).2.1 ∈ Set.Icc 0 1)
    (hcY : ∀ m, (z (m,M m)).2.2 ∈ Set.Icc 0 1)
    {i j : Fin n}
    (h : aux_rotationSuccessor (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M i = some j) :
    ∃ hj : j ≠ i, aux_cycleRowMinimal (aux_scoreClamp (z (i,M i)).2.1)
      (fun v : {v : Fin n // v ≠ i} => aux_scoreClamp (z (v,M v)).2.2)
      (aux_cycleMarketRows z M i) ⟨j,hj⟩ := by
  obtain ⟨hcan,hbest⟩ := ((aux_rotation_successor _ _ M i).2 j).mp h
  have hne : j ≠ i := by rintro rfl; exact lt_irrefl _ hcan.2.1
  refine ⟨hne, (aux_rotation_candidate_score z M hX hY hcX hcY i j).mp hcan, ?_⟩
  intro l hl
  have hl' := (aux_rotation_candidate_score z M hX hY hcX hcY i l).mpr hl
  have hle := hbest (M l) hl'
  change (z (i,M j)).2.1 ≤ (z (i,M l)).2.1
  apply le_of_not_gt
  intro hlt
  exact (not_lt_of_ge hle) ((aux_bfs_sort_rank_lt _ (hX i) (M l) (M j)).mpr hlt)

lemma aux_rotation_score_increment {n : ℕ} (z : aux_rawMarketSample n) (M : Matching n)
    (σ : Equiv.Perm (Fin n))
    (hX : ∀ m, Function.Injective fun w => (z (m,w)).2.1)
    (hY : ∀ w, Function.Injective fun m => (z (m,w)).2.2)
    (hcX : ∀ m, (z (m,M m)).2.1 ∈ Set.Icc 0 1)
    (hcY : ∀ m, (z (m,M m)).2.2 ∈ Set.Icc 0 1)
    (h : ∀ i ∈ σ.support,
       aux_rotationSuccessor (aux_marketFromEdgeScores z).1 (aux_marketFromEdgeScores z).2 M i = some (σ i)) :
    let x := fun i => aux_scoreClamp (z (i,M i)).2.1
    let y := fun i => aux_scoreClamp (z (i,M i)).2.2
    (∀ i ∈ σ.support, aux_cycleOffdiagDestination i (x i) y (aux_cycleMarketRows z M i) = some (σ i)) ∧
      (∑ e ∈ (Matching.toPartialMatching (σ.trans M)).pairs, (z e).2.1) -
      (∑ e ∈ M.toPartialMatching.pairs, (z e).2.1) =
        ∑ i ∈ σ.support, aux_cycleMinGap (x i) (fun j : {j : Fin n // j ≠ i} => y j)
          (aux_cycleMarketRows z M i) := by
  let x := fun i => aux_scoreClamp (z (i,M i)).2.1
  let y := fun i => aux_scoreClamp (z (i,M i)).2.2
  have hm (i : Fin n) (hi : i ∈ σ.support) :
      ∃ hv : σ i ≠ i, aux_cycleRowMinimal (x i)
        (fun j : {j : Fin n // j ≠ i} => y j) (aux_cycleMarketRows z M i) ⟨σ i,hv⟩ :=
    aux_rotation_successor_score z M hX hY hcX hcY (h i hi)
  constructor
  · intro i hi
    obtain ⟨hv,hm⟩ := hm i hi
    exact aux_cycle_offdiag_dest_of_minimal i (x i) y _ ((hX i).comp (M.injective.comp Subtype.val_injective))
      ⟨σ i,hv⟩ hm
  · simp only [Matching.toPartialMatching, Finset.sum_map, Function.Embedding.coeFn_mk, Equiv.trans_apply,
      ← Finset.sum_sub_distrib]
    calc
      _ = ∑ i ∈ σ.support, ((z (i,M (σ i))).2.1 - (z (i,M i)).2.1) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        rw [Equiv.Perm.mem_support, not_ne_iff] at hi
        rw [hi, sub_self]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hv,hm⟩ := hm i hi
        rw [aux_cycle_row_min_gap_of_minimal _ _ _ _ hm]
        change _ = (z (i,M (σ i))).2.1 - ((x i : unitInterval) : ℝ)
        rw [show ((x i : unitInterval) : ℝ) = (z (i,M i)).2.1 from aux_scoreClamp_eq (hcX i)]

lemma aux_cycle_min_gap_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x : unitInterval) (y : κ → unitInterval) (row : κ → Bool × ℝ × ℝ) :
    aux_cycleMinGap x (y ∘ e) (row ∘ e) = aux_cycleMinGap x y row := by
  classical
  have h : aux_cycleRowGaps x (y ∘ e) (row ∘ e) = aux_cycleRowGaps x y row := by
    ext v
    rw [aux_cycle_row_gaps_mem, aux_cycle_row_gaps_mem]
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨e j,hj,he⟩
    · rintro ⟨j,hj,he⟩
      obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,hj,he⟩
  unfold aux_cycleMinGap
  rw [h]

def aux_cycleEraseEquiv {n : ℕ} (i : Fin n) :
    (Finset.univ.erase i : Finset (Fin n)) ≃ {j : Fin n // j ≠ i} :=
  Equiv.subtypeEquivRight (fun j => by simp)

lemma aux_cycle_offdiag_erase_law {n : ℕ} (p : unitInterval) (x y : Fin n → unitInterval)
    (h : ∀ (i : Fin n) (j : {j : Fin n // j ≠ i}), 0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) :
    MeasurePreserving (fun z (i : Fin n) (j : (Finset.univ.erase i : Finset (Fin n))) => z i (aux_cycleEraseEquiv i j))
      (aux_cycleOffdiagJointLaw p x y)
      (Measure.pi fun i : Fin n => aux_cycleRowLaw p (x i) (fun j : (Finset.univ.erase i : Finset (Fin n)) => y j)) := by
  have hh (i : Fin n) (j : {j : Fin n // j ≠ i}) :
      IsProbabilityMeasure (aux_cycleConditionalEdge p (x i) (y j)) :=
    aux_cycle_conditional_edge_probability p (x i) (y j) (h i j)
  have hh' (i : Fin n) (j : (Finset.univ.erase i : Finset (Fin n))) :
      IsProbabilityMeasure (aux_cycleConditionalEdge p (x i) (y j)) := hh i (aux_cycleEraseEquiv i j)
  have hi (i : Fin n) :
      IsProbabilityMeasure (aux_cycleRowLaw p (x i) (fun j : (Finset.univ.erase i : Finset (Fin n)) => y j)) := by
    unfold aux_cycleRowLaw
    infer_instance
  unfold aux_cycleOffdiagJointLaw
  refine measurePreserving_pi _ _ (f := fun (i : Fin n)
    (z : {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) (j : (Finset.univ.erase i : Finset (Fin n))) =>
      z (aux_cycleEraseEquiv i j)) ?_
  intro i
  have he := measurePreserving_piCongrLeft (α := fun _ : (Finset.univ.erase i : Finset (Fin n)) =>
      Bool × ℝ × ℝ) (fun j => aux_cycleConditionalEdge p (x i) (y j)) (aux_cycleEraseEquiv i).symm
  convert he using 1
  · funext z j
    exact (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ => Bool × ℝ × ℝ) (aux_cycleEraseEquiv i).symm z (aux_cycleEraseEquiv i j)).symm.trans
        (by simp)
  · rfl
  · rfl

def aux_rotationSmallRowEvent {n : ℕ} (x y : Fin n → unitInterval) (ρ t : ℝ) :
    Set ((i : Fin n) → {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) :=
  {rows | ∃ S : Finset (Fin n), (S.card : ℝ) ≤ ρ*n ∧
    t ≤ ∑ i ∈ S, aux_cycleMinGap (x i) (fun j : {j : Fin n // j ≠ i} => y j) (rows i)}

lemma aux_rotation_small_offdiag_tail (d : ℝ) (hd : 0 < d) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ {n : ℕ}, 144 ≤ n → ∀ (p : unitInterval), 0 < (p : ℝ) →
      ∀ (x y : Fin n → unitInterval),
      (∀ (i : Fin n) (j : {j : Fin n // j ≠ i}), 0 < 1-(p : ℝ)*(x i : ℝ)*(y j : ℝ)) →
      (n : ℝ)/(6*Real.sqrt ((p : ℝ)*n)) ≤ ∑ j, (y j : ℝ) →
      aux_cycleOffdiagJointLaw p x y
        (aux_rotationSmallRowEvent x y ρ (d*n/Real.sqrt ((p : ℝ)*n))) ≤
      ENNReal.ofReal (((n : ℝ)+1)*Real.exp (-(d*n/96))) := by
  classical
  obtain ⟨R,hR,h⟩ := aux_cycle_small_tail d hd
  let ρ := min R (1/2)
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hR (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨ρ,hρ,?_⟩
  intro n hn p hp x y hpos hY
  let rowLaw := Measure.pi fun i : Fin n => aux_cycleRowLaw p (x i)
          (fun j : (Finset.univ.erase i : Finset (Fin n)) => y j)
  have hpr (i : Fin n) (j : (Finset.univ.erase i : Finset (Fin n))) :
      IsProbabilityMeasure (aux_cycleConditionalEdge p (x i) (y j)) :=
    aux_cycle_conditional_edge_probability p (x i) (y j) (hpos i (aux_cycleEraseEquiv i j))
  have hrow (i : Fin n) :
      IsProbabilityMeasure (aux_cycleRowLaw p (x i) (fun j : (Finset.univ.erase i : Finset (Fin n)) => y j)) := by
    unfold aux_cycleRowLaw
    infer_instance
  have : IsProbabilityMeasure rowLaw := by unfold rowLaw; infer_instance
  let K (i : Fin n) := ↥(Finset.univ.erase i : Finset (Fin n))
  let E := {rows : (i : Fin n) → K i → Bool × ℝ × ℝ |
      ∃ S : Finset (Fin n), (S.card : ℝ) ≤ R*n ∧ d*n/Real.sqrt ((p : ℝ)*n) ≤
        ∑ i ∈ S, aux_cycleMinGap (x i) (fun j : (Finset.univ.erase i : Finset (Fin n)) => y j) (rows i)}
  have hE : MeasurableSet E := by
    have hterm (i : Fin n) : Measurable (fun rows : (i : Fin n) → K i → Bool × ℝ × ℝ =>
        aux_cycleMinGap (x i) (fun j : (Finset.univ.erase i : Finset (Fin n)) => y j) (rows i)) :=
      (aux_cycle_min_gap_measurable _ _).comp (measurable_pi_apply i)
    rw [show E = ⋃ S : {S : Finset (Fin n) // (S.card : ℝ) ≤ R*n},
        {rows | d*n/Real.sqrt ((p : ℝ)*n) ≤
          ∑ i ∈ S.1, aux_cycleMinGap (x i) (fun j : (Finset.univ.erase i : Finset (Fin n)) => y j) (rows i)}
        by ext rows; simp [E]]
    exact MeasurableSet.iUnion fun S => measurableSet_le measurable_const
      (Finset.measurable_sum _ (fun i _ => hterm i))
  have hpE := aux_cycle_offdiag_erase_law p x y hpos
  refine (measure_mono (t := (fun z i j => z i (aux_cycleEraseEquiv i j)) ⁻¹' E) ?_).trans ?_
  · rintro z ⟨S,hS,hval⟩
    refine ⟨S, hS.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)), ?_⟩
    refine hval.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
    exact (aux_cycle_min_gap_reindex (aux_cycleEraseEquiv i) (x i) _ (z i)).symm
  · rw [hpE.measure_preimage hE.nullMeasurableSet]
    change rowLaw E ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top rowLaw E)]
    exact ENNReal.ofReal_le_ofReal (h hn p hp x y (fun i j hj => hpos i (aux_cycleEraseEquiv i ⟨j,hj⟩)) hY)

def aux_rotationScoreRowEvent {n : ℕ} (x y : Fin n → unitInterval) (t : ℝ) :
    Set ((i : Fin n) → {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) :=
  {z | ∃ σ : Equiv.Perm (Fin n), σ.IsCycle ∧
    (∀ i ∈ σ.support, aux_cycleOffdiagDestination i (x i) y (z i) = some (σ i)) ∧
    t ≤ ∑ i ∈ σ.support, aux_cycleMinGap (x i) (fun j : {j : Fin n // j ≠ i} => y j) (z i)}

lemma aux_rotation_offdiag_score_tail {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop)
    (d : ℝ) (hd : 0 < d) :
    ∃ ρ > 0, ∀ᶠ i in atTop, ∀ x y : Fin (ns i) → unitInterval,
      (∑ j, (x j : ℝ)) ≤ 3 * (ns i : ℝ) / Real.sqrt ((p i : ℝ) * ns i) →
      (ns i : ℝ) / (6 * Real.sqrt ((p i : ℝ) * ns i)) ≤ (∑ j, (y j : ℝ)) →
      (∀ (m : Fin (ns i)) (j : {j : Fin (ns i) // j ≠ m}),
         0 < 1 - (p i : ℝ)*(x m : ℝ)*(y j : ℝ)) →
      aux_cycleOffdiagJointLaw (p i) x y
        (aux_rotationScoreRowEvent x y (d*ns i/Real.sqrt ((p i : ℝ)*ns i))) ≤
        ENNReal.ofReal ((ns i : ℝ) * Real.exp (-(ρ^2*(ns i : ℝ)/24))) +
          ENNReal.ofReal (((ns i : ℝ)+1) * Real.exp (-(d*(ns i : ℝ)/96))) := by
  obtain ⟨ρ,hρ,hsmall⟩ := aux_rotation_small_offdiag_tail d hd
  refine ⟨ρ,hρ.1,?_⟩
  filter_upwards [aux_cycle_long_tail hns p hc hρ.1 hρ.2, (tendsto_atTop.mp hns) 144,
    (tendsto_atTop.mp hc) 1] with i hlong hni hci x y hX hY hpos
  let n := ns i
  have hn : 0 < n := by omega
  have hp : 0 < (p i : ℝ) := (mul_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp
    (zero_lt_one.trans_le hci)
  let t := d*n/Real.sqrt ((p i : ℝ)*n)
  let B := aux_rotationSmallRowEvent x y ρ t
  let dest := fun m (z : (i : Fin n) → {j : Fin n // j ≠ i} → Bool × ℝ × ℝ) =>
    aux_cycleOffdiagDestination m (x m) y (z m)
  let A := ⋃ f : Fin (⌈ρ*(n : ℝ)⌉₊-1+1) ↪ Fin n, aux_rotationPathEvent dest f
  have hsub : aux_rotationScoreRowEvent x y t ⊆ A ∪ B := by
    rintro z ⟨σ,hσ,hnext,hsum⟩
    by_cases hlarge : ρ*(n : ℝ) ≤ (σ.support.card : ℝ)
    · exact Or.inl (aux_cycle_long_event_le_path ρ hρ.1 hn dest ⟨σ,hσ,hlarge,hnext⟩)
    · exact Or.inr ⟨σ.support, (lt_of_not_ge hlarge).le, hsum⟩
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
  exact add_le_add (hlong x y hX hY hpos) (hsmall hni (p i) hp x y hpos hY)

end Arxiv.«2406.10319»
