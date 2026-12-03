import OMAStatements.S_arxiv_2610_33897

-- Problem: Attainment under a uniform occupation-tail condition
-- Upstream: formal-conjectures statements/arxiv-2610.33897.lean:0 (declaration OMA.S_arxiv_2610_33897.main)
-- Credit: @Faisven22

open Filter MeasureTheory
open scoped ENNReal Topology
open OMA.S_arxiv_2610_33897

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33897.main := by
  intro Ray _ _ _ _ position _ ν htail
  let μ : Measure Ray := (ν 0 : Measure Ray)
  set opt : ℝ≥0∞ := optimum position
  have hsmall : ∀ (ε δ : ℝ≥0∞), 0 < ε → 0 < δ →
      ∃ K : ℕ, μ {ξ | ∃ k ≥ K, occupation position k ξ < opt - ε} < δ := by
    intro ε δ hε hδ
    have hev : ∀ᶠ K in atTop,
        (⨆ m, (ν m : Measure Ray) {ξ | ∃ k ≥ K, occupation position k ξ < opt - ε}) < δ :=
      (htail ε hε).eventually (Iio_mem_nhds hδ)
    obtain ⟨K, hK⟩ := hev.exists
    refine ⟨K, lt_of_le_of_lt ?_ hK⟩
    exact le_iSup (fun m => (ν m : Measure Ray)
      {ξ | ∃ k ≥ K, occupation position k ξ < opt - ε}) 0
  by_cases hopt : opt = ⊤
  · obtain ⟨K, hK⟩ := hsmall 1 1 zero_lt_one zero_lt_one
    have huniv : μ Set.univ = 1 := measure_univ
    have hne : {ξ | ∃ k ≥ K, occupation position k ξ < opt - 1} ≠ Set.univ := by
      intro hEq
      rw [hEq, huniv] at hK
      exact lt_irrefl 1 hK
    have hex : ∃ ξ : Ray, ξ ∉ {ξ | ∃ k ≥ K, occupation position k ξ < opt - 1} := by
      by_contra h
      push Not at h
      exact hne (Set.eq_univ_of_forall h)
    obtain ⟨ξ, hξ⟩ := hex
    refine ⟨ξ, ?_⟩
    rw [hopt]
    have htop_sub : opt - 1 = ⊤ := by rw [hopt]; simp
    rw [htop_sub] at hξ
    have hge : ∀ᶠ k in atTop, (⊤ : ℝ≥0∞) ≤ occupation position k ξ := by
      refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
      by_contra hlt
      exact hξ ⟨k, hk, lt_of_not_ge hlt⟩
    exact eq_top_iff.mpr (Filter.le_liminf_of_le (by isBoundedDefault) hge)
  · let ε : ℕ → ℝ≥0∞ := fun j => ((j + 1 : ℕ) : ℝ≥0∞)⁻¹
    let δ : ℕ → ℝ≥0∞ := fun j => (2 : ℝ≥0∞)⁻¹ ^ (j + 2)
    have hε_pos : ∀ j, 0 < ε j := fun j =>
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (j + 1))
    have hδ_pos : ∀ j, 0 < δ j := fun j =>
      ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) (j + 2)
    have hchoose : ∀ j, ∃ K : ℕ,
        μ {ξ | ∃ k ≥ K, occupation position k ξ < opt - ε j} < δ j :=
      fun j => hsmall (ε j) (δ j) (hε_pos j) (hδ_pos j)
    choose K hK using hchoose
    let B : ℕ → Set Ray := fun j => {ξ | ∃ k ≥ K j, occupation position k ξ < opt - ε j}
    have hsum_δ : (∑' j : ℕ, δ j) = (2 : ℝ≥0∞)⁻¹ := by
      have hfactor : (∑' j : ℕ, δ j) = (2 : ℝ≥0∞)⁻¹ ^ 2 * ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun j => ?_
        simp only [δ, pow_add, mul_comm]
      rw [hfactor, ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        have hadd : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
        exact ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (by norm_num)) hadd.symm
      rw [hsub, inv_inv, sq, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    have htwo_lt : (2 : ℝ≥0∞)⁻¹ < 1 := by
      rw [← inv_one]
      exact ENNReal.inv_strictAnti (by norm_num : (1 : ℝ≥0∞) < 2)
    have hU_lt : μ (⋃ j, B j) < 1 := by
      calc
        μ (⋃ j, B j) ≤ ∑' j, μ (B j) := measure_iUnion_le B
        _ ≤ ∑' j, δ j := ENNReal.tsum_le_tsum fun j => le_of_lt (hK j)
        _ = (2 : ℝ≥0∞)⁻¹ := hsum_δ
        _ < 1 := htwo_lt
    have huniv : μ Set.univ = 1 := measure_univ
    have hne : (⋃ j, B j) ≠ Set.univ := by
      intro hEq
      rw [hEq, huniv] at hU_lt
      exact lt_irrefl 1 hU_lt
    have hex : ∃ ξ : Ray, ξ ∉ ⋃ j, B j := by
      by_contra h
      push Not at h
      exact hne (Set.eq_univ_of_forall h)
    obtain ⟨ξ, hξ⟩ := hex
    refine ⟨ξ, le_antisymm (le_iSup (fun r => liminf (fun k => occupation position k r) atTop) ξ) ?_⟩
    set L : ℝ≥0∞ := liminf (fun k => occupation position k ξ) atTop
    have hbound : ∀ j, opt - ε j ≤ L := by
      intro j
      have hnot : ξ ∉ B j := fun hmem => hξ (Set.mem_iUnion.mpr ⟨j, hmem⟩)
      have hev : ∀ᶠ k in atTop, opt - ε j ≤ occupation position k ξ := by
        refine eventually_atTop.mpr ⟨K j, fun k hk => ?_⟩
        by_contra hlt
        exact hnot ⟨k, hk, lt_of_not_ge hlt⟩
      exact Filter.le_liminf_of_le (by isBoundedDefault) hev
    by_contra hnotle
    have hL_lt : L < opt := lt_of_not_ge hnotle
    have hL_ne : L ≠ ⊤ := ne_top_of_lt hL_lt
    have htoReal : L.toReal < opt.toReal := (ENNReal.toReal_lt_toReal hL_ne hopt).mpr hL_lt
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr htoReal)
    have hε_ne : ε j ≠ ⊤ := ENNReal.inv_ne_top.mpr (by positivity)
    have hε_toReal : (ε j).toReal = 1 / ((j : ℝ) + 1) := by
      change (((j + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal = 1 / ((j : ℝ) + 1)
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one, one_div]
    have hsum_toReal : (L + ε j).toReal < opt.toReal := by
      rw [ENNReal.toReal_add hL_ne hε_ne, hε_toReal]
      linarith
    have hsum_lt : L + ε j < opt :=
      (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨hL_ne, hε_ne⟩) hopt).mp hsum_toReal
    have hopt_le : opt ≤ L + ε j := tsub_le_iff_right.mp (hbound j)
    exact not_lt_of_ge hopt_le hsum_lt
