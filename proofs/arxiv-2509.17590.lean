import OMAStatements.S_arxiv_2509_17590

-- Problem: Squared overshoot bound for a sub-Gaussian random variable
-- Upstream: formal-conjectures statements/arxiv-2509.17590.lean:0 (declaration OMA.S_arxiv_2509_17590.main)
-- Credit: @Faisven22

open MeasureTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_17590.main := by
  intro Ω _ P _ X σ hX hσ2 hmgf a ha
  let Y : Ω → ℝ := fun ω => max (X ω - a) 0
  have hY_nn : 0 ≤ Y := fun ω => le_max_right _ _
  have hY_meas : Measurable Y := (hX.sub measurable_const).max measurable_const
  -- Step 1: Layer-cake representation of E[Y^2]
  have hlayer : ∫⁻ ω, ENNReal.ofReal ((Y ω) ^ 2) ∂P =
      ∫⁻ t in Ioi (0 : ℝ), P {ω | t ≤ Y ω} * ENNReal.ofReal (2 * t) := by
    have hsq : ∀ ω, (Y ω) ^ 2 = ∫ t in (0 : ℝ)..Y ω, 2 * t := by
      intro ω
      have hd : ∀ t ∈ uIcc (0 : ℝ) (Y ω), HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        intro t _
        simpa using (hasDerivAt_pow 2 t)
      have hint : IntervalIntegrable (fun t : ℝ => 2 * t) volume 0 (Y ω) :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 (Y ω)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      ring
    simp_rw [hsq]
    exact lintegral_comp_eq_lintegral_meas_le_mul_of_measurable P hY_nn hY_meas
      (fun t _ => (continuous_const.mul continuous_id).intervalIntegrable 0 t)
      (measurable_const.mul measurable_id) (fun t ht => by positivity)
  -- Step 2: Chernoff tail bound for P(Y ≥ t) when t > 0
  have htail : ∀ t : ℝ, 0 < t →
      P {ω | t ≤ Y ω} ≤ ENNReal.ofReal (Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2)))) := by
    intro t ht
    let u : ℝ := a + t
    have hu : 0 < u := add_pos ha ht
    let l : ℝ := u / σ ^ 2
    have hl : 0 < l := div_pos hu hσ2
    have hsub : {ω | t ≤ Y ω} ⊆
        {ω | ENNReal.ofReal (Real.exp (l * u)) ≤ ENNReal.ofReal (Real.exp (l * X ω))} := by
      intro ω hω
      have htx : t ≤ X ω - a := (le_max_iff.mp hω).resolve_right (not_le.mpr ht)
      have huX : u ≤ X ω := by linarith
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huX hl.le))
    have hmarkov : ENNReal.ofReal (Real.exp (l * u)) * P {ω | t ≤ Y ω} ≤
        ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2)) := by
      calc
        ENNReal.ofReal (Real.exp (l * u)) * P {ω | t ≤ Y ω}
            ≤ ENNReal.ofReal (Real.exp (l * u)) *
                P {ω | ENNReal.ofReal (Real.exp (l * u)) ≤ ENNReal.ofReal (Real.exp (l * X ω))} :=
              mul_le_mul' le_rfl (measure_mono hsub)
        _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (l * X ω)) ∂P :=
              mul_meas_ge_le_lintegral₀ ((hX.const_mul l).exp.ennreal_ofReal.aemeasurable) _
        _ ≤ ENNReal.ofReal (Real.exp (l ^ 2 * σ ^ 2 / 2)) := hmgf l hl
    have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (-(l * u))))) hmarkov
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hmul
    have hexp : -(l * u) + l ^ 2 * σ ^ 2 / 2 = -(u ^ 2 / (2 * σ ^ 2)) := by
      dsimp only [l]
      have hne : σ ^ 2 ≠ 0 := hσ2.ne'
      field_simp [hne]
      ring
    rwa [hexp] at hmul
  -- Step 3: Exact antiderivative on (0, ∞)
  let F : ℝ → ℝ := fun t => -(2 * σ ^ 2 * Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2))))
  let F' : ℝ → ℝ := fun t => 2 * (a + t) * Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2)))
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => a + x) 1 t := (hasDerivAt_id t).const_add a
    have h2 : HasDerivAt (fun x : ℝ => (a + x) ^ 2) (2 * (a + t) ^ 1 * 1) t := h1.pow 2
    have h3 : HasDerivAt (fun x : ℝ => -((a + x) ^ 2 / (2 * σ ^ 2)))
        (-(2 * (a + t) ^ 1 * 1 / (2 * σ ^ 2))) t := (h2.div_const (2 * σ ^ 2)).neg
    have h4 : HasDerivAt (fun x : ℝ => Real.exp (-((a + x) ^ 2 / (2 * σ ^ 2))))
        (Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2))) * (-(2 * (a + t) ^ 1 * 1 / (2 * σ ^ 2)))) t :=
      h3.exp
    have h5 := (h4.const_mul (2 * σ ^ 2)).neg
    refine h5.congr_deriv ?_
    have h2ne : 2 * σ ^ 2 ≠ 0 := by positivity
    calc
      -(2 * σ ^ 2 * (Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2))) *
          -(2 * (a + t) ^ 1 * 1 / (2 * σ ^ 2))))
          = (2 * σ ^ 2 / (2 * σ ^ 2)) *
              (2 * (a + t) * Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2)))) := by ring
      _ = 2 * (a + t) * Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2))) := by rw [div_self h2ne, one_mul]
  have hF'_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ F' t := by
    intro t ht
    have h1 : 0 < a + t := add_pos ha ht
    dsimp only [F']
    positivity
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ => a + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop a tendsto_id
    have hsq_lim : Tendsto (fun t : ℝ => (a + t) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    have hdiv_lim : Tendsto (fun t : ℝ => (a + t) ^ 2 / (2 * σ ^ 2)) atTop atTop :=
      Tendsto.atTop_div_const (by positivity) hsq_lim
    have hneg_lim : Tendsto (fun t : ℝ => -((a + t) ^ 2 / (2 * σ ^ 2))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hdiv_lim
    have hexp_lim : Tendsto (fun t : ℝ => Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg_lim
    have hmul_lim : Tendsto (fun t : ℝ => -(2 * σ ^ 2 * Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2)))))
        atTop (𝓝 (-(2 * σ ^ 2 * 0))) :=
      (hexp_lim.const_mul (2 * σ ^ 2)).neg
    simpa [F] using hmul_lim
  have hF'_int : IntegrableOn F' (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hderiv t) hF'_nn hF_lim
  have hF'_eval : ∫ t in Ioi (0 : ℝ), F' t = 2 * σ ^ 2 * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hF'_int hF_lim]
    simp [F]
  -- Step 4: Combine everything
  calc
    ∫⁻ ω, ENNReal.ofReal ((Y ω) ^ 2) ∂P
        = ∫⁻ t in Ioi (0 : ℝ), P {ω | t ≤ Y ω} * ENNReal.ofReal (2 * t) := hlayer
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (F' t) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have h1 : P {ω | t ≤ Y ω} * ENNReal.ofReal (2 * t) ≤
            ENNReal.ofReal (Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2)))) * ENNReal.ofReal (2 * t) :=
          mul_le_mul' (htail t ht) le_rfl
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        dsimp only [F']
        have hexp_nn : 0 ≤ Real.exp (-((a + t) ^ 2 / (2 * σ ^ 2))) := (Real.exp_pos _).le
        nlinarith [ht, ha]
    _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), F' t) :=
        (ofReal_integral_eq_lintegral_ofReal hF'_int
          (ae_restrict_of_forall_mem measurableSet_Ioi hF'_nn)).symm
    _ = ENNReal.ofReal (2 * σ ^ 2 * Real.exp (-(a ^ 2 / (2 * σ ^ 2)))) := by rw [hF'_eval]
