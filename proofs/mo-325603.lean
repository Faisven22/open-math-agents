import OMAStatements.S_mo_325603

open MeasureTheory OMA.S_mo_325603

private noncomputable def pWt (t : ℝ) (b : Bool) : ℝ :=
  if b then (1 + t) / 2 else (1 - t) / 2

private lemma pWt_nonneg {t : ℝ} (ht : |t| ≤ 1) (b : Bool) : 0 ≤ pWt t b := by
  have ⟨h1, h2⟩ := abs_le.mp ht
  cases b <;> simp [pWt] <;> linarith

private lemma sum_pWt (t : ℝ) : ∑ b : Bool, pWt t b = 1 := by
  simp [pWt]; ring

private lemma sum_pWt_sign (t : ℝ) : ∑ b : Bool, pWt t b * signValue b = t := by
  simp [pWt, signValue]; ring

private lemma sum_prod_pWt_sign {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i₀ : ι) :
    ∑ a : ι → Bool, (∏ i : ι, pWt (x i) (a i)) * signValue (a i₀) = x i₀ := by
  have hterm (a : ι → Bool) :
      (∏ i : ι, pWt (x i) (a i)) * signValue (a i₀) =
        ∏ i : ι, if i = i₀ then pWt (x i) (a i) * signValue (a i) else pWt (x i) (a i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => pWt (x i) (a i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun i => if i = i₀ then pWt (x i) (a i) * signValue (a i) else pWt (x i) (a i))
        (Finset.mem_univ i₀)]
    rw [if_pos rfl, mul_right_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.mem_erase.mp hi).1]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i b => if i = i₀ then pWt (x i) b * signValue b else pWt (x i) b)]
  have hfac (i : ι) :
      (∑ b : Bool, if i = i₀ then pWt (x i) b * signValue b else pWt (x i) b) =
        if i = i₀ then x i else 1 := by
    by_cases h : i = i₀
    · simp only [if_pos h]; exact sum_pWt_sign (x i)
    · simp only [if_neg h]; exact sum_pWt (x i)
  simp_rw [hfac]
  simp

private lemma outer_mem_convexHull {ι κ : Type} [Fintype ι] [Fintype κ]
    {x : ι → ℝ} {y : κ → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    (fun ij : ι × κ => x ij.1 * y ij.2) ∈ convexHull ℝ (signProducts ι κ) := by
  classical
  let w : (ι → Bool) × (κ → Bool) → ℝ := fun ab =>
    (∏ i : ι, pWt (x i) (ab.1 i)) * (∏ j : κ, pWt (y j) (ab.2 j))
  let z : (ι → Bool) × (κ → Bool) → (ι × κ → ℝ) := fun ab ij =>
    signValue (ab.1 ij.1) * signValue (ab.2 ij.2)
  refine mem_convexHull_of_exists_fintype w z ?_ ?_ (fun ab => ⟨ab, rfl⟩) ?_
  · intro ab
    exact mul_nonneg (Finset.prod_nonneg fun i _ => pWt_nonneg (hx i) _)
      (Finset.prod_nonneg fun j _ => pWt_nonneg (hy j) _)
  · simp only [w]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, ← Fintype.prod_sum, ← Fintype.prod_sum]
    simp_rw [sum_pWt]
    simp
  · ext ⟨i₀, j₀⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, z]
    have hmul (ab : (ι → Bool) × (κ → Bool)) :
        (∏ i : ι, pWt (x i) (ab.1 i)) * (∏ j : κ, pWt (y j) (ab.2 j)) *
          (signValue (ab.1 i₀) * signValue (ab.2 j₀)) =
        ((∏ i : ι, pWt (x i) (ab.1 i)) * signValue (ab.1 i₀)) *
          ((∏ j : κ, pWt (y j) (ab.2 j)) * signValue (ab.2 j₀)) := by ring
    simp_rw [hmul]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_prod_pWt_sign, sum_prod_pWt_sign]

theorem OMA.solution : type_of% @OMA.S_mo_325603.main := by
  intro ι κ _ _ C
  constructor
  · rintro ⟨Ω, m, μ, _, X, Y, hXm, hYm, hXb, hYb, hC⟩
    let M : Ω → (ι × κ → ℝ) := fun ω ij => X ij.1 ω * Y ij.2 ω
    have hM_meas : Measurable M :=
      measurable_pi_lambda _ fun ij => (hXm ij.1).mul (hYm ij.2)
    have hM_bound : ∀ ω, ‖M ω‖ ≤ 1 := fun ω => by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro ij
      show |X ij.1 ω * Y ij.2 ω| ≤ 1
      rw [abs_mul]
      calc |X ij.1 ω| * |Y ij.2 ω| ≤ 1 * 1 :=
            mul_le_mul (hXb ij.1 ω) (hYb ij.2 ω) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hM_int : Integrable M μ :=
      Integrable.of_bound hM_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hM_bound)
    have hK_closed : IsClosed (convexHull ℝ (signProducts ι κ)) :=
      ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
    have hmem : (∫ ω, M ω ∂μ) ∈ convexHull ℝ (signProducts ι κ) :=
      (convex_convexHull ℝ _).integral_mem hK_closed
        (Filter.Eventually.of_forall fun ω =>
          outer_mem_convexHull (fun i => hXb i ω) (fun j => hYb j ω))
        hM_int
    have heq : (∫ ω, M ω ∂μ) = C := by
      ext ⟨i, j⟩
      have hproj := (ContinuousLinearMap.proj (R := ℝ) (i, j)).integral_comp_comm hM_int
      exact hproj.symm.trans (hC i j).symm
    exact heq ▸ hmem
  · intro hC
    obtain ⟨α, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hC
    let ab : α → (ι → Bool) × (κ → Bool) := fun k => Classical.choose (hz k)
    have hab : ∀ k ij, signValue ((ab k).1 ij.1) * signValue ((ab k).2 ij.2) = z k ij :=
      fun k ij => congrFun (Classical.choose_spec (hz k)) ij
    let _ : MeasurableSpace α := ⊤
    let μ : Measure α := ∑ k : α, ENNReal.ofReal (w k) • Measure.dirac k
    have hμ : IsProbabilityMeasure μ := ⟨by
      simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw₀ k), hw₁, ENNReal.ofReal_one]⟩
    refine ⟨α, ⊤, μ, hμ, fun i k => signValue ((ab k).1 i), fun j k => signValue ((ab k).2 j),
      fun _ _ _ => trivial, fun _ _ _ => trivial,
      fun i k => by dsimp only; unfold signValue; split_ifs <;> norm_num,
      fun j k => by dsimp only; unfold signValue; split_ifs <;> norm_num, ?_⟩
    intro i j
    have hint : ∀ k ∈ (Finset.univ : Finset α),
        Integrable (fun ω => signValue ((ab ω).1 i) * signValue ((ab ω).2 j))
          (ENNReal.ofReal (w k) • Measure.dirac k) := fun k _ =>
      (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hI : (∫ ω, signValue ((ab ω).1 i) * signValue ((ab ω).2 j) ∂μ) =
        ∑ k : α, w k * z k (i, j) := by
      simp only [μ]
      rw [integral_finsetSum_measure hint]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw₀ k), integral_dirac, smul_eq_mul,
        hab k (i, j)]
    rw [hI, ← hsum]
    simp [Finset.sum_apply, smul_eq_mul]
