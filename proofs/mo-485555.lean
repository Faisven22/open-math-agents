import OMAStatements.S_mo_485555

-- Problem: Mean first passage time upper bounded by transition rates and stationary distribution
-- Upstream: formal-conjectures statements/mo-485555.lean:0 (declaration OMA.S_mo_485555.main)
-- Credit: @Faisven22

open scoped BigOperators
open OMA.S_mo_485555

private lemma bound_one_dir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rate : ι → ι → ℝ) (π : ι → ℝ) (t : ι → ι → ℝ)
    (hrate : ∀ i j, i ≠ j → 0 ≤ rate i j)
    (hirr : ∀ i j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < rate i j) i j)
    (hπpos : ∀ i, 0 < π i) (hπsum : (∑ i, π i) = 1)
    (hstat : ∀ f : ι → ℝ, (∑ i, π i * generator rate f i) = 0)
    (hhit : HittingTimes rate t)
    {m n : ι} (hmn : m ≠ n) :
    π m * rate m n * (t n m + t m n) ≤ 1 := by
  obtain ⟨htm_zero, htm_nonneg, htm_gen⟩ := hhit m
  obtain ⟨htn_zero, htn_nonneg, htn_gen⟩ := hhit n
  let f : ι → ℝ := fun i => t n i - t m i
  have hgen_sub : ∀ i, generator rate f i = generator rate (t n) i - generator rate (t m) i := by
    intro i
    simp only [generator, f, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hfn_le_fm : f n ≤ f m := by
    simp only [f, htn_zero, htm_zero, zero_sub, sub_zero]
    linarith [htm_nonneg n, htn_nonneg m]
  have hprop : ∀ a, Relation.ReflTransGen (fun x y => x ≠ y ∧ 0 < rate x y) a m →
      (∀ j, f j ≤ f a) → ∀ j, f j ≤ f m := by
    intro a hpath
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | @head a c hac _ ih =>
      intro ha
      by_cases ham : a = m
      · subst ham; exact ha
      · by_cases han : a = n
        · subst han; exact fun j => (ha j).trans hfn_le_fm
        · have hga : generator rate f a = 0 := by
            rw [hgen_sub, htn_gen a han, htm_gen a ham]
            ring
          have hnonpos : ∀ j ∈ (Finset.univ : Finset ι), rate a j * (f j - f a) ≤ 0 := by
            intro j _
            by_cases hja : j = a
            · subst hja; simp
            · exact mul_nonpos_of_nonneg_of_nonpos (hrate a j (Ne.symm hja)) (sub_nonpos.mpr (ha j))
          have hzero : rate a c * (f c - f a) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hga c (Finset.mem_univ c)
          have hfc : f c = f a := by
            rcases mul_eq_zero.mp hzero with hr | hsub
            · linarith [hac.2]
            · linarith
          exact ih fun j => hfc.symm ▸ ha j
  have hmax : ∀ j, f j ≤ f m := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ f ⟨m, Finset.mem_univ m⟩
    exact hprop a (hirr a m) (fun j => ha j (Finset.mem_univ j))
  have hstat_m : π m * generator rate (t m) m = 1 - π m := by
    have h0 := hstat (t m)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at h0
    have hrest : ∑ i ∈ Finset.univ.erase m, π i * generator rate (t m) i =
        -(∑ i ∈ Finset.univ.erase m, π i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [htm_gen i (Finset.ne_of_mem_erase hi)]
      ring
    have hsum_er : ∑ i ∈ Finset.univ.erase m, π i = 1 - π m := by
      have := Finset.add_sum_erase Finset.univ π (Finset.mem_univ m)
      linarith
    linarith
  have hneg_gen : π m * (-generator rate f m) = 1 := by
    rw [hgen_sub m, htn_gen m hmn]
    linarith
  have hsingle : rate m n * (f m - f n) ≤ -generator rate f m := by
    have hneg_eq : -generator rate f m = ∑ j, rate m j * (f m - f j) := by
      simp only [generator, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hneg_eq]
    refine Finset.single_le_sum (f := fun j => rate m j * (f m - f j)) (fun j _ => ?_)
      (Finset.mem_univ n)
    by_cases hjm : j = m
    · subst hjm; simp
    · exact mul_nonneg (hrate m j (Ne.symm hjm)) (sub_nonneg.mpr (hmax j))
  have hfm_fn : f m - f n = t n m + t m n := by
    simp only [f, htm_zero, htn_zero]
    ring
  calc
    π m * rate m n * (t n m + t m n)
        = π m * (rate m n * (f m - f n)) := by rw [hfm_fn]; ring
    _ ≤ π m * (-generator rate f m) :=
        mul_le_mul_of_nonneg_left hsingle (le_of_lt (hπpos m))
    _ = 1 := hneg_gen

theorem OMA.solution : type_of% @OMA.S_mo_485555.main := by
  intro ι _ rate π t hrate hirr hπpos hπsum hstat hhit m n hmn
  classical
  refine ⟨bound_one_dir rate π t hrate hirr hπpos hπsum hstat hhit hmn, ?_⟩
  rw [add_comm]
  exact bound_one_dir rate π t hrate hirr hπpos hπsum hstat hhit hmn.symm
