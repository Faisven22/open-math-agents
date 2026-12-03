import OMAStatements.S_mo_359368

open OMA.S_mo_359368

theorem OMA.solution : type_of% @OMA.S_mo_359368.main := by
  refine ⟨fun R _ => ⟨?_, Submonoid.gc_saturation R⟩, ?_, ?_⟩
  · intro S I
    rw [differences, Ideal.span_le, Set.image_subset_iff]
    rfl
  · intro hgc
    have hle : differences (onePlus (⊥ : Ideal ℤ)).saturation.toSubmonoid ≤ ⊥ :=
      (hgc _ _).mpr le_rfl
    have hneg : (-1 : ℤ) ∈ (onePlus (⊥ : Ideal ℤ)).saturation :=
      Submonoid.mem_saturation_iff.mpr ⟨-1, show (-1 : ℤ) * (-1) - 1 ∈ (⊥ : Ideal ℤ) by simp⟩
    have hmem : (-1 : ℤ) - 1 ∈ (⊥ : Ideal ℤ) :=
      hle (Ideal.subset_span ⟨-1, hneg, rfl⟩)
    rw [Ideal.mem_bot] at hmem
    omega
  · intro hgc
    let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let S : SaturatedSubmonoid ℤ := (onePlus (⊥ : Ideal ℤ)).saturation
    have hneg : (-1 : ℤ) ∈ S :=
      Submonoid.mem_saturation_iff.mpr ⟨-1, show (-1 : ℤ) * (-1) - 1 ∈ (⊥ : Ideal ℤ) by simp⟩
    have h2 : (2 : ℤ) ∈ differences S.toSubmonoid := by
      have h : (-1 : ℤ) - 1 ∈ differences S.toSubmonoid := Ideal.subset_span ⟨-1, hneg, rfl⟩
      simpa using (differences S.toSubmonoid).neg_mem h
    have hle : I ≤ differences S.toSubmonoid :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2)
    have hsat : (onePlus I).saturation ≤ S := (hgc I S).mpr hle
    have h3I : (3 : ℤ) ∈ onePlus I := by
      show (3 : ℤ) - 1 ∈ I
      exact Ideal.subset_span (by norm_num)
    have h3S : (3 : ℤ) ∈ S := hsat (Submonoid.le_toSubmonoid_saturation h3I)
    obtain ⟨y, hy⟩ := Submonoid.mem_saturation_iff.mp h3S
    change (3 : ℤ) * y - 1 ∈ (⊥ : Ideal ℤ) at hy
    rw [Ideal.mem_bot] at hy
    omega
