import OMAStatements.S_mo_349386

-- Problem: Contractions of hyper-cubes and how many of them
-- Upstream: formal-conjectures statements/mo-349386.lean:0 (declaration OMA.S_mo_349386.main)
-- Credit: @Faisven22

theorem OMA.solution : type_of% @OMA.S_mo_349386.main := by
  intro e₁ e₂ hne
  refine ⟨
    if e₂ = e₁ + 1 then fun x => decide (x = e₁ + 3)
    else if e₂ = e₁ + 2 then fun x => decide (x = e₁ ∨ x = e₁ + 1)
    else fun x => decide (x = e₁ + 2),
    ?_, ?_⟩
  · revert e₁ e₂ hne; decide
  · revert e₁ e₂ hne; decide
