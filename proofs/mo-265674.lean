import OMAStatements.S_mo_265674

-- Problem: Equality constraints in mixed-integer optimization
-- Upstream: formal-conjectures statements/mo-265674.lean:0 (declaration OMA.S_mo_265674.main)
-- Credit: @Faisven22

theorem OMA.solution : type_of% @OMA.S_mo_265674.main := by
  intro n m p q A B b C D γ
  let A' : Matrix (Fin (p + q + q)) (Fin n) ℝ :=
    Matrix.of (Fin.append (Fin.append (fun i => A i) (fun j => C j)) (fun j => -(C j)))
  let B' : Matrix (Fin (p + q + q)) (Fin m) ℝ :=
    Matrix.of (Fin.append (Fin.append (fun i => B i) (fun j => D j)) (fun j => -(D j)))
  let b' : Fin (p + q + q) → ℝ := Fin.append (Fin.append b γ) (-γ)
  have hA1 : ∀ i, A' (Fin.castAdd q (Fin.castAdd q i)) = A i := fun i => by
    ext c; simp [A', Fin.append_left]
  have hA2 : ∀ j, A' (Fin.castAdd q (Fin.natAdd p j)) = C j := fun j => by
    ext c; simp [A', Fin.append_left, Fin.append_right]
  have hA3 : ∀ j, A' (Fin.natAdd (p + q) j) = -(C j) := fun j => by
    ext c; simp [A', Fin.append_right]
  have hB1 : ∀ i, B' (Fin.castAdd q (Fin.castAdd q i)) = B i := fun i => by
    ext c; simp [B', Fin.append_left]
  have hB2 : ∀ j, B' (Fin.castAdd q (Fin.natAdd p j)) = D j := fun j => by
    ext c; simp [B', Fin.append_left, Fin.append_right]
  have hB3 : ∀ j, B' (Fin.natAdd (p + q) j) = -(D j) := fun j => by
    ext c; simp [B', Fin.append_right]
  have hb1 : ∀ i, b' (Fin.castAdd q (Fin.castAdd q i)) = b i := fun i => by
    simp [b', Fin.append_left]
  have hb2 : ∀ j, b' (Fin.castAdd q (Fin.natAdd p j)) = γ j := fun j => by
    simp [b', Fin.append_left, Fin.append_right]
  have hb3 : ∀ j, b' (Fin.natAdd (p + q) j) = -γ j := fun j => by
    simp [b', Fin.append_right]
  refine ⟨A', B', b', ?_⟩
  ext z
  simp only [OMA.S_mo_265674.feas, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hle, heq⟩ k
    induction k using Fin.addCases with
    | left ij =>
      induction ij using Fin.addCases with
      | left i =>
        change A' (Fin.castAdd q (Fin.castAdd q i)) ⬝ᵥ z.1 +
            B' (Fin.castAdd q (Fin.castAdd q i)) ⬝ᵥ (fun r => (z.2 r : ℝ)) ≤
            b' (Fin.castAdd q (Fin.castAdd q i))
        rw [hA1, hB1, hb1]
        exact hle i
      | right j =>
        change A' (Fin.castAdd q (Fin.natAdd p j)) ⬝ᵥ z.1 +
            B' (Fin.castAdd q (Fin.natAdd p j)) ⬝ᵥ (fun r => (z.2 r : ℝ)) ≤
            b' (Fin.castAdd q (Fin.natAdd p j))
        rw [hA2, hB2, hb2]
        exact le_of_eq (congrFun heq j)
    | right j =>
      change A' (Fin.natAdd (p + q) j) ⬝ᵥ z.1 +
          B' (Fin.natAdd (p + q) j) ⬝ᵥ (fun r => (z.2 r : ℝ)) ≤
          b' (Fin.natAdd (p + q) j)
      rw [hA3, hB3, hb3, neg_dotProduct, neg_dotProduct]
      have hj : C j ⬝ᵥ z.1 + D j ⬝ᵥ (fun r => (z.2 r : ℝ)) = γ j := congrFun heq j
      linarith
  · intro h
    refine ⟨fun i => ?_, funext fun j => le_antisymm ?_ ?_⟩
    · have hi := h (Fin.castAdd q (Fin.castAdd q i))
      change A' (Fin.castAdd q (Fin.castAdd q i)) ⬝ᵥ z.1 +
          B' (Fin.castAdd q (Fin.castAdd q i)) ⬝ᵥ (fun r => (z.2 r : ℝ)) ≤
          b' (Fin.castAdd q (Fin.castAdd q i)) at hi
      rw [hA1, hB1, hb1] at hi
      exact hi
    · have hj := h (Fin.castAdd q (Fin.natAdd p j))
      change A' (Fin.castAdd q (Fin.natAdd p j)) ⬝ᵥ z.1 +
          B' (Fin.castAdd q (Fin.natAdd p j)) ⬝ᵥ (fun r => (z.2 r : ℝ)) ≤
          b' (Fin.castAdd q (Fin.natAdd p j)) at hj
      rw [hA2, hB2, hb2] at hj
      exact hj
    · have hj := h (Fin.natAdd (p + q) j)
      change A' (Fin.natAdd (p + q) j) ⬝ᵥ z.1 +
          B' (Fin.natAdd (p + q) j) ⬝ᵥ (fun r => (z.2 r : ℝ)) ≤
          b' (Fin.natAdd (p + q) j) at hj
      rw [hA3, hB3, hb3, neg_dotProduct, neg_dotProduct] at hj
      change γ j ≤ C j ⬝ᵥ z.1 + D j ⬝ᵥ (fun r => (z.2 r : ℝ))
      linarith
