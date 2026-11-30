import Wowii418b

/-! Checks that the definitions take the expected values on small graphs, and that the theorem is sharp. -/

open Finset Wowii418b

/-- `i(K₄) = 1`. -/
example : indepDomNum (⊤ : SimpleGraph (Fin 4)) = 1 := by
  apply le_antisymm
  · refine Nat.sInf_le ⟨{0}, by simp [SimpleGraph.IsIndepSet], fun v => ?_, rfl⟩
    by_cases h : v = 0
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨0, by simp, by simpa using Ne.symm h⟩
  · obtain ⟨S, -, hd, hc⟩ := indepDomNum_attained (⊤ : SimpleGraph (Fin 4))
    rw [← hc, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    rcases hd 0 with h | ⟨u, h, -⟩ <;> exact ⟨_, h⟩

/-- `p(K₄) = 1`. -/
example : pathCoverNum (⊤ : SimpleGraph (Fin 4)) = 1 := by
  apply le_antisymm _ (one_le_pathCoverNum _)
  exact Nat.sInf_le ⟨[[0, 1, 2, 3]], ⟨by simp, by decide, by decide⟩, rfl⟩

/-- The star `K₁,₃` with centre `0`. -/
def clawGraph : SimpleGraph (Fin 4) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> exact h.2 h.1⟩

/-- `p(K₁,₃) = 2`. -/
example : pathCoverNum clawGraph = 2 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨[[1, 0, 2], [3]], ⟨by simp [clawGraph], by decide, by decide⟩, rfl⟩
  · have h := card_add_one_le (G := clawGraph) (W := {1, 2}) (T := {0}) (j := 3)
      (by decide) (by simp only [clawGraph]; decide) (by decide) (by decide)
    simp at h
    omega
