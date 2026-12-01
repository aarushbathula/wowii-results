import CubicEq.Main

/-! A connected cubic graph without a Hamiltonian path, so `six_mul_lt` is not vacuous. -/

namespace CubicEq

/-- The edges of `K₄` with one edge subdivided, as a relation on `{0,…,4}`; `0` has degree two. -/
def blobEdges : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- Vertex `0` is the centre; the blob of `i ≥ 1` is `(i - 1) / 5`. -/
def blob (i : Fin 16) : ℕ := (i.val - 1) / 5

def wAdj (i j : Fin 16) : Bool :=
  (i.val == 0 && j.val != 0 && (j.val - 1) % 5 == 0) ||
  (j.val == 0 && i.val != 0 && (i.val - 1) % 5 == 0) ||
  (i.val != 0 && j.val != 0 && blob i == blob j &&
    (blobEdges.contains ((i.val - 1) % 5, (j.val - 1) % 5) ||
      blobEdges.contains ((j.val - 1) % 5, (i.val - 1) % 5)))

/-- A centre joined to three copies of the five-vertex blob. -/
def W : SimpleGraph (Fin 16) where
  Adj i j := wAdj i j = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel W.Adj := fun i j => inferInstanceAs (Decidable (wAdj i j = true))

theorem W_degree : ∀ v, W.degree v = 3 := by decide +kernel

/-- For each vertex, a smaller neighbour. -/
def wDown (i : Fin 16) : Fin 16 := ![0, 0, 1, 1, 2, 2, 0, 6, 6, 7, 7, 0, 11, 11, 12, 12] i

theorem W_connected : W.Connected := by
  have hf : ∀ v, v = 0 ∨ (W.Adj v (wDown v) ∧ wDown v < v) := by decide +kernel
  have h : ∀ k : ℕ, ∀ v : Fin 16, v.val = k → W.Reachable v 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      rcases hf v with rfl | ⟨h1, h2⟩
      · exact .refl _
      · exact h1.reachable.trans (ih _ (by have : (wDown v).val < v.val := h2; omega) _ rfl)
  exact ⟨fun u v => (h _ u rfl).trans (h _ v rfl).symm⟩

theorem blob_eq : ∀ i j : Fin 16, W.Adj i j → i ≠ 0 → j ≠ 0 → blob i = blob j := by
  decide +kernel

theorem blob_const : ∀ l : List (Fin 16), l.IsChain W.Adj → (∀ v ∈ l, v ≠ 0) →
    ∃ k, ∀ v ∈ l, blob v = k := by
  intro l
  induction l with
  | nil => exact fun _ _ => ⟨0, by simp⟩
  | cons a t ih =>
    intro hch h0
    rcases t with _ | ⟨b, t⟩
    · exact ⟨blob a, by simp⟩
    · obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hch
      obtain ⟨k, hk⟩ := ih ht fun v hv => h0 v (by simp [hv])
      refine ⟨k, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · rw [blob_eq v b hab (h0 v (by simp)) (h0 b (by simp))]
        exact hk b (by simp)
      · exact hk v hv

theorem two_le_W : 2 ≤ pathCoverNum W := by
  by_contra hlt
  have h1 : pathCoverNum W = 1 := by
    have := one_le_pathCoverNum W
    omega
  obtain ⟨ps, hcov, hl⟩ := pathCoverNum_attained W
  obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp (hl.trans h1)
  have hch := (hcov.1 l (by simp)).2
  have hnd := hcov.2.1
  have hall := hcov.2.2
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hnd hall
  obtain ⟨s, t, rfl⟩ := List.append_of_mem (hall 0)
  have hs0 : ∀ v ∈ s, v ≠ 0 := by
    rintro v hv rfl
    exact (List.disjoint_of_nodup_append hnd) hv (by simp)
  have ht0 : ∀ v ∈ t, v ≠ 0 := by
    rintro v hv rfl
    exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 hv
  obtain ⟨j, hj⟩ := blob_const s (hch.left_of_append) hs0
  obtain ⟨k, hk⟩ := blob_const t (hch.right_of_append.of_cons) ht0
  have hblob : ∀ v : Fin 16, v ≠ 0 → blob v = j ∨ blob v = k := by
    intro v hv
    rcases List.mem_append.mp (hall v) with h | h
    · exact .inl (hj v h)
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h hv
      · exact .inr (hk v h)
  have e1 := hblob 1 (by decide)
  have e2 := hblob 6 (by decide)
  have e3 := hblob 11 (by decide)
  simp [blob] at e1 e2 e3
  omega

/-- **`W` is a connected cubic graph with `p = 2`.** -/
theorem W_spec : W.Connected ∧ (∀ v, W.degree v = 3) ∧ pathCoverNum W = 2 := by
  refine ⟨W_connected, W_degree, ?_⟩
  have h1 := two_le_W
  have h2 := six_mul_lt W_connected W_degree h1
  simp only [Fintype.card_fin] at h2
  omega

end CubicEq

#print axioms CubicEq.W_spec
