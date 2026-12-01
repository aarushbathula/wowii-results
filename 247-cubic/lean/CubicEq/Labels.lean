import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! The counting lemma for the labels of the internal vertices of one path. -/

namespace CubicEq

/-- Labels: `E` external (weight 12), `R` external to a large cycle piece (weight 6),
`A`, `B` adjacent to the first or last vertex of the same path, `N` none of these. -/
inductive Lab
  | E | R | A | B | N
  deriving DecidableEq

open Lab

/-- The rule for consecutive labels. -/
def Rule (x y : Lab) : Prop := (y = A → x = A ∨ x = N) ∧ (x = B → y = B ∨ y = N)

def NoEEE (L : List Lab) : Prop := ¬ [E, E, E] <:+: L

theorem NoEEE.tail {x : Lab} {L : List Lab} (h : NoEEE (x :: L)) : NoEEE L :=
  fun h' => h (h'.trans (List.suffix_cons x L).isInfix)

theorem count_aux (L : List Lab) :
    (L.IsChain Rule → NoEEE L → L.count E ≤ 2 * (L.count N + L.count R) + 2) ∧
    ((E :: L).IsChain Rule → NoEEE (E :: L) → L.count E ≤ 2 * (L.count N + L.count R) + 1) ∧
    ((E :: E :: L).IsChain Rule → NoEEE (E :: E :: L) →
      L.count E ≤ 2 * (L.count N + L.count R)) ∧
    ((B :: L).IsChain Rule → NoEEE L → L.count E ≤ 2 * (L.count N + L.count R)) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨g, t1, t2, t0⟩ := ih
    refine ⟨fun hc hn => ?_, fun hc hn => ?_, fun hc hn => ?_, fun hc hn => ?_⟩
    · cases x
      · have := t1 hc hn
        simp at *; omega
      · have := g hc.tail hn.tail
        simp at *; omega
      · have := g hc.tail hn.tail
        simp at *; omega
      · have := t0 hc hn.tail
        simp at *; omega
      · have := g hc.tail hn.tail
        simp at *; omega
    · rw [List.isChain_cons_cons] at hc
      cases x
      · have := t2 (List.isChain_cons_cons.mpr hc) hn
        simp at *; omega
      · have := g hc.2.tail hn.tail.tail
        simp at *; omega
      · have := hc.1.1 rfl
        simp at this
      · have := t0 hc.2 hn.tail.tail
        simp at *; omega
      · have := g hc.2.tail hn.tail.tail
        simp at *; omega
    · rw [List.isChain_cons_cons, List.isChain_cons_cons] at hc
      cases x
      · exact absurd ⟨[], L, by simp⟩ hn
      · have := g hc.2.2.tail hn.tail.tail.tail
        simp at *; omega
      · have := hc.2.1.1 rfl
        simp at this
      · have := t0 hc.2.2 hn.tail.tail.tail
        simp at *; omega
      · have := g hc.2.2.tail hn.tail.tail.tail
        simp at *; omega
    · rw [List.isChain_cons_cons] at hc
      have h := hc.1.2 rfl
      rcases h with rfl | rfl
      · have := t0 hc.2 hn.tail
        simp at *; omega
      · have := g hc.2.tail hn.tail
        simp at *; omega

theorem exists_N_of_A : ∀ (L : List Lab) (x : Lab), (x :: L).IsChain Rule → x ≠ A → A ∈ L →
    N ∈ x :: L := by
  intro L
  induction L with
  | nil => intro x _ _ h; simp at h
  | cons y L ih =>
    intro x hc hx hA
    rw [List.isChain_cons_cons] at hc
    by_cases hy : y = A
    · rcases hc.1.1 hy with h | h
      · exact absurd h hx
      · simp [h]
    · have hA' : A ∈ L := by
        rcases List.mem_cons.mp hA with h | h
        · exact absurd h.symm hy
        · exact h
      exact List.mem_cons_of_mem _ (ih y hc.2 hy hA')

theorem exists_N_of_B : ∀ L : List Lab, L.IsChain Rule → B ∉ L.getLast? → B ∈ L → N ∈ L := by
  intro L
  induction L with
  | nil => intro _ _ h; simp at h
  | cons y L ih =>
    intro hc hl hB
    cases L with
    | nil => simp at hl hB; exact absurd hB.symm hl
    | cons z L =>
      have hl' : B ∉ (z :: L).getLast? := by simpa [List.getLast?_cons_cons] using hl
      have hc' := hc
      rw [List.isChain_cons_cons] at hc
      by_cases hBz : B ∈ z :: L
      · exact List.mem_cons_of_mem _ (ih hc.2 hl' hBz)
      · have hy : y = B := by
          rcases List.mem_cons.mp hB with h | h
          · exact h.symm
          · exact absurd h hBz
        rcases hc.1.2 hy with h | h
        · exact absurd (by simp [h]) hBz
        · simp [h]

theorem length_eq_counts (L : List Lab) :
    L.length = L.count E + L.count R + L.count A + L.count B + L.count N := by
  induction L with
  | nil => simp
  | cons x L ih => cases x <;> simp <;> omega

theorem label_bound (L : List Lab) (hc : L.IsChain Rule) (hn : NoEEE L)
    (hA : A ∉ L.head?) (hB : B ∉ L.getLast?) (hA2 : L.count A ≤ 2) (hB2 : L.count B ≤ 2) :
    12 * (L.count E + L.count A + L.count B) + 6 * L.count R < 10 * L.length + 8 := by
  have h1 := (count_aux L).1 hc hn
  have h2 := length_eq_counts L
  have h3 : 0 < L.count A → 0 < L.count N := by
    intro h
    have hm := List.count_pos_iff.mp h
    cases L with
    | nil => simp at hm
    | cons x L =>
      have hx : x ≠ A := by simpa using hA
      have hA' : A ∈ L := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h.symm hx
        · exact h
      exact List.count_pos_iff.mpr (exists_N_of_A L x hc hx hA')
  have h4 : 0 < L.count B → 0 < L.count N := fun h =>
    List.count_pos_iff.mpr (exists_N_of_B L hc hB (List.count_pos_iff.mp h))
  omega

end CubicEq
