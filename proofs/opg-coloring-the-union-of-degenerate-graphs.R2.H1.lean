import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R2

-- Step opg-coloring-the-union-of-degenerate-graphs.R2.H1: hypothesis H1 of reduction opg-coloring-the-union-of-degenerate-graphs.R2
-- Credit: @Tarard
-- H1 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)     [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],     IsDegenerate G₁ 1 → IsDegenerate G₂ 2 →     (∀ v, (Finset.univ.filter (fun w => G₁.Adj v w)).card ≤ 2) →     (G₁ ⊔ G₂).Colorable 5

/-- Greedy colouring: if every nonempty vertex set contains a vertex whose neighbours in the set
lie in a set of size at most `k`, the graph is `(k+1)`-colourable. -/
theorem OMA_degenerate_greedy_colorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ)
    (h : ∀ S : Finset V, S.Nonempty →
      ∃ v ∈ S, ∃ N : Finset V, N.card ≤ k ∧ ∀ w ∈ S, G.Adj v w → w ∈ N) :
    G.Colorable (k + 1) := by
  have key : ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      ∃ f : V → Fin (k + 1), ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → f a ≠ f b := by
    intro n
    induction n with
    | zero =>
      intro S hS
      refine ⟨fun _ => 0, ?_⟩
      intro a ha
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
      exfalso
      omega
    | succ n ih =>
      intro S hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv, N, hN, hNv⟩ := h S hne
      obtain ⟨f, hf⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
      have hc : ∃ c : Fin (k + 1), c ∉ N.image f := by
        by_contra hcon
        push_neg at hcon
        have h1 : (Finset.univ : Finset (Fin (k + 1))) ⊆ N.image f := fun c _ => hcon c
        have h2 := Finset.card_le_card h1
        have h3 : (N.image f).card ≤ N.card := Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin] at h2
        omega
      obtain ⟨c, hc⟩ := hc
      refine ⟨Function.update f v c, ?_⟩
      intro a ha b hb hab
      by_cases hav : a = v
      · have hbv : b ≠ v := fun e => hab.ne (hav.trans e.symm)
        have hvb : G.Adj v b := by rw [← hav]; exact hab
        have hbN : b ∈ N := hNv b hb hvb
        have e1 : Function.update f v c a = c := by rw [Function.update_apply, if_pos hav]
        have e2 : Function.update f v c b = f b := by rw [Function.update_apply, if_neg hbv]
        rw [e1, e2]
        intro e
        apply hc
        rw [e]
        exact Finset.mem_image_of_mem f hbN
      · by_cases hbv : b = v
        · have hva : G.Adj v a := by rw [← hbv]; exact hab.symm
          have haN : a ∈ N := hNv a ha hva
          have e1 : Function.update f v c a = f a := by rw [Function.update_apply, if_neg hav]
          have e2 : Function.update f v c b = c := by rw [Function.update_apply, if_pos hbv]
          rw [e1, e2]
          intro e
          apply hc
          rw [← e]
          exact Finset.mem_image_of_mem f haN
        · have e1 : Function.update f v c a = f a := by rw [Function.update_apply, if_neg hav]
          have e2 : Function.update f v c b = f b := by rw [Function.update_apply, if_neg hbv]
          rw [e1, e2]
          exact hf a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab
  obtain ⟨f, hf⟩ := key _ Finset.univ rfl
  exact ⟨SimpleGraph.Coloring.mk f
    (fun {a b} hab => hf a (Finset.mem_univ a) b (Finset.mem_univ b) hab)⟩

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2.H1 := by
  intro V _ _ G₁ G₂ _ _ _ hd2 hmax
  apply OMA_degenerate_greedy_colorable (G₁ ⊔ G₂) 4
  intro S hS
  obtain ⟨v, hv, hvd⟩ := hd2 S hS
  refine ⟨v, hv, S.filter (fun w => G₂.Adj v w) ∪ Finset.univ.filter (fun w => G₁.Adj v w),
    ?_, ?_⟩
  · have h1 : (S.filter (fun w => G₂.Adj v w) ∪ Finset.univ.filter (fun w => G₁.Adj v w)).card
        ≤ (S.filter (fun w => G₂.Adj v w)).card
          + (Finset.univ.filter (fun w => G₁.Adj v w)).card := Finset.card_union_le _ _
    have h2 : (S.filter (fun w => G₂.Adj v w)).card ≤ 2 := hvd
    have h3 : (Finset.univ.filter (fun w => G₁.Adj v w)).card ≤ 2 := hmax v
    omega
  · intro w hw hadj
    rw [SimpleGraph.sup_adj] at hadj
    rcases hadj with h | h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩)
