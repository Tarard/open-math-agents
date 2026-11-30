import OMAReductions.R_Erdos125_erdos_125_variants_positive_upper_density_R1

-- Step Erdos125.erdos_125.variants.positive_upper_density.R1.H1: hypothesis H1 of reduction Erdos125.erdos_125.variants.positive_upper_density.R1
-- Credit: @Tarard
-- H1 := (∃ c : ℕ, 1 ≤ c ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧       N ≤ c * ((Finset.range N).filter fun n =>         ∃ s t : Finset ℕ, n = (∑ i ∈ s, 3 ^ i) + (∑ j ∈ t, 4 ^ j)).card) →   0 < ({ x : ℕ | (Nat.digits 3 x).toFinset ⊆ {0, 1} } +     { x : ℕ | (Nat.digits 4 x).toFinset ⊆ {0, 1} }).upperDensity

open scoped Pointwise

namespace E125R1H1Aux

theorem sumSplit (b : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, b ^ i = (if 0 ∈ s then 1 else 0) +
      b * ∑ i ∈ (s.filter (fun i => ¬ i = 0)).image (fun i => i - 1), b ^ i := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i = 0) (fun i => b ^ i)]
  congr 1
  · split_ifs with h0 <;> simp [Finset.filter_eq', h0]
  · rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl ?_
      intro i hi
      have hi0 : ¬ i = 0 := (Finset.mem_filter.mp hi).2
      show b ^ i = b * b ^ (i - 1)
      rw [← pow_succ']
      congr 1
      omega
    · intro x hx y hy hxy
      have hx' : x ∈ Finset.filter (fun i => ¬ i = 0) s := by simpa using hx
      have hy' : y ∈ Finset.filter (fun i => ¬ i = 0) s := by simpa using hy
      have hx0 : ¬ x = 0 := (Finset.mem_filter.mp hx').2
      have hy0 : ¬ y = 0 := (Finset.mem_filter.mp hy').2
      have hxy' : x - 1 = y - 1 := hxy
      omega

theorem digitsBound (b : ℕ) (hb : 2 ≤ b) :
    ∀ n : ℕ, ∀ s : Finset ℕ, ∑ i ∈ s, b ^ i = n → ∀ d ∈ Nat.digits b n, d = 0 ∨ d = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs d hd
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp at hd
    · rw [Nat.digits_def' (by omega) hn] at hd
      obtain ⟨t, ht⟩ : ∃ t : Finset ℕ,
          ∑ i ∈ s, b ^ i = (if 0 ∈ s then 1 else 0) + b * ∑ i ∈ t, b ^ i :=
        ⟨_, sumSplit b s⟩
      rw [hs] at ht
      have he1 : (if 0 ∈ s then 1 else 0) < b := by split_ifs <;> omega
      have hmod : n % b = (if 0 ∈ s then 1 else 0) := by
        rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he1]
      have hdiv : n / b = ∑ i ∈ t, b ^ i := by
        rw [ht, Nat.add_mul_div_left _ _ (by omega : 0 < b), Nat.div_eq_of_lt he1, zero_add]
      rcases List.mem_cons.mp hd with h1 | h1
      · rw [h1, hmod]
        split_ifs <;> simp
      · exact ih (n / b) (Nat.div_lt_self hn (by omega)) t hdiv.symm d h1

theorem upper_pos (A B : Set ℕ) (c : ℕ) (hc : 1 ≤ c) (P : ℕ → Prop) {_ : DecidablePred P}
    (hP : ∀ n, P n → ∃ a ∈ A, ∃ b ∈ B, a + b = n)
    (h : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧ N ≤ c * ((Finset.range N).filter P).card) :
    0 < (A + B).upperDensity := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hfreq : ∃ᶠ N in Filter.atTop, (1 / (c:ℝ)) ≤ (A + B).partialDensity Set.univ N := by
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨N, hMN, hN1, hNc⟩ := h M
    refine ⟨N, hMN, ?_⟩
    have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hsub : (((Finset.range N).filter P : Finset ℕ) : Set ℕ) ⊆ (A + B) ∩ Set.Iio N := by
      intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨a, ha, b, hb, hab⟩ := hP n hn.2
      exact Set.mem_inter (Set.mem_add.mpr ⟨a, ha, b, hb, hab⟩) (Set.mem_Iio.mpr hn.1)
    have hfin : ((A + B) ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
    have hcnt : (((Finset.range N).filter P).card : ℝ) ≤ (((A + B) ∩ Set.Iio N).ncard : ℝ) := by
      have hle := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset] at hle
      exact_mod_cast hle
    have hI : ((Set.univ ∩ Set.Iio N : Set ℕ)).ncard = N := by
      rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    have hNcR : (N:ℝ) ≤ (c:ℝ) * (((Finset.range N).filter P).card : ℝ) := by exact_mod_cast hNc
    show (1 / (c:ℝ)) ≤
      ((((A + B) ∩ Set.univ) ∩ Set.Iio N).ncard : ℝ) / ((Set.univ ∩ Set.Iio N).ncard : ℝ)
    rw [hI, Set.inter_univ, le_div_iff₀ hNpos]
    calc 1 / (c:ℝ) * N ≤ 1 / (c:ℝ) * ((c:ℝ) * (((Finset.range N).filter P).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hNcR (by positivity)
      _ = (((Finset.range N).filter P).card : ℝ) := by
          rw [← mul_assoc, one_div, inv_mul_cancel₀ hc0.ne', one_mul]
      _ ≤ (((A + B) ∩ Set.Iio N).ncard : ℝ) := hcnt
  have hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun N => (A + B).partialDensity Set.univ N) :=
    Filter.isBoundedUnder_of ⟨1, fun N => Set.partialDensity_le_one (A + B) Set.univ N⟩
  have hle := Filter.le_limsup_of_frequently_le hfreq hb
  unfold Set.upperDensity
  exact lt_of_lt_of_le (div_pos one_pos hc0) hle

end E125R1H1Aux

theorem OMA.solution : OMA.R_Erdos125_erdos_125_variants_positive_upper_density_R1.H1 := by
  unfold OMA.R_Erdos125_erdos_125_variants_positive_upper_density_R1.H1
  rintro ⟨c, hc, h⟩
  refine E125R1H1Aux.upper_pos _ _ c hc _ ?_ h
  rintro n ⟨s, t, rfl⟩
  refine ⟨∑ i ∈ s, 3 ^ i, ?_, ∑ j ∈ t, 4 ^ j, ?_, rfl⟩
  · rw [Set.mem_setOf_eq]
    intro d hd
    rw [List.mem_toFinset] at hd
    rcases E125R1H1Aux.digitsBound 3 (by norm_num) _ s rfl d hd with rfl | rfl <;> simp
  · rw [Set.mem_setOf_eq]
    intro d hd
    rw [List.mem_toFinset] at hd
    rcases E125R1H1Aux.digitsBound 4 (by norm_num) _ t rfl d hd with rfl | rfl <;> simp
