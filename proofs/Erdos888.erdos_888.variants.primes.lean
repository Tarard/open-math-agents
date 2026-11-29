import FormalConjectures.ErdosProblems.«888»

/-- Four primes `a ≤ b ≤ c ≤ d` whose product is a square pair up as `a = b` and `c = d`. -/
lemma OMA.prime_square {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hsq : IsSquare (a * b * c * d)) :
    a * d = b * c := by
  obtain ⟨s, hs⟩ := hsq
  obtain ⟨t, rfl⟩ := (ha.dvd_mul.1 (⟨b * c * d, by rw [← hs]; ring⟩ : a ∣ s * s)).elim id id
  have h2 : b * c * d = a * (t * t) :=
    Nat.eq_of_mul_eq_mul_left ha.pos (by rw [show a * (b * c * d) = a * b * c * d by ring, hs]; ring)
  have hab' : a = b := by
    rcases ha.dvd_mul.1 (⟨t * t, h2⟩ : a ∣ b * c * d) with h | h
    · rcases ha.dvd_mul.1 h with h | h
      · exact (Nat.prime_dvd_prime_iff_eq ha hb).1 h
      · have := (Nat.prime_dvd_prime_iff_eq ha hc).1 h; omega
    · have := (Nat.prime_dvd_prime_iff_eq ha hd).1 h; omega
  subst hab'
  have h4 : c * d = t * t := Nat.eq_of_mul_eq_mul_left ha.pos (by rw [← h2]; ring)
  obtain ⟨u, rfl⟩ := (hc.dvd_mul.1 (⟨d, h4.symm⟩ : c ∣ t * t)).elim id id
  rw [(Nat.prime_dvd_prime_iff_eq hc hd).1 ⟨u * u, Nat.eq_of_mul_eq_mul_left hc.pos (by rw [h4]; ring)⟩]

/-- The primes up to `n` satisfy the condition of the problem, so a set of size `π n` exists. -/
lemma OMA.p_primeCounting (n : ℕ) : Erdos888.p n (Nat.primeCounting n) ∧ Nat.primeCounting n ≤ n := by
  have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ Finset.Ioc 0 n := fun q hq => by
    rw [Finset.mem_filter, Finset.mem_range] at hq
    exact Finset.mem_Ioc.2 ⟨hq.2.pos, by omega⟩
  have hcard : ((Finset.range (n + 1)).filter Nat.Prime).card = Nat.primeCounting n := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  refine ⟨⟨_, ⟨hsub, fun a ha b hb c hc d hd hab hbc hcd hsq => ?_⟩, hcard⟩, ?_⟩
  · rw [Finset.mem_filter] at ha hb hc hd
    exact OMA.prime_square ha.2 hb.2 hc.2 hd.2 hab hbc hcd hsq
  · have h := Finset.card_le_card hsub
    rw [hcard, Nat.card_Ioc] at h
    omega

/-- Chebyshev's lower bound in the form `n / log n ≤ 4 * π n` for `n ≥ 100`. -/
lemma OMA.chebyshev (n : ℕ) (hn : 100 ≤ n) :
    (n : ℝ) / Real.log n ≤ 4 * (Nat.primeCounting n : ℝ) := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  have h4 : (n : ℝ) / 4 ≤ n * Real.log 2 - Real.log (n + 1) := by
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show (0 : ℝ) ≤ n by positivity),
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < n + 1)),
      Real.log_sqrt (by positivity : (0 : ℝ) ≤ n + 1),
      (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩ : Real.sqrt ((n : ℝ) + 1) ≤ n / 8)]
  have := div_le_div_of_nonneg_right h4 hlogpos.le
  linarith [Chebyshev.pi_ge n, show (n : ℝ) / Real.log n = 4 * ((n : ℝ) / 4 / Real.log n) by field_simp]

theorem OMA.solution : type_of% @Erdos888.erdos_888.variants.primes := by
  refine Asymptotics.IsBigO.of_bound 4 (Filter.eventually_atTop.2 ⟨100, fun n hn => ?_⟩)
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  classical
  exact (OMA.chebyshev n hn).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2
    (Nat.le_findGreatest (OMA.p_primeCounting n).2 (OMA.p_primeCounting n).1)) (by norm_num))
