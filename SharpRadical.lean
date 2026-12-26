/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import BlockPrimes

/-!
Quantitative version with asymptotically best possible leading constant.
Primes at most K/2 make no contribution to the radical used in the theorem.
-/

open Filter Finset Real
noncomputable section
namespace HighBlocks

/-- Fixed lower bound L on all lengths, variable maximum K. -/
theorem radical_scale {r L : ℕ} (hL : 12*r < L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ (a b : Fin r → ℕ), (∀ i, L ≤ b i) →
      (∀ i, b i ≤ K) → (∃ i, b i = K) →
      (((L : ℝ)-12*r)*(1/2-δ)-60*r)*K < L * log (shortRad r K (total a b)) := by
  have hL0 : 1 ≤ L := by omega
  obtain ⟨N,hN⟩ := good_exists hL0
  filter_upwards [pnt hδ, lcm_small, eventually_ge_atTop N, eventually_ge_atTop 8]
    with K hp hl h0 h8
  intro a b hd hb hi
  have h1 := aggregate (a := a) hL0 h8 h0 hN hb hd hl
  have h2 := budget_lower (a := a) hδ (by omega) hp hl hb hi
  have h3 := mul_lt_mul_of_pos_left h2
    (show (0 : ℝ) < (L : ℝ)-12*r by
      exact sub_pos.mpr (by exact_mod_cast hL))
  have hs : log (budget K a b) = log (pool K a b) + log (shortRad r K (total a b)) := by
    have := pool_pos K a b
    have := shortRad_pos r K (total a b)
    rw [budget,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  rw [hs] at h1 h3
  linarith only [h1,h3]

/-- With minimum length tending to infinity, the logarithm of the radical
supported on large primes of multiplicities 1 through r is at least
(1/2-o(1)) times the maximum length, uniformly in the endpoints. -/
theorem large_rare_primes (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, ∀ a b : Fin r → ℕ, (∀ i, L ≤ b i) →
      ∀ K : ℕ, (∀ i, b i ≤ K) → (∃ i, b i = K) →
      (1/2-ε)*K < log (shortRad r K (total a b)) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max (12*(r : ℝ)) (132*r/ε))
  have hr : 12*r < L := by exact_mod_cast ((le_max_left _ _).trans_lt hL)
  have he := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hL)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (radical_scale hr (half_pos hε))
  refine ⟨max L N,?_⟩
  intro a b hd K hb hi
  obtain ⟨i,hi⟩ := hi
  have hK : N ≤ K := by have := hd i; omega
  have hh := hN K hK a b (fun j => by have := hd j; omega) hb ⟨i,hi⟩
  have H : (L : ℝ)*(1/2-ε) ≤ ((L : ℝ)-12*r)*(1/2-ε/2)-60*r := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hε.le]
  have hfin := (mul_le_mul_of_nonneg_right H (Nat.cast_nonneg (α := ℝ) K)).trans_lt hh
  rw [mul_assoc] at hfin
  exact lt_of_mul_lt_mul_left hfin (by positivity)

/-- At the concrete linear threshold, a uniform exponential lower bound. -/
theorem radical_linear (r : ℕ) (hr : 0 < r) :
    ∀ᶠ K : ℕ in atTop, ∀ (a b : Fin r → ℕ), (∀ i, 256*r ≤ b i) →
      (∀ i, b i ≤ K) → (∃ i, b i = K) →
      (K : ℝ)/5 < log (shortRad r K (total a b)) := by
  filter_upwards [radical_scale (show 12*r < 256*r by omega)
    (show (0 : ℝ) < 1/32 by norm_num)] with K hK
  intro a b hd hb hi
  have h := hK a b hd hb hi
  push_cast at h
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) r)
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) K)]

end HighBlocks
