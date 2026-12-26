/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import BlockControl

/-!
Prime number theorem on a final half-window of the rightmost macroscopic
block. A prime here occurs at most once in every interval, including those
that do not end to the left of the chosen one.
-/
open Finset Filter Real Chebyshev
noncomputable section
namespace HighBlocks

/-- A fixed (small) relative error in PNT suffices. -/
def PrimeWindow (ε : ℝ) (K : ℕ) : Prop :=
  ∀ M : ℕ, K ≤ M → (M : ℝ) ≤ exp 10 * K →
    theta ((M : ℝ) - K / 2) + (1/2-ε)*K < theta M

theorem pnt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ K : ℕ in atTop, PrimeWindow ε K := by
  let δ : ℝ := ε / (4 * exp 10)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (tendsto_theta_div_atTop.eventually
      ((lt_mem_nhds (show 1-δ < (1 : ℝ) by linarith)).and
       (gt_mem_nhds (show (1 : ℝ) < 1+δ by linarith))))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*T)),
    eventually_gt_atTop 0] with K hK hk
  intro M hm hM
  have hm' : (K : ℝ) ≤ M := by exact_mod_cast hm
  have hk' : (0 : ℝ) < K := by positivity
  have hu := (lt_div_iff₀ (show (0 : ℝ) < M by linarith)).mp (hT M (by linarith)).1
  have hv := (div_lt_iff₀ (show (0 : ℝ) < (M : ℝ) - K / 2 by linarith)).mp
    (hT ((M : ℝ) - K / 2) (by linarith)).2
  have he : δ * (M : ℝ) ≤ ε * K / 4 := calc
    _ ≤ δ * (exp 10 * K) := mul_le_mul_of_nonneg_left hM hp.le
    _ = _ := by unfold δ; field_simp
  linarith only [hu,hv,he,mul_pos hp hk',mul_pos hε hk']

variable {r K : ℕ} {a b : Fin r → ℕ}

lemma macro_bound (j : Fin r) (hk : 0 < K) (hm : K ≤ 2*b j)
    (hb : ∀ i, b i ≤ K)
    (hl : 3 * log K.lcmUpto ≤ 4 * (K : ℝ))
    (hB : log (budget K a b) ≤ (K : ℝ) / 2) :
    (↑(a j+b j : ℕ) : ℝ) ≤ exp 10 * K := by
  have hd : 0 < b j := by omega
  have hr : (K : ℝ) ≤ 2*b j := by exact_mod_cast hm
  have h := upper (a := a) j hb hd hl
  have ht : (b j : ℝ) * log (↑(a j+b j : ℕ) : ℝ) ≤ b j * (10+log K) := by
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have hw := le_of_mul_le_mul_left ht (show (0 : ℝ) < b j by positivity)
  have he := (log_le_iff_le_exp (by positivity)).mp hw
  rwa [exp_add,exp_log (by positivity)] at he

lemma macro_capture (j : Fin r) (hj : K ≤ 2*b j) (hM : K ≤ a j+b j)
    (hmax : ∀ i, K ≤ 2*b i → a i+b i ≤ a j+b j) :
    theta (a j+b j : ℕ) ≤ theta ((↑(a j+b j : ℕ) : ℝ) - K / 2) + log (budget K a b) := by
  let M := a j + b j
  let z : ℝ := (M : ℝ) - K / 2
  have hd : primorial M ∣ primorial ⌊z⌋₊ * budget K a b := by
    apply prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
    intro p hp
    obtain ⟨hp0,pp⟩ := mem_filter.mp hp
    have hu : p ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hp0)
    by_cases hz : (p : ℝ) ≤ z
    · exact dvd_mul_of_dvd_left (pp.dvd_primorial_iff.mpr (Nat.le_floor hz)) _
    have hz' : 2 * M < 2 * p + K := by
      have hh : 2 * (M : ℝ) < 2 * p + K := by unfold z at hz; linarith
      exact_mod_cast hh
    change K ≤ M at hM
    have hm : K < 2*p := by omega
    have hh : ∀ i, b i ≤ p ∨ a i+b i < 2*p := by
      intro i
      by_cases hi : K ≤ 2*b i
      · have : a i+b i ≤ M := hmax i hi
        omega
      · omega
    have hmem : p ∈ Ioc (a j) (a j+b j) := by
      unfold M at hz' hu
      exact mem_Ioc.mpr ⟨by omega,hu⟩
    have h2 := captured pp hm hh (term_dvd a b hmem)
    exact dvd_mul_of_dvd_right h2 _
  have hp := primorial_pos ⌊z⌋₊
  have hb := budget_pos K a b
  have hh := log_le_log (show (0 : ℝ) < primorial M by exact_mod_cast primorial_pos M)
    (show (primorial M : ℝ) ≤ primorial ⌊z⌋₊ * (budget K a b : ℝ) by
      exact_mod_cast Nat.le_of_dvd (by positivity) hd)
  rw [log_mul (by positivity) (by positivity)] at hh
  rw [theta_eq_log_primorial,theta_eq_log_primorial,Nat.floor_natCast]
  exact hh

/-- The budget has to cover almost half the logarithm of the primorial.
The contribution from primes of low multiplicity is extracted separately. -/
theorem budget_lower {ε : ℝ} (hε : 0 < ε) (hk : 0 < K)
    (hp : PrimeWindow ε K) (hl : 3 * log K.lcmUpto ≤ 4 * (K : ℝ))
    (hb : ∀ j, b j ≤ K) (hi : ∃ i, b i = K) :
    (1/2-ε)*K < log (budget K a b) := by
  by_contra! h
  have hB : log (budget K a b) ≤ (K : ℝ) / 2 := by
    linarith [mul_pos hε (show (0 : ℝ) < K by positivity)]
  obtain ⟨i,hi⟩ := hi
  let S := univ.filter (fun j => K ≤ 2*b j)
  have hi' : i ∈ S := mem_filter.mpr ⟨mem_univ i,by omega⟩
  obtain ⟨j,hj,hM⟩ := exists_max_image S (fun j => a j+b j) ⟨i,hi'⟩
  have hmac : K ≤ 2*b j := (mem_filter.mp hj).2
  have he : K ≤ a j+b j := le_trans (by omega : K ≤ a i+b i) (hM i hi')
  have hupper := macro_bound j hk hmac hb hl hB
  have hθ := macro_capture j hmac he
    (fun q hq => hM q (mem_filter.mpr ⟨mem_univ _,hq⟩))
  exact (not_le_of_gt (hp _ he hupper)) (hθ.trans (add_le_add_right h _))

end HighBlocks
