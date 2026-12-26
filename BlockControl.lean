/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import BlockWeight

/-!
Comparison between the largest interval length and the weighted sum of
large endpoints. Absorb the aggregate powerful part in the left hand side.
-/
open Finset Filter Real Erdos367
noncomputable section
namespace HighBlocks

/-- Elementary binomial lower bound, with no numerical loss in the base. -/
lemma choose_growth {d M : ℕ} (hm : d ≤ M) :
    M^d ≤ d^d * M.choose d := by
  have aux (j : ℕ) (hj : j ≤ d) : M^j * d.choose j ≤ d^j * M.choose j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h' : M * (d-j) ≤ d * (M-j) := by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm M d]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right j hm) _
      apply le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
      rw [mul_assoc, Nat.choose_succ_right_eq, mul_assoc (d^_), Nat.choose_succ_right_eq]
      rw [pow_succ,pow_succ,mul_mul_mul_comm,mul_mul_mul_comm (d^j)]
      exact Nat.mul_le_mul (ih (by omega)) h'
  simpa only [Nat.choose_self,mul_one] using aux d le_rfl

variable {L N K s d r : ℕ} {a b : Fin r → ℕ}

lemma lcm_small : ∀ᶠ K : ℕ in atTop, 3 * log K.lcmUpto ≤ 4 * (K : ℝ) := by
  filter_upwards [Nat.tendsto_log_lcmUpto_div_atTop.eventually
    (gt_mem_nhds (show (1 : ℝ) < 4/3 by norm_num)), eventually_gt_atTop 0] with K hk h0
  have h := (div_lt_iff₀ (show (0 : ℝ) < K by positivity)).mp hk
  linarith

lemma lower (hd : 0 < d) (hk : d ≤ K) :
    d * log ((s+d : ℕ) : ℝ) ≤ d * log K + log ((s+d).choose d) := by
  have hp := Nat.choose_pos (show d ≤ s+d by omega)
  have hc : (s+d)^d ≤ K^d * (s+d).choose d :=
    (choose_growth (by omega : d ≤ s+d)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk d))
  have h : ((↑(s+d : ℕ) : ℝ)^d) ≤ (K : ℝ)^d * ((s+d).choose d : ℝ) := by
    exact_mod_cast hc
  have hh := log_le_log (by positivity) h
  have hK : 0 < K := hd.trans_le hk
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hh
  exact hh

lemma upper (j : Fin r) (hb : ∀ i, b i ≤ K) (hd : 0 < b j)
    (hl : 3 * log K.lcmUpto ≤ 4 * (K : ℝ)) :
    b j * log ((a j+b j : ℕ) : ℝ) ≤ b j * log K + 4 * K + log (budget K a b) := by
  have hp := Nat.lcmUpto_pos K
  have hq := budget_pos K a b
  have hc := Nat.choose_pos (show b j ≤ a j+b j by omega)
  have h : (((a j+b j).choose (b j) : ℕ) : ℝ) ≤ (K.lcmUpto : ℝ)^3 * (budget K a b : ℝ) := by
    exact_mod_cast (Nat.le_of_dvd (by positivity) (divides j hb hd))
  have hh := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [lower (s := a j) hd (hb j),hh,hl]

lemma far (j : Fin r) (hb : ∀ i, b i ≤ K) (hd : 0 < b j)
    (hl : 3 * log K.lcmUpto ≤ 4 * (K : ℝ))
    (hf : K^2 < 4*(a j+b j)) :
    b j * log ((a j+b j : ℕ) : ℝ) ≤ 10 * K + 2 * log (budget K a b) := by
  have hK : 0 < K := hd.trans_le (hb j)
  have hh := log_le_log (show (0 : ℝ) < (K : ℝ)^2 by positivity)
    (show (K : ℝ)^2 ≤ 4 * (↑(a j+b j : ℕ) : ℝ) by exact_mod_cast hf.le)
  rw [log_mul (by norm_num) (by positivity), log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have h4 : log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he : 2 * log K ≤ 2 + log (↑(a j+b j : ℕ) : ℝ) := by linarith
  have hb' : (b j : ℝ) ≤ K := by exact_mod_cast hb j
  linarith only [upper (a := a) j hb hd hl,hb',
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (b j))]

lemma start_far (hk : 8 ≤ K) (hN : N ≤ K) (hd : d ≤ K) (hf : K^2 < 4*(s+d)) :
    N ≤ s := by
  nlinarith [Nat.mul_le_mul_right K hk]


/-- Weighted upper bound for the product of powerful parts of high entries. -/
theorem aggregate (hL : 1 ≤ L) (hk : 8 ≤ K) (hN : N ≤ K)
    (hg : Good L N) (hb : ∀ i, b i ≤ K) (hd : ∀ i, L ≤ b i)
    (hl : 3 * log K.lcmUpto ≤ 4 * (K : ℝ)) :
    L * log (pool K a b) ≤ r * (60 * (K : ℝ) + 12 * log (budget K a b)) := by
  let T := 60 * (K : ℝ) + 12 * log (budget K a b)
  have hpos : 0 ≤ T := by
    have := log_nonneg (x := (budget K a b : ℝ)) (by exact_mod_cast budget_pos K a b)
    unfold T
    positivity
  have he : (L : ℝ) * log (pool K a b) ≤ ∑ _j : Fin r, T := by
    rw [price, mul_sum]
    apply sum_le_sum
    intro j _
    split_ifs with hf
    · have h0 := start_far hk hN (hb j) hf
      have h1 := cover_long hL hg h0 (hd j)
      have h2 := far j hb (hL.trans (hd j)) hl hf
      unfold T
      linarith only [h1,h2]
    · simpa only [mul_zero] using hpos
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,T] using he

end HighBlocks
