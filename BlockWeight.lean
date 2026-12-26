/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import BlockWitness

/-!
The product estimate on fixed short segments gives a weighted bound for
each longer interval, irrespective of how large its endpoint is.
-/
open Finset Filter Real Asymptotics Erdos367
noncomputable section
namespace HighBlocks

def weight (s d : ℕ) : ℝ := ∑ t ∈ Ioc s (s+d), log (B 2 t)

def Good (L N : ℕ) : Prop :=
  ∀ s : ℕ, N ≤ s → weight s L ≤ 3 * log ((s+1 : ℕ) : ℝ)

lemma nonneg (n : ℕ) : 0 ≤ log (B 2 n) := log_nonneg (by exact_mod_cast B_positive 2 n)

lemma weight_mono (s : ℕ) {d e : ℕ} (h : d ≤ e) : weight s d ≤ weight s e :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl (Nat.add_le_add_left h s))
    fun t _ _ => nonneg t

lemma weight_add (s d e : ℕ) : weight s d + weight (s+d) e = weight s (d+e) := by
  simp only [weight, ← add_assoc]
  exact sum_Ioc_consecutive _ (by omega) (by omega)

lemma good_exists {L : ℕ} (hL : 1 ≤ L) : ∃ N : ℕ, Good L N := by
  obtain ⟨e,he,h⟩ := erdos_367.parts.i L hL
  have he' := (isLittleO_one_iff ℝ).mp he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (he'.eventually (gt_mem_nhds zero_lt_one)))
  refine ⟨N,?_⟩
  intro s hs
  obtain ⟨h0,h1⟩ := hN (s+1) (by omega)
  have heq : Ico (s+1) (s+1+L) = Ioc s (s+L) := by
    ext x; simp only [mem_Ico,mem_Ioc]; omega
  rw [heq, Nat.cast_prod] at h0
  have hpos : ∀ t ∈ Ioc s (s+L), 0 < (B 2 t : ℝ) :=
    fun t _ => by exact_mod_cast B_positive 2 t
  have hh := log_le_log (prod_pos hpos) h0
  rw [log_prod (fun t ht => (hpos t ht).ne'), log_rpow (by positivity)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith)
    (log_nonneg (by exact_mod_cast (show 1 ≤ s+1 by omega))))

variable {L N s d K r : ℕ}

lemma cover (hL : 1 ≤ L) (hg : Good L N) (hs : N ≤ s) (hd : 0 < d) :
    (L : ℝ) * weight s d ≤ 3 * ((d : ℝ)+L) * log ((s+d : ℕ) : ℝ) := by
  induction d using Nat.strong_induction_on generalizing s with
  | ind d ih =>
    have hlog : 0 ≤ log ((s+d : ℕ) : ℝ) :=
      log_nonneg (by exact_mod_cast (show 1 ≤ s+d by omega))
    have h0 := (hg s hs).trans (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (show ((s+1 : ℕ) : ℝ) ≤ ((s+d : ℕ) : ℝ) by
        exact_mod_cast (show s+1 ≤ s+d by omega))) (by norm_num))
    by_cases h : d ≤ L
    · calc
        _ ≤ L * (3 * log ((s+d : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left ((weight_mono s h).trans h0) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hlog]
    · have h1 := ih (d-L) (by omega) (s := s+L) (by omega) (by omega)
      rw [show s+L+(d-L) = s+d by omega,Nat.cast_sub (by omega)] at h1
      have hw : weight s d = weight s L + weight (s+L) (d-L) := by
        rw [weight_add, Nat.add_sub_of_le (by omega)]
      rw [hw,mul_add]
      linarith only [h1, mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) L)]

lemma cover_long (hL : 1 ≤ L) (hg : Good L N) (hs : N ≤ s) (hd : L ≤ d) :
    (L : ℝ) * weight s d ≤ 6 * d * log ((s+d : ℕ) : ℝ) := by
  have hlog : 0 ≤ log ((s+d : ℕ) : ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ s+d by omega))
  apply (cover hL hg hs (hL.trans hd)).trans
  apply mul_le_mul_of_nonneg_right _ hlog
  linarith [show (L : ℝ) ≤ d by exact_mod_cast hd]

lemma price (s d : Fin r → ℕ) :
    log (pool K s d : ℝ) =
      ∑ j, if K^2 < 4*(s j+d j) then weight (s j) (d j) else 0 := by
  unfold pool
  rw [Nat.cast_prod,log_prod]
  · apply sum_congr rfl
    intro j _
    split_ifs
    · rw [Nat.cast_prod,log_prod]
      · rfl
      · intro t _
        exact_mod_cast (B_positive 2 t).ne'
    · simp
  · intro j _
    split_ifs
    · exact_mod_cast (prod_pos fun t _ => B_positive 2 t).ne'
    · simp

end HighBlocks
