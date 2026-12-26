/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import Catalogue
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
Prime powers in a binomial coefficient and in a union of integer intervals.
An interval is (s,s+d] in the natural numbers. The proof does not require
the intervals to be disjoint.
-/

open Finset Erdos367
noncomputable section
namespace HighBlocks

/-- Product of d consecutive positive integers starting at s+1. -/
def block (s d : ℕ) : ℕ := ∏ t ∈ Ioc s (s+d), t

/-- Ordered blocks are taken with multiplicity. -/
def total {r : ℕ} (s d : Fin r → ℕ) : ℕ := ∏ j, block (s j) (d j)

/-- Every prime that occurs has multiplicity strictly larger than r. -/
def dense (r N : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ N → r < N.factorization p

/-- Aggregate powerful part on intervals above the quadratic cutoff. -/
def pool {r : ℕ} (K : ℕ) (s d : Fin r → ℕ) : ℕ :=
  ∏ j, if K^2 < 4*(s j+d j) then ∏ t ∈ Ioc (s j) (s j+d j), B 2 t else 1

/-- Radical supported only on primes above K/2 with multiplicity at most r. -/
def shortRad (r K n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with K < 2*p ∧ n.factorization p ≤ r, p

/-- Two contributions to the prime powers omitted by the small-prime bound. -/
def budget {r : ℕ} (K : ℕ) (s d : Fin r → ℕ) : ℕ :=
  pool K s d * shortRad r K (total s d)

variable {p s d r K : ℕ}

lemma block_pos (s d : ℕ) : 0 < block s d := by
  apply prod_pos
  intro t ht
  exact lt_of_le_of_lt (Nat.zero_le s) (mem_Ioc.mp ht).1

lemma total_pos (s d : Fin r → ℕ) : 0 < total s d :=
  prod_pos fun _j _ => block_pos _ _

lemma term_dvd (s d : Fin r → ℕ) {j : Fin r} {t : ℕ} (ht : t ∈ Ioc (s j) (s j+d j)) :
    t ∣ total s d :=
  dvd_trans (dvd_prod_of_mem (fun i : ℕ => i) ht)
    (dvd_prod_of_mem (fun i => block (s i) (d i)) (mem_univ j))

lemma pool_pos (K : ℕ) (s d : Fin r → ℕ) : 0 < pool K s d := by
  apply prod_pos
  intro j _
  split_ifs
  · exact prod_pos fun t _ => B_positive 2 t
  · exact zero_lt_one

lemma shortRad_pos (r K n : ℕ) : 0 < shortRad r K n :=
  prod_pos fun _p h => Nat.pos_of_mem_primeFactors (mem_filter.mp h).1

lemma budget_pos (K : ℕ) (s d : Fin r → ℕ) : 0 < budget K s d :=
  mul_pos (pool_pos _ _ _) (shortRad_pos _ _ _)

lemma dense_shortRad {N : ℕ} (h : dense r N) : shortRad r K N = 1 := by
  apply prod_eq_one
  intro p hp
  obtain ⟨hp0,_,hv⟩ := mem_filter.mp hp
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp0
  exact False.elim ((not_le_of_gt (h p pp hd)) hv)

/-- The highest carry in Kummer's formula supplies one multiple of the
entire p-primary component of the binomial coefficient. -/
theorem witness (hp : p.Prime) (hv : 0 < ((s+d).choose d).factorization p) :
    ∃ t ∈ Ioc s (s+d), p^(((s+d).choose d).factorization p) ∣ t := by
  let v := ((s+d).choose d).factorization p
  let S := (Ico 1 (Nat.log p (s+d)+1)).filter
    (fun i => p^i ≤ d % (p^i) + s % (p^i))
  have hs : v = S.card := Nat.factorization_choose' hp (lt_add_one _)
  have he : ∃ i ∈ S, v ≤ i := by
    by_contra! h
    have hh : S ⊆ Ico 1 v := by
      intro i hi
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hi).1).1, h i hi⟩
    have hc := card_le_card hh
    rw [Nat.card_Ico] at hc
    change 0 < v at hv
    omega
  obtain ⟨i, hi, hvi⟩ := he
  have hc : p^i ≤ d % (p^i) + s % (p^i) := (mem_filter.mp hi).2
  have hm := Nat.mod_add_div s (p^i)
  have hr := Nat.mod_lt s (pow_pos hp.pos i)
  have hd := Nat.mod_le d (p^i)
  refine ⟨p^i * (s / p^i + 1), mem_Ioc.mpr ?_, Nat.pow_dvd_of_le_of_pow_dvd hvi
    (dvd_mul_right _ _)⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma one_multiple (h : d ≤ p ∨ s+d < 2*p)
    {t u : ℕ} (ht : t ∈ Ioc s (s+d)) (hu : u ∈ Ioc s (s+d))
    (hpt : p ∣ t) (hpu : p ∣ u) : t = u := by
  rw [mem_Ioc] at ht hu
  have ht' := Nat.le_of_dvd (by omega : 0 < t) hpt
  have hu' := Nat.le_of_dvd (by omega : 0 < u) hpu
  rcases lt_trichotomy t u with htu|htu|htu
  · have := Nat.le_of_dvd (by omega : 0 < u-t) (Nat.dvd_sub hpu hpt)
    omega
  · exact htu
  · have := Nat.le_of_dvd (by omega : 0 < t-u) (Nat.dvd_sub hpt hpu)
    omega

lemma simple (hp : p.Prime) (h : d ≤ p ∨ s+d < 2*p)
    (hn : ∀ t ∈ Ioc s (s+d), ¬ p^2 ∣ t) : (block s d).factorization p ≤ 1 := by
  unfold block
  rw [Nat.factorization_prod_apply (by
    intro t ht
    exact (lt_of_le_of_lt (Nat.zero_le s) (mem_Ioc.mp ht).1).ne')]
  by_cases he : ∃ t ∈ Ioc s (s+d), p ∣ t
  · obtain ⟨t,ht,hd⟩ := he
    rw [sum_eq_single_of_mem t ht]
    · have ht0 := (lt_of_le_of_lt (Nat.zero_le s) (mem_Ioc.mp ht).1).ne'
      have h2 := hn t ht
      rw [hp.pow_dvd_iff_le_factorization ht0] at h2
      omega
    · intro u hu hne
      exact Nat.factorization_eq_zero_of_not_dvd fun hpu => hne (one_multiple h hu ht hpu hd)
  · rw [sum_eq_zero (fun t ht => Nat.factorization_eq_zero_of_not_dvd (fun hpt => he ⟨t,ht,hpt⟩))]
    exact zero_le_one

variable {a b : Fin r → ℕ}

/-- A prime represented at most once per block has a square multiple somewhere. -/
lemma double (hp : p.Prime) (h : ∀ j, b j ≤ p ∨ a j+b j < 2*p)
    (hv : r < (total a b).factorization p) :
    ∃ j, ∃ t ∈ Ioc (a j) (a j+b j), p^2 ∣ t := by
  by_contra! he
  unfold total at hv
  rw [Nat.factorization_prod_apply (fun j _ => (block_pos _ _).ne')] at hv
  have hle : (∑ j, (block (a j) (b j)).factorization p) ≤ ∑ _j : Fin r, 1 :=
    sum_le_sum fun j _ => simple hp (h j) (he j)
  simp at hle
  omega

lemma pool_term {j : Fin r} {t v : ℕ} (ht : t ∈ Ioc (a j) (a j+b j))
    (hf : K^2 < 4*(a j+b j)) (hv : 2 ≤ v) (hd : p^v ∣ t) (hp : p.Prime) :
    p^v ∣ pool K a b := by
  have he := (hp.pow_dvd_iff_le_factorization
    (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp ht).1).ne').mp hd
  have hs : p ∈ t.factorization.support.filter (fun q => 2 ≤ t.factorization q) :=
    mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega),by omega⟩
  have hd' : p^v ∣ B 2 t :=
    dvd_trans (Nat.pow_dvd_pow p he) (dvd_prod_of_mem (fun q => q^t.factorization q) hs)
  unfold pool
  refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_univ j))
  rw [ite_eq_left hf]
  exact dvd_trans hd' (dvd_prod_of_mem (B 2) ht)

lemma captured (hp : p.Prime) (hk : K < 2*p)
    (h : ∀ j, b j ≤ p ∨ a j+b j < 2*p)
    (hd : p ∣ total a b) :
    p ∣ budget K a b := by
  by_cases hv : (total a b).factorization p ≤ r
  · apply dvd_mul_of_dvd_right
    exact dvd_prod_of_mem (fun q => q) (mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,(total_pos _ _).ne'⟩,hk,hv⟩)
  obtain ⟨j,t,ht,hpt⟩ := double hp h (lt_of_not_ge hv)
  apply dvd_mul_of_dvd_left
  refine dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) (pool_term ht ?_ le_rfl hpt hp)
  have hm := mem_Ioc.mp ht
  have hh := Nat.le_of_dvd (by omega : 0 < t) hpt
  nlinarith [Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0)]

/-- A prime above K is captured whether the witness is simple or multiple. -/
lemma large_price (j : Fin r) (hp : p.Prime) (hk : K < p)
    (hb : ∀ i, b i ≤ K) :
    ((a j+b j).choose (b j)).factorization p ≤ (budget K a b).factorization p := by
  let v := ((a j+b j).choose (b j)).factorization p
  change v ≤ _
  by_cases hv : 0 < v
  · obtain ⟨t,ht,hd⟩ := witness hp hv
    apply (hp.pow_dvd_iff_le_factorization (budget_pos _ _ _).ne').mp
    by_cases h2 : 2 ≤ v
    · have hpt := Nat.pow_dvd_of_le_of_pow_dvd h2 hd
      refine dvd_mul_of_dvd_left (pool_term ht ?_ h2 hd hp) _
      have hm := mem_Ioc.mp ht
      have hh := Nat.le_of_dvd (by omega : 0 < t) hpt
      nlinarith [Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0)]
    · have he : p ∣ t := by
        simpa only [pow_one] using Nat.pow_dvd_of_le_of_pow_dvd (show 1 ≤ v by omega) hd
      rw [show v = 1 by omega, pow_one]
      exact captured hp (by omega) (fun i => Or.inl ((hb i).trans hk.le))
        (dvd_trans he (term_dvd a b ht))
  · omega

/-- Low prime powers are covered by three copies of lcm(1,...,K), except
for prime powers already included in the pool. -/
lemma small_price (j : Fin r) (hp : p.Prime) (hk : p ≤ K) (hb : 0 < b j) :
    ((a j+b j).choose (b j)).factorization p ≤
      3 * Nat.log p K + (budget K a b).factorization p := by
  let v := ((a j+b j).choose (b j)).factorization p
  have hl := Nat.log_pos hp.one_lt hk
  change v ≤ _
  by_cases hv : v ≤ 3 * Nat.log p K
  · omega
  have ht : K^2 < p^v := calc
    _ < (p^((Nat.log p K)+1))^2 :=
      Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self hp.one_lt K) (by decide)
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by omega)
  have he : p^v ≤ a j+b j := Nat.pow_factorization_choose_le (by omega)
  obtain ⟨t,ht',hd⟩ := witness hp (show 0 < v by omega)
  have hh := pool_term (K := K) ht' (by omega) (by omega : 2 ≤ v) hd hp
  have := (hp.pow_dvd_iff_le_factorization (budget_pos K a b).ne').mp
    (dvd_mul_of_dvd_left hh _)
  omega

theorem divides (j : Fin r) (hb : ∀ i, b i ≤ K) (hd : 0 < b j) :
    (a j+b j).choose (b j) ∣ K.lcmUpto^3 * budget K a b := by
  have hK := Nat.lcmUpto_pos K
  have hB := budget_pos K a b
  apply (Nat.factorization_prime_le_iff_dvd (Nat.choose_pos (by omega)).ne' (by positivity)).mp
  intro p hp
  rw [Nat.factorization_mul (by positivity) hB.ne',Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_lcmUpto K hp]
  by_cases hk : p ≤ K
  · exact small_price j hp hk hd
  · exact le_trans (large_price j hp (by omega) hb) (Nat.le_add_left _ _)

end HighBlocks
