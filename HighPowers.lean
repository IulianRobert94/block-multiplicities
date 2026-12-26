/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import SharpRadical

/-!
A uniform high-power theorem for Erdős problem 930.
We prove the stronger prime multiplicity assertion even for overlapping
intervals. The case r ≥ 2 and exponents between 2 and r is not decided.
-/
open Finset Filter Real
noncomputable section
namespace HighBlocks

/-- Only the largest length must exceed the (ineffective) threshold.
The other lengths need only be at least 256 times the number of blocks. -/
theorem long_blocks (r : ℕ) (hr : 0 < r) :
    ∃ T : ℕ, ∀ (a b : Fin r → ℕ), (∀ i, 256*r ≤ b i) → (∃ i, T ≤ b i) →
      ∃ p : ℕ, p.Prime ∧ p ∣ total a b ∧ (total a b).factorization p ≤ r := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (radical_linear r hr)
  refine ⟨T,?_⟩
  intro a b hd ht
  by_contra! h
  have hn : dense r (total a b) := h
  obtain ⟨u,hu⟩ := ht
  obtain ⟨i,_,hmax⟩ := exists_max_image univ b ⟨u,mem_univ _⟩
  have hb (j) : b j ≤ b i := hmax j (mem_univ j)
  have he := hT (b i) (hu.trans (hb u)) a b hd hb ⟨i,rfl⟩
  rw [dense_shortRad hn,Nat.cast_one,log_one] at he
  exact not_lt_of_ge (by positivity) he

lemma power_dense {r M w e : ℕ} (hm : 0 < M) (he : r < e) (hw : M = w^e) :
    dense r M := by
  intro p hp hd
  have hh := (hp.dvd_iff_one_le_factorization hm.ne').mp hd
  rw [hw,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hh ⊢
  exact he.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hh))

/-- Multiplicity formulation using arbitrary positive endpoints. -/
theorem long_intervals (r : ℕ) (hr : 0 < r) :
    ∃ k : ℕ, ∀ I₁ I₂ : Fin r → ℕ,
      (∀ i : Fin r, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      ∃ p : ℕ, p.Prime ∧ p ∣ (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m) ∧
        (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m).factorization p ≤ r := by
  obtain ⟨T,hT⟩ := long_blocks r hr
  refine ⟨max T (256*r),?_⟩
  intro I₁ I₂ hI
  let a := fun i => I₁ i - 1
  let b := fun i => I₂ i + 1 - I₁ i
  have hq : (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m) = total a b := by
    apply prod_congr rfl
    intro i _
    unfold block
    have := hI i
    apply prod_congr _ (fun _ _ => rfl)
    ext x; simp only [mem_Icc, mem_Ioc,a,b]; omega
  rw [hq]
  exact hT a b (fun i => by have := hI i; unfold b; omega)
    ⟨⟨0,hr⟩,by have := hI ⟨0,hr⟩; unfold b; omega⟩

/-- Direct high-exponent variant of the Formal Conjectures statement for #930.
No ordering hypothesis is needed. -/
theorem high_powers (r : ℕ) (hr : 0 < r) :
    ∃ k : ℕ, ∀ I₁ I₂ : Fin r → ℕ,
      (∀ i : Fin r, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      ∀ e : ℕ, r < e → ∀ w : ℕ, (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m) ≠ w^e := by
  obtain ⟨k,hk⟩ := long_intervals r hr
  refine ⟨k,?_⟩
  intro I₁ I₂ hI e he w hw
  obtain ⟨p,hp,hd,hv⟩ := hk I₁ I₂ hI
  have hm : 0 < (∏ i : Fin r, ∏ m ∈ Icc (I₁ i) (I₂ i), m) :=
    prod_pos fun i _ => prod_pos fun m h => (hI i).1.trans_le (mem_Icc.mp h).1
  exact not_lt_of_ge hv (power_dense hm he hw p hp hd)

/-- For pairs, all exponents other than 2 are excluded together. -/
theorem two_blocks :
    ∃ k : ℕ, ∀ I₁ I₂ : Fin 2 → ℕ,
      (∀ i : Fin 2, 0 < I₁ i ∧ I₁ i + k ≤ I₂ i + 1) →
      ∀ e : ℕ, 2 < e → ∀ w : ℕ, (∏ i : Fin 2, ∏ m ∈ Icc (I₁ i) (I₂ i), m) ≠ w^e :=
  high_powers 2 (by decide)

end HighBlocks
