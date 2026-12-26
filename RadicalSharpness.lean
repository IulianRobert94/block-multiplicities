/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and implementation tool.
-/
import SharpRadical

/-!
Sharpness of the leading constant 1/2, even for disjoint blocks.
Take r-1 consecutive blocks of length L followed by one of length K.
-/
open Finset Filter Real Chebyshev
noncomputable section
namespace HighBlocks

/-- All the counted primes lie in the range (K/2,M]. -/
lemma radical_upper {K M r : ℕ} {a b : Fin r → ℕ} (hm : K ≤ M)
    (hb : ∀ i, a i+b i ≤ M) :
    log (shortRad r K (total a b)) + theta ((K : ℝ)/2) ≤ theta M := by
  let S := (total a b).primeFactors.filter
    (fun p => K < 2*p ∧ (total a b).factorization p ≤ r)
  have he : S ⊆ (Ico (K/2+1) (M+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp0, hK, _⟩ := mem_filter.mp hp
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp0
    unfold total at hd
    obtain ⟨i,_,hi⟩ := (pp.prime.dvd_finsetProd_iff _).mp hd
    unfold block at hi
    obtain ⟨t,ht,ht'⟩ := (pp.prime.dvd_finsetProd_iff _).mp hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ht
    have hu' := (Nat.le_of_dvd (by omega : 0 < t) ht').trans (hu.trans (hb i))
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,pp⟩
  have hd : primorial (K/2) * shortRad r K (total a b) ∣ primorial M := by
    have ht := primorial_add (K/2) (M-K/2)
    rw [Nat.add_sub_of_le (by omega : K/2 ≤ M)] at ht
    rw [ht]
    exact mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ (fun i => i) he)
  have h := Nat.le_of_dvd (primorial_pos M) hd
  have hp := primorial_pos (K/2)
  have hq := shortRad_pos r K (total a b)
  have hh := log_le_log (show (0 : ℝ) < primorial (K/2) * (shortRad r K (total a b) : ℝ)
    by positivity) (show (primorial (K/2) : ℝ) * (shortRad r K (total a b) : ℝ)
      ≤ (primorial M : ℝ) by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity),add_comm] at hh
  rw [theta_eq_log_primorial,theta_eq_log_primorial,Nat.floor_div_ofNat,
    Nat.floor_natCast,Nat.floor_natCast]
  exact hh

lemma upper_pnt (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, theta (K+J : ℕ) <
      theta ((K : ℝ)/2) + (1/2+ε)*K := by
  let δ : ℝ := ε / 4
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (tendsto_theta_div_atTop.eventually
      ((lt_mem_nhds (show 1-δ < (1 : ℝ) by linarith)).and
       (gt_mem_nhds (show (1 : ℝ) < 1+δ by linarith))))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*T)),
    eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((1+δ)*J/δ))] with K hK hk hJ
  have h1 := (div_lt_iff₀ hp).mp hJ
  have hk' : (0 : ℝ) < K := by positivity
  have hu := (lt_div_iff₀ (show (0 : ℝ) < (K : ℝ)/2 by positivity)).mp
    (hT ((K : ℝ)/2) (by linarith)).1
  have hv := (div_lt_iff₀ (show (0 : ℝ) < (K : ℝ) + J by positivity)).mp
    (hT ((K : ℝ) + J) (by linarith [Nat.cast_nonneg (α := ℝ) J])).2
  rw [Nat.cast_add]
  unfold δ at h1 hu hv
  linarith only [hu,hv,h1,mul_pos hε hk']

/-- For every proposed minimum length L, every positive slack and all large
maxima K, even disjoint intervals permit that slack above K/2. -/
theorem sharp_even_disjoint (r : ℕ) (hr : 0 < r) (L : ℕ) (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∃ a b : Fin r → ℕ, (∀ i, 0 < b i ∧ L ≤ b i) ∧ (∀ i, b i ≤ K) ∧
      (∃ i, b i = K) ∧ (∀ i j, i < j → a i + b i ≤ a j) ∧
      log (shortRad r K (total a b)) < (1/2+ε)*K := by
  filter_upwards [upper_pnt (r*L) hε, eventually_ge_atTop L] with K hp hk
  let a := fun i : Fin r => i.val * L
  let b := fun i : Fin r => if i.val + 1 = r then K else L
  have hb (i : Fin r) : b i ≤ K := by unfold b; split_ifs <;> omega
  refine ⟨a,b,fun i => by unfold b; split_ifs <;> omega,hb,?_,?_,?_⟩
  · refine ⟨⟨r-1,by omega⟩,?_⟩
    exact ite_eq_left (show r-1 + 1 = r by omega)
  · intro i j hij
    have h : i.val + 1 ≤ j.val := Fin.lt_def.mp hij
    have hi : i.val + 1 ≠ r := by omega
    unfold a b
    rw [ite_eq_right hi,← Nat.succ_mul]
    exact Nat.mul_le_mul_right L h
  · have hm (i : Fin r) : a i+b i ≤ K+r*L := by
      have hh := Nat.mul_le_mul_right L i.isLt.le
      unfold a
      have := hb i
      omega
    have hu := radical_upper (Nat.le_add_right K _) hm
    linarith only [hp,hu]

end HighBlocks
