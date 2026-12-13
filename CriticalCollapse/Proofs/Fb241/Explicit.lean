module

public import CriticalCollapse.Proofs.Fb241.Estimates

@[expose] public section
namespace CriticalCollapse.Fb241

/-- Graph node P52G-FB (P52-GAPS L90–99; source L2026–2031):
term-by-term estimate of the literal seven forcing contributions. P,Q are
background scalar and mixed scalar jets, U,L are background log-radius
jets, and UA,VA their auxiliary counterparts. The hypotheses are the
source characteristic scalar bounds and the literal LR1–LR2 conclusions.
The coefficient precedes every point, exponent, and jet value. -/
theorem p52gFb_explicit_sum_of_inputs
    (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (i : ℕ), i < k → ∀ (x V w δ : ℝ),
      0 < x → x ≤ 1 → 0 ≤ V → V ≤ 1 → 0 < w → δ ≤ w →
      ∀ (P Q U L UA VA : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → n ≤ k → |P n| ≤ C*x^((n:ℝ)*w)) →
      (∀ n ≤ k, |Q n| ≤ C*x^((n:ℝ)*w-1)) →
      (∀ n ≤ k-1, |U n| ≤ C*x^((n:ℝ)*w-1)) →
      (∀ n : ℕ, 1 ≤ n → n ≤ k → |L n| ≤ C*x^((n:ℝ)*w)) →
      (∀ n ≤ k-1, |UA n| ≤ C*x^((n:ℝ)*w-1)) →
      (∀ n : ℕ, 1 ≤ n → n ≤ k → |VA n| ≤ C*x^((n:ℝ)*w)) →
      (∀ n : ℕ, 1 ≤ n → n ≤ k → |L n-VA n| ≤ C*V*x^((n:ℝ)*w+δ)) →
      (∀ n ≤ k-1, |U n-UA n| ≤ C*V*x^((n:ℝ)*w-1+δ)) →
      |(
      (∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
        ((i+j).choose l : ℝ) * (V^j/(j.factorial:ℝ)) * Q (i+j-l) * (L (l+1)-VA (l+1))) +
      (∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
        ((i+j).choose l : ℝ) * (V^j/(j.factorial:ℝ)) * P (i+j+1-l) * (U l-UA l)) +
      (∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc (i+1) (i+j),
        ((i+j).choose l : ℝ) * (V^j/(j.factorial:ℝ)) * (Q (i+j-l) * L (l+1) + P (i+j+1-l) * U l)) -
      (V^(k-i)/((k-i).factorial:ℝ)) * Q k * VA 1 -
      (∑ j ∈ Finset.Icc (k-i) k, ∑ l ∈ Finset.Icc (max 1 (i+j-k)) i,
        (i.choose l : ℝ) * (V^j/(j.factorial:ℝ)) * Q (i+j-l) * VA (l+1)) -
      (∑ j ∈ Finset.Icc (k-i) (k-1), ∑ l ∈ Finset.Icc (i+j+1-k) i,
        (i.choose l : ℝ) * (V^j/(j.factorial:ℝ)) * P (i+j+1-l) * UA l) +
      ∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc 1 i,
        (V^j/(j.factorial:ℝ)) * (((i+j).choose l : ℝ)-(i.choose l : ℝ)) *
          (Q (i+j-l) * VA (l+1) + P (i+j+1-l) * UA l)
      )| ≤ K*V*x^(((i:ℝ)+1)*w+δ-1) := by
  let b : ℝ := 2^(2*k)
  let K : ℝ := 28*((k+1:ℕ):ℝ)^2*b*C^2
  have hb : 1 ≤ b := by dsimp [b]; exact one_le_pow₀ (by norm_num)
  have hC0 : 0 < C := by linarith
  have hb0 : 0 < b := by linarith
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro i hi x V w δ hx hx1 hV hV1 hw hδ P Q U L UA VA hP hQ hU hL hUA hVA hD hE
  let e := ((i:ℝ)+1)*w+δ-1
  let T := V*x^e
  let M := 4*b*C^2*T
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpow : 0 ≤ x^e := by positivity
  have hchoose (n l : ℕ) (hn : n ≤ 2*k) : |(n.choose l:ℝ)| ≤ 2*b :=
    (p52gFb_binomial hn l).trans (by dsimp [b]; linarith)
  have hcoef (j : ℕ) (c z : ℝ) (hc : |c| ≤ 2*b)
      (hz : |z| ≤ 2*C^2*T) : |c*(V^j/(j.factorial:ℝ))*z| ≤ M := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (2*b)*1*(2*C^2*T) :=
        mul_le_mul (mul_le_mul hc (p52gFb_taylor_weight hV hV1 j).1
          (abs_nonneg _) (by positivity)) hz (abs_nonneg _) (by positivity)
      _ = M := by dsimp [M]; ring
  have hcoefV (j : ℕ) (hj : 1 ≤ j) (c z : ℝ) (hc : |c| ≤ 2*b)
      (hz : |z| ≤ 2*C^2*x^e) : |c*(V^j/(j.factorial:ℝ))*z| ≤ M := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (2*b)*V*(2*C^2*x^e) :=
        mul_le_mul (mul_le_mul hc ((p52gFb_taylor_weight hV hV1 j).2 hj)
          (abs_nonneg _) (by positivity)) hz (abs_nonneg _) (by positivity)
      _ = M := by dsimp [M,T]; ring
  have hQD (j l : ℕ) (hj : j < k-i) (hl : l ≤ i) :
      |Q (i+j-l)*(L (l+1)-VA (l+1))| ≤ 2*C^2*T := by
    have hln : l ≤ i+j := by omega
    have hp := p52gFb_jet_product hx hx1 hC0.le (mul_nonneg hC0.le hV)
      (hQ (i+j-l) (by omega)) (hD (l+1) (by omega) (by omega))
      (E := e) (by
        dsimp [e]
        simp only [Nat.cast_sub hln,Nat.cast_add,Nat.cast_one]
        nlinarith [mul_nonneg (Nat.cast_nonneg j) hw.le])
    calc
      _ ≤ C*(C*V)*x^e := hp
      _ ≤ 2*C^2*T := by dsimp [T]; nlinarith [mul_nonneg (sq_nonneg C) (mul_nonneg hV hpow)]
  have hPE (j l : ℕ) (hj : j < k-i) (hl : l ≤ i) :
      |P (i+j+1-l)*(U l-UA l)| ≤ 2*C^2*T := by
    have hln : l ≤ i+j+1 := by omega
    have hp := p52gFb_jet_product hx hx1 hC0.le (mul_nonneg hC0.le hV)
      (hP (i+j+1-l) (by omega) (by omega)) (hE l (by omega))
      (E := e) (by
        dsimp [e]
        simp only [Nat.cast_sub hln,Nat.cast_add,Nat.cast_one]
        nlinarith [mul_nonneg (Nat.cast_nonneg j) hw.le])
    calc
      _ ≤ C*(C*V)*x^e := hp
      _ ≤ 2*C^2*T := by dsimp [T]; nlinarith [mul_nonneg (sq_nonneg C) (mul_nonneg hV hpow)]
  have hpair (j l : ℕ) (hj : 1 ≤ j) (hl : l ≤ i+j)
      (hql : i+j-l ≤ k) (hpl : i+j+1-l ≤ k)
      (hll : l+1 ≤ k)
      (A B : ℕ → ℝ)
      (hA : |A l| ≤ C*x^((l:ℝ)*w-1))
      (hB : |B (l+1)| ≤ C*x^(((l+1:ℕ):ℝ)*w)) :
      |Q (i+j-l)*B (l+1)+P (i+j+1-l)*A l| ≤ 2*C^2*x^e := by
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hq := p52gFb_jet_product hx hx1 hC0.le hC0.le
      (hQ (i+j-l) hql) hB (E := e) (by
        dsimp [e]
        simp only [Nat.cast_sub hl,Nat.cast_add,Nat.cast_one]
        nlinarith [mul_nonneg (sub_nonneg.mpr hj1) hw.le])
    have hp := p52gFb_jet_product hx hx1 hC0.le hC0.le
      (hP (i+j+1-l) (by omega) hpl) hA (E := e) (by
        dsimp [e]
        simp only [Nat.cast_sub (by omega : l ≤ i+j+1),Nat.cast_add,Nat.cast_one]
        nlinarith [mul_nonneg (sub_nonneg.mpr hj1) hw.le])
    exact (abs_add_le _ _).trans (by nlinarith [hq,hp])
  have hcardRange (n : ℕ) (hn : n ≤ k+1) : (Finset.range n).card ≤ k+1 := by simpa
  have hcardIcc (a b : ℕ) (hb : b ≤ k) : (Finset.Icc a b).card ≤ k+1 := by
    apply (Finset.card_le_card (show Finset.Icc a b ⊆ Finset.range (k+1) from ?_)).trans
      (by simp)
    intro j hj
    exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
  have h1 : |∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
      ((i+j).choose l:ℝ)*(V^j/(j.factorial:ℝ))*Q (i+j-l)*(L (l+1)-VA (l+1))| ≤
      ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardRange _ (by omega))
      (fun j hj => hcardRange _ (by omega))
    intro j hj l hl
    have hjn := Finset.mem_range.mp hj
    have hln : l ≤ i := by simpa using Finset.mem_range.mp hl
    convert hcoef j _ _ (hchoose (i+j) l (by omega)) (hQD j l hjn hln) using 1; ring
  have h2 : |∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
      ((i+j).choose l:ℝ)*(V^j/(j.factorial:ℝ))*P (i+j+1-l)*(U l-UA l)| ≤
      ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardRange _ (by omega))
      (fun j hj => hcardRange _ (by omega))
    intro j hj l hl
    have hjn := Finset.mem_range.mp hj
    have hln : l ≤ i := by simpa using Finset.mem_range.mp hl
    convert hcoef j _ _ (hchoose (i+j) l (by omega)) (hPE j l hjn hln) using 1; ring
  have h3 : |∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc (i+1) (i+j),
      ((i+j).choose l:ℝ)*(V^j/(j.factorial:ℝ))*
        (Q (i+j-l)*L (l+1)+P (i+j+1-l)*U l)| ≤ ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardIcc _ _ (by omega))
      (fun j hj => hcardIcc _ _ (by have := Finset.mem_Icc.mp hj; omega))
    intro j hj l hl
    obtain ⟨hj0,hjk⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hl0,hlj⟩ := Finset.mem_Icc.mp hl
    exact hcoefV j hj0 _ _ (hchoose (i+j) l (by omega))
      (hpair j l hj0 hlj (by omega) (by omega) (by omega) U L
        (hU l (by omega)) (hL (l+1) (by omega) (by omega)))
  have h4 : |(V^(k-i)/((k-i).factorial:ℝ))*Q k*VA 1| ≤ ((k+1:ℕ):ℝ)^2*M := by
    have hp := p52gFb_jet_product hx hx1 hC0.le hC0.le (hQ k le_rfl)
      (hVA 1 (by omega) (by omega)) (E := e) (by
        dsimp [e]
        norm_num
        have hik : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
        nlinarith [mul_nonneg (sub_nonneg.mpr hik) hw.le])
    have h4a : |(V^(k-i)/((k-i).factorial:ℝ))*Q k*VA 1| ≤ M := by
      convert hcoefV (k-i) (by omega) 1 (Q k*VA 1)
        (by norm_num; linarith) (hp.trans (by nlinarith [mul_nonneg (sq_nonneg C) hpow])) using 1; ring
    exact h4a.trans (by
      have hn : (1:ℝ) ≤ ((k+1:ℕ):ℝ)^2 := by
        have hn : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ k+1 by omega)
        nlinarith
      nlinarith)
  have h5 : |∑ j ∈ Finset.Icc (k-i) k, ∑ l ∈ Finset.Icc (max 1 (i+j-k)) i,
      (i.choose l:ℝ)*(V^j/(j.factorial:ℝ))*Q (i+j-l)*VA (l+1)| ≤
      ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardIcc _ _ le_rfl)
      (fun j hj => hcardIcc _ _ (by omega))
    intro j hj l hl
    obtain ⟨hj0,hjk⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hl0,hli⟩ := Finset.mem_Icc.mp hl
    have hln : l ≤ i+j := by omega
    have hp := p52gFb_jet_product hx hx1 hC0.le hC0.le
      (hQ (i+j-l) (by omega)) (hVA (l+1) (by omega) (by omega)) (E := e) (by
        dsimp [e]
        simp only [Nat.cast_sub hln,Nat.cast_add,Nat.cast_one]
        have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr hj1) hw.le])
    convert hcoefV j (by omega) _ _ (hchoose i l (by omega))
      (hp.trans (by nlinarith [mul_nonneg (sq_nonneg C) hpow])) using 1; ring
  have h6 : |∑ j ∈ Finset.Icc (k-i) (k-1), ∑ l ∈ Finset.Icc (i+j+1-k) i,
      (i.choose l:ℝ)*(V^j/(j.factorial:ℝ))*P (i+j+1-l)*UA l| ≤
      ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardIcc _ _ (by omega))
      (fun j hj => hcardIcc _ _ (by omega))
    intro j hj l hl
    obtain ⟨hj0,hjk⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hl0,hli⟩ := Finset.mem_Icc.mp hl
    have hln : l ≤ i+j+1 := by omega
    have hp := p52gFb_jet_product hx hx1 hC0.le hC0.le
      (hP (i+j+1-l) (by omega) (by omega)) (hUA l (by omega)) (E := e) (by
        dsimp [e]
        simp only [Nat.cast_sub hln,Nat.cast_add,Nat.cast_one]
        have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr hj1) hw.le])
    convert hcoefV j (by omega) _ _ (hchoose i l (by omega))
      (hp.trans (by nlinarith [mul_nonneg (sq_nonneg C) hpow])) using 1; ring
  have h7 : |∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc 1 i,
      (V^j/(j.factorial:ℝ))*(((i+j).choose l:ℝ)-(i.choose l:ℝ))*
        (Q (i+j-l)*VA (l+1)+P (i+j+1-l)*UA l)| ≤ ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardIcc _ _ (by omega))
      (fun j hj => hcardIcc _ _ (by omega))
    intro j hj l hl
    obtain ⟨hj0,hjk⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hl0,hli⟩ := Finset.mem_Icc.mp hl
    have hb1 := p52gFb_binomial (k := k) (n := i+j) (by omega) l
    have hb2 := p52gFb_binomial (k := k) (n := i) (by omega) l
    have hc : |((i+j).choose l:ℝ)-(i.choose l:ℝ)| ≤ 2*b := by
      apply (abs_sub _ _).trans
      dsimp only [b]
      linarith
    convert hcoefV j hj0 _ _ hc
      (hpair j l hj0 (by omega) (by omega) (by omega) (by omega) UA VA
        (hUA l (by omega)) (hVA (l+1) (by omega) (by omega))) using 1; ring
  have htot := p52gFb_seven_terms
    (∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
      ((i+j).choose l:ℝ)*(V^j/(j.factorial:ℝ))*Q (i+j-l)*(L (l+1)-VA (l+1)))
    (∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
      ((i+j).choose l:ℝ)*(V^j/(j.factorial:ℝ))*P (i+j+1-l)*(U l-UA l))
    (∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc (i+1) (i+j),
      ((i+j).choose l:ℝ)*(V^j/(j.factorial:ℝ))*(Q (i+j-l)*L (l+1)+P (i+j+1-l)*U l))
    ((V^(k-i)/((k-i).factorial:ℝ))*Q k*VA 1)
    (∑ j ∈ Finset.Icc (k-i) k, ∑ l ∈ Finset.Icc (max 1 (i+j-k)) i,
      (i.choose l:ℝ)*(V^j/(j.factorial:ℝ))*Q (i+j-l)*VA (l+1))
    (∑ j ∈ Finset.Icc (k-i) (k-1), ∑ l ∈ Finset.Icc (i+j+1-k) i,
      (i.choose l:ℝ)*(V^j/(j.factorial:ℝ))*P (i+j+1-l)*UA l)
    (∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc 1 i,
      (V^j/(j.factorial:ℝ))*(((i+j).choose l:ℝ)-(i.choose l:ℝ))*
        (Q (i+j-l)*VA (l+1)+P (i+j+1-l)*UA l))
  calc
    _ ≤ 7*((k+1:ℕ):ℝ)^2*M := htot.trans (by linarith)
    _ = _ := by dsimp [K,M,T,e]; ring

end CriticalCollapse.Fb241
