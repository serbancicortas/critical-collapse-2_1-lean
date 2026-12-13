module

public import CriticalCollapse.Proofs.Ext244.ResidualWeights

@[expose] public section
namespace CriticalCollapse.Ext244

/-- Graph node P:renormalized-phi-lemma#residual-bound (source L2026–2039):
the literal seven contributions satisfy the source three-term bound.
Only characteristic scalar and log-radius bounds are used; auxiliary
logarithmic jets are arbitrary. In particular no LR1 or LR2 is assumed.
The coefficient is chosen before every exponent, point and jet value. -/
theorem renormalizedPhiLemma_explicitResidualBound
    (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (i : ℕ), i < k → ∀ (x V w : ℝ),
      0 < x → x ≤ 1 → 0 ≤ V → V ≤ 1 → 0 < w →
      ∀ (P Q U L UA VA : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → n ≤ k → |P n| ≤ C*x^((n:ℝ)*w)) →
      (∀ n ≤ k, |Q n| ≤ C*x^((n:ℝ)*w-1)) →
      (∀ n ≤ k-1, |U n| ≤ C*x^((n:ℝ)*w-1)) →
      (∀ n : ℕ, 1 ≤ n → n ≤ k → |L n| ≤ C*x^((n:ℝ)*w)) →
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
      )| ≤ K*(V*x^(((i:ℝ)+2)*w-1) +
        (∑ l ∈ Finset.range (i+1), x^(((i-l:ℕ):ℝ)*w-1)*|L (l+1)-VA (l+1)|) +
        ∑ l ∈ Finset.range (i+1), x^(((i+1-l:ℕ):ℝ)*w)*|U l-UA l|) := by
  let b : ℝ := 2^(2*k)
  let K : ℝ := 56*((k+1:ℕ):ℝ)^2*b*C^2
  have hb : 1 ≤ b := by dsimp [b]; exact one_le_pow₀ (by norm_num)
  have hC0 : 0 < C := by linarith
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro i hi x V w hx hx1 hV hV1 hw P Q U L UA VA hP hQ hU hL
  let D := fun l => L (l+1)-VA (l+1)
  let E := fun l => U l-UA l
  let e := ((i:ℝ)+2)*w-1
  let T := V*x^e +
    (∑ l ∈ Finset.range (i+1), x^(((i-l:ℕ):ℝ)*w-1)*|D l|) +
    ∑ l ∈ Finset.range (i+1), x^(((i+1-l:ℕ):ℝ)*w)*|E l|
  let W := fun j => V^j/(j.factorial:ℝ)
  let M := 8*b*C^2*T
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbase : V*x^e ≤ T := by
    have hD : 0 ≤ ∑ l ∈ Finset.range (i+1), x^(((i-l:ℕ):ℝ)*w-1)*|D l| := by positivity
    have hE : 0 ≤ ∑ l ∈ Finset.range (i+1), x^(((i+1-l:ℕ):ℝ)*w)*|E l| := by positivity
    dsimp only [T]
    linarith
  have hD (l : ℕ) (hl : l ≤ i) : x^(((i-l:ℕ):ℝ)*w-1)*|D l| ≤ T :=
    residual_difference_summand D E hx.le hV hl
  have hE (l : ℕ) (hl : l ≤ i) : x^(((i+1-l:ℕ):ℝ)*w)*|E l| ≤ T :=
    residual_mixed_summand D E hx.le hV hl
  have hW (j : ℕ) : |W j| ≤ 1 ∧ (1 ≤ j → |W j| ≤ V) :=
    p52gFb_taylor_weight hV hV1 j
  have hQD (j l : ℕ) (hl : l ≤ i) (hql : i+j-l ≤ k) :
      |W j*Q (i+j-l)*D l| ≤ C*T := by
    have hq : |Q (i+j-l)| ≤ C*x^(((i-l:ℕ):ℝ)*w-1) :=
      (hQ _ hql).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by
          simp only [Nat.cast_sub (by omega : l ≤ i+j),Nat.cast_sub hl,Nat.cast_add]
          nlinarith [mul_nonneg (Nat.cast_nonneg j) hw.le])) hC0.le)
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*(C*x^(((i-l:ℕ):ℝ)*w-1))*|D l| := by gcongr; exact (hW j).1
      _ ≤ C*T := by nlinarith [hD l hl]
  have hPE (j l : ℕ) (hl : l ≤ i) (hpl : i+j+1-l ≤ k) :
      |W j*P (i+j+1-l)*E l| ≤ C*T := by
    have hp : |P (i+j+1-l)| ≤ C*x^(((i+1-l:ℕ):ℝ)*w) :=
      (hP _ (by omega) hpl).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by
          simp only [Nat.cast_sub (by omega : l ≤ i+j+1),Nat.cast_sub (by omega : l ≤ i+1),Nat.cast_add,Nat.cast_one]
          nlinarith [mul_nonneg (Nat.cast_nonneg j) hw.le])) hC0.le)
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*(C*x^(((i+1-l:ℕ):ℝ)*w))*|E l| := by gcongr; exact (hW j).1
      _ ≤ C*T := by nlinarith [hE l hl]
  have hbackQ (j l : ℕ) (hj : 1 ≤ j) (hl : l ≤ i+j)
      (hql : i+j-l ≤ k) (hll : l+1 ≤ k) :
      |W j*(Q (i+j-l)*L (l+1))| ≤ C^2*T := by
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hp := p52gFb_jet_product hx hx1 hC0.le hC0.le (hQ _ hql)
      (hL _ (by omega) hll) (E := e) (by
        dsimp [e]
        simp only [Nat.cast_sub hl,Nat.cast_add,Nat.cast_one]
        nlinarith [mul_nonneg (sub_nonneg.mpr hj1) hw.le])
    rw [abs_mul]
    calc
      _ ≤ V*(C*C*x^e) := mul_le_mul ((hW j).2 hj) hp (abs_nonneg _) hV
      _ ≤ C^2*T := by nlinarith [mul_le_mul_of_nonneg_left hbase (sq_nonneg C)]
  have hbackP (j l : ℕ) (hj : 1 ≤ j) (hl : l ≤ i+j)
      (hpl : i+j+1-l ≤ k) (hll : l ≤ k-1) :
      |W j*(P (i+j+1-l)*U l)| ≤ C^2*T := by
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hp := p52gFb_jet_product hx hx1 hC0.le hC0.le
      (hP _ (by omega) hpl) (hU _ hll) (E := e) (by
        dsimp [e]
        simp only [Nat.cast_sub (by omega : l ≤ i+j+1),Nat.cast_add,Nat.cast_one]
        nlinarith [mul_nonneg (sub_nonneg.mpr hj1) hw.le])
    rw [abs_mul]
    calc
      _ ≤ V*(C*C*x^e) := mul_le_mul ((hW j).2 hj) hp (abs_nonneg _) hV
      _ ≤ C^2*T := by nlinarith [mul_le_mul_of_nonneg_left hbase (sq_nonneg C)]
  have hauxQ (j l : ℕ) (hj : 1 ≤ j) (hl : l ≤ i)
      (hql : i+j-l ≤ k) (hll : l+1 ≤ k) :
      |W j*Q (i+j-l)*VA (l+1)| ≤ 2*C^2*T := by
    have he : W j*Q (i+j-l)*VA (l+1) =
      W j*(Q (i+j-l)*L (l+1))-W j*Q (i+j-l)*D l := by dsimp [D]; ring
    rw [he]
    have h1 := hbackQ j l hj (by omega) hql hll
    have h2 := hQD j l hl hql
    have hc : C*T ≤ C^2*T := by nlinarith [mul_nonneg hT (show 0 ≤ C*(C-1) by positivity)]
    exact (abs_sub _ _).trans (by linarith)
  have hauxP (j l : ℕ) (hj : 1 ≤ j) (hl : l ≤ i)
      (hpl : i+j+1-l ≤ k) (hll : l ≤ k-1) :
      |W j*P (i+j+1-l)*UA l| ≤ 2*C^2*T := by
    have he : W j*P (i+j+1-l)*UA l =
      W j*(P (i+j+1-l)*U l)-W j*P (i+j+1-l)*E l := by dsimp [E]; ring
    rw [he]
    have h1 := hbackP j l hj (by omega) hpl hll
    have h2 := hPE j l hl hpl
    have hc : C*T ≤ C^2*T := by nlinarith [mul_nonneg hT (show 0 ≤ C*(C-1) by positivity)]
    exact (abs_sub _ _).trans (by linarith)
  have hchoose (n l : ℕ) (hn : n ≤ 2*k) : |(n.choose l:ℝ)| ≤ 2*b :=
    (p52gFb_binomial hn l).trans (by dsimp [b]; linarith)
  have hcoef (c z : ℝ) (hc : |c| ≤ 2*b) (hz : |z| ≤ 4*C^2*T) : |c*z| ≤ M := by
    rw [abs_mul]
    exact (mul_le_mul hc hz (abs_nonneg _) (by positivity)).trans_eq (by dsimp [M]; ring)
  have hCT : C*T ≤ 4*C^2*T := by nlinarith [mul_nonneg hT (show 0 ≤ C*(C-1) by positivity)]
  have hcardRange (n : ℕ) (_hn : n ≤ k+1) : (Finset.range n).card ≤ k+1 := by simpa
  have hcardIcc (a b : ℕ) (hb : b ≤ k) : (Finset.Icc a b).card ≤ k+1 := by
    apply (Finset.card_le_card (show Finset.Icc a b ⊆ Finset.range (k+1) from ?_)).trans (by simp)
    intro j hj
    exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
  have h1 : |∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
      ((i+j).choose l:ℝ)*(V^j/(j.factorial:ℝ))*Q (i+j-l)*(L (l+1)-VA (l+1))| ≤
      ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardRange _ (by omega))
      (fun j _ => hcardRange _ (by omega))
    intro j hj l hl
    have hjn := Finset.mem_range.mp hj
    have hln : l ≤ i := by simpa using Finset.mem_range.mp hl
    simpa only [W,D,mul_assoc] using hcoef _ _ (hchoose (i+j) l (by omega)) ((hQD j l hln (by omega)).trans hCT)
  have h2 : |∑ j ∈ Finset.range (k-i), ∑ l ∈ Finset.range (i+1),
      ((i+j).choose l:ℝ)*(V^j/(j.factorial:ℝ))*P (i+j+1-l)*(U l-UA l)| ≤
      ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardRange _ (by omega))
      (fun j _ => hcardRange _ (by omega))
    intro j hj l hl
    have hjn := Finset.mem_range.mp hj
    have hln : l ≤ i := by simpa using Finset.mem_range.mp hl
    simpa only [W,E,mul_assoc] using hcoef _ _ (hchoose (i+j) l (by omega)) ((hPE j l hln (by omega)).trans hCT)
  have h3 : |∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc (i+1) (i+j),
      ((i+j).choose l:ℝ)*(V^j/(j.factorial:ℝ))*
        (Q (i+j-l)*L (l+1)+P (i+j+1-l)*U l)| ≤ ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardIcc _ _ (by omega))
      (fun j hj => hcardIcc _ _ (by have := Finset.mem_Icc.mp hj; omega))
    intro j hj l hl
    obtain ⟨hj0,hjk⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hl0,hlj⟩ := Finset.mem_Icc.mp hl
    have hq := hbackQ j l hj0 hlj (by omega) (by omega)
    have hp := hbackP j l hj0 hlj (by omega) (by omega)
    have hh : |W j*(Q (i+j-l)*L (l+1)+P (i+j+1-l)*U l)| ≤ 4*C^2*T := by
      rw [mul_add]
      exact (abs_add_le _ _).trans (by linarith [mul_nonneg (sq_nonneg C) hT])
    simpa only [W,mul_assoc] using hcoef _ _ (hchoose (i+j) l (by omega)) hh
  have h4 : |(V^(k-i)/((k-i).factorial:ℝ))*Q k*VA 1| ≤ ((k+1:ℕ):ℝ)^2*M := by
    have ha := hauxQ (k-i) 0 (by omega) (by omega) (by omega) (by omega)
    have hh : |W (k-i)*Q k*VA 1| ≤ 4*C^2*T := by
      simpa only [Nat.add_sub_cancel' (show i ≤ k by omega),Nat.sub_zero,Nat.zero_add] using
        ha.trans (by nlinarith [mul_nonneg (sq_nonneg C) hT])
    have hm : |W (k-i)*Q k*VA 1| ≤ M := by
      simpa only [one_mul] using hcoef 1 _ (by norm_num; linarith) hh
    have hn : (1:ℝ) ≤ ((k+1:ℕ):ℝ)^2 := by
      have hn : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ k+1 by omega)
      nlinarith
    exact hm.trans (by nlinarith)
  have h5 : |∑ j ∈ Finset.Icc (k-i) k, ∑ l ∈ Finset.Icc (max 1 (i+j-k)) i,
      (i.choose l:ℝ)*(V^j/(j.factorial:ℝ))*Q (i+j-l)*VA (l+1)| ≤
      ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardIcc _ _ le_rfl)
      (fun j _ => hcardIcc _ _ (by omega))
    intro j hj l hl
    obtain ⟨hj0,hjk⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hl0,hli⟩ := Finset.mem_Icc.mp hl
    have hh := hauxQ j l (by omega) hli (by omega) (by omega)
    simpa only [W,mul_assoc] using hcoef _ _ (hchoose i l (by omega))
      (hh.trans (by nlinarith [mul_nonneg (sq_nonneg C) hT]))
  have h6 : |∑ j ∈ Finset.Icc (k-i) (k-1), ∑ l ∈ Finset.Icc (i+j+1-k) i,
      (i.choose l:ℝ)*(V^j/(j.factorial:ℝ))*P (i+j+1-l)*UA l| ≤
      ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardIcc _ _ (by omega))
      (fun j _ => hcardIcc _ _ (by omega))
    intro j hj l hl
    obtain ⟨hj0,hjk⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hl0,hli⟩ := Finset.mem_Icc.mp hl
    have hh := hauxP j l (by omega) hli (by omega) (by omega)
    simpa only [W,mul_assoc] using hcoef _ _ (hchoose i l (by omega))
      (hh.trans (by nlinarith [mul_nonneg (sq_nonneg C) hT]))
  have h7 : |∑ j ∈ Finset.Icc 1 (k-i-1), ∑ l ∈ Finset.Icc 1 i,
      (V^j/(j.factorial:ℝ))*(((i+j).choose l:ℝ)-(i.choose l:ℝ))*
        (Q (i+j-l)*VA (l+1)+P (i+j+1-l)*UA l)| ≤ ((k+1:ℕ):ℝ)^2*M := by
    apply p52gFb_double_sum _ _ _ hM (hcardIcc _ _ (by omega))
      (fun j _ => hcardIcc _ _ (by omega))
    intro j hj l hl
    obtain ⟨hj0,hjk⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hl0,hli⟩ := Finset.mem_Icc.mp hl
    have hq := hauxQ j l hj0 hli (by omega) (by omega)
    have hp := hauxP j l hj0 hli (by omega) (by omega)
    have hh : |W j*(Q (i+j-l)*VA (l+1)+P (i+j+1-l)*UA l)| ≤ 4*C^2*T := by
      rw [mul_add]
      simpa only [mul_assoc] using (abs_add_le (W j*Q (i+j-l)*VA (l+1)) (W j*P (i+j+1-l)*UA l)).trans
        (by linarith : _ ≤ 4*C^2*T)
    have hc : |((i+j).choose l:ℝ)-(i.choose l:ℝ)| ≤ 2*b := by
      have hb1 := p52gFb_binomial (k := k) (n := i+j) (by omega) l
      have hb2 := p52gFb_binomial (k := k) (n := i) (by omega) l
      exact (abs_sub _ _).trans (by dsimp [b]; linarith)
    simpa only [W,mul_assoc,mul_left_comm,mul_comm] using hcoef _ _ hc hh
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
    _ = _ := by dsimp [K,M,T,e,D,E]; ring

end CriticalCollapse.Ext244
