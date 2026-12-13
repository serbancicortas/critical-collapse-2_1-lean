module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.OrderZeroGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 LocRi191 Elem Gt36 NCData Rrx294 Prio10

/-- Step 5, L.2741 and L.2744. The standing background and Step 4 rows
propagate the two native order-zero comparisons at a single incoming time.
The radius comparisons and mixed scalar slope are derived on the strip. -/
theorem regionIIEpsilonPart2_orderZeroPropagation {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    let c := b0c n
    let a := c^2
    ∃ U > 0, ∃ e > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ob rb fb,
      let D := b0P n uIn V₀
      IsDoubleNullSolution 3 Λ D Ob rb fb →
      HasCenterData (b0D uIn) (phiCenterLog c) (paperLapse n Ob) (rb ∘ toUV n) (fb ∘ toUV n) →
      ∀ ε ∈ Ioo (0:ℝ) (min e (eps1 uIn)), ∀ u ∈ Icc uIn (uEps ε),
      let x := |u|
      let V := epsilonVSeam n c Λ ε
      let W := tildeV ε a |uEps ε| (fun z => bondiGamma D Ob rb (uEps ε,z)) V
      W ≤ 0 → |W| ≤ 1 →
      ∀ (E : Set (ℝ × ℝ)) (O r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ E O r φ →
      (∀ z ∈ Icc W 0, (u,z) ∈ E ∩ closure (interior E)) →
      (|r (u,W)-x/2| ≤ L*x^((cEps c ε)^2+2)) →
      (|partialU E r (u,W)+1/2| ≤ L*x^2) →
      (∀ z ∈ Icc W 0,
        0 < partialV E r (u,z) ∧ partialV E r (u,z) ≤ A*(x^(a+2)+|z|^(2*(n:ℝ)-1)) ∧
        O (u,z) ≤ A*x^a ∧ |partialV E φ (u,z)| ≤ A*(x^(a+1)+|z|^((n:ℝ)-1)*x^(-(1/2):ℝ)) ∧
        |partialU E φ (u,z)| ≤ A*x^(-1:ℝ)) →
      ∀ η ≥ (0:ℝ), ∀ C : ℝ,
      |bondiGammabar E r (u,W)-bondiGammabar D rb (u,V)| ≤ C*ε*x^(2-η) →
      |partialU E φ (u,W)-(1-ε)*partialU D fb (u,V)| ≤ C*ε*x^(1-alphaC c-η) →
      ∀ z ∈ Icc V 0, ∀ w ∈ Icc W 0,
        |bondiGammabar E r (u,w)-bondiGammabar D rb (u,z)| ≤ (C+1)*ε*x^(2-η) ∧
        |partialU E φ (u,w)-(1-ε)*partialU D fb (u,z)| ≤ (C+1)*ε*x^(1-alphaC c-η) := by
  intro c a
  obtain ⟨UB,hUB,hUB1,eB,heB,he16,Cb,hCb,K,hK,bg⟩ := bd_standing_background_slopes_and_width hn hΛ
  let Kr := 4*K^(2*n)
  let Cr := 1+A*(1+Kr)
  let Gr := |Λ| * A*Cr
  let G := max (max 1 Cb) Gr
  let B := max (max G A) ((1+L)+Gr)
  have hK0 := zero_lt_one.trans_le hK
  have hGr : 0 ≤ Gr := by dsimp [Gr,Cr,Kr]; positivity
  have hG : 1 ≤ G := (le_max_left _ _).trans (le_max_left _ _)
  have hB : 1 ≤ B := hG.trans ((le_max_left _ _).trans (le_max_left _ _))
  let MG := (G*(1+1))*K
  let MN := (2*(B^2*4)*(1+1:ℝ)^(2*n))*(K+2*K^n+4*K^(2*n))
  have hMG : 1 ≤ MG := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hG (by norm_num)) hK
  have hMN : 1 ≤ MN := by
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_mul_of_one_le_of_one_le
      · have := one_le_pow₀ hB (n := 2); linarith
      · exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1+1)
    · have := pow_nonneg hK0.le n
      have := pow_nonneg hK0.le (2*n)
      linarith
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let eg := BdSmall2.epsBarSup (1/(2*(n:ℝ))) MG
  let en := BdSmall2.epsBarSup (1/(n:ℝ)) MN
  let U := min UB (1/(4*L))
  let e := min eB (min eg en)
  refine ⟨U,lt_min hUB (by positivity),e,lt_min heB (lt_min
    (BdSmall2.bdSmall_epsBarSup_bounds (by positivity) hMG).1
    (BdSmall2.bdSmall_epsBarSup_bounds (by positivity) hMN).1),?_⟩
  intro uIn hu V₀ hV Ob rb fb D hs hc ε hε u hu' x V W hW hW1 E O r φ he dom seamR seamU jets η hη C bar null z hz w hw
  have ht := uEps_neg hε.1
  have hu0 := hu'.2.trans_lt ht
  have hx : 0 < x := abs_pos.mpr hu0.ne
  have hxU : x ≤ U := by change |u| ≤ U; rw [abs_of_neg hu0]; linarith only [hu.1,hu'.1]
  have hx1 : x ≤ 1 := hxU.trans ((min_le_left _ _).trans hUB1)
  have hTime : |uEps ε| ≤ x := abs_le_abs_of_nonpos ht.le hu'.2
  have hcut : ε ≤ e := (hε.2.le.trans (min_le_left _ _))
  have heB' : ε ≤ eB := hcut.trans (min_le_left _ _)
  have hup : uIn ∈ Ico (-UB) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  obtain ⟨width,back⟩ := bg uIn hup V₀ hV hs hc ε hε.1 heB' (hε.2.trans_le (min_le_right _ _))
  change |V| ≤ _ ∧ |V|^n ≤ _ ∧ |V|^(2*n) ≤ _ ∧ |W| ≤ |V| at width
  have hpower : |W|^(2*n) ≤ Kr*x^(a+2) :=
    ((pow_le_pow_left₀ (abs_nonneg _) width.2.2.2 _).trans width.2.2.1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hTime (by positivity)) (by positivity))
  have hsmall : L*x ≤ 1/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*L)).mp (hxU.trans (min_le_right _ _))
    linarith only [h]
  have hRerr : |r (u,W)-x/2| ≤ x/4 := by
    have h := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show (2:ℝ) ≤ (cEps c ε)^2+2 by nlinarith only [sq_nonneg (cEps c ε)])
    rw [Real.rpow_two] at h
    linarith only [seamR.trans (mul_le_mul_of_nonneg_left h hL.le),mul_le_mul_of_nonneg_right hsmall hx.le]
  have hUr : |partialU E r (u,W)| ≤ 1+L := by
    have hx2 := pow_le_one₀ hx.le hx1 (n := 2)
    have h := abs_le.mp (seamU.trans (mul_le_of_le_one_right hL.le hx2))
    exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have h2n : 2*(n:ℝ)-1 = ((2*n-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hn' : (n:ℝ)-1 = ((n-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  have geo := regionIIEpsilonPart2_orderZeroGeometry (by omega : 1 ≤ n) he dom hA.le
    (sq_nonneg c) hx hx1 hW hW1 hpower
    ⟨by linarith only [(abs_le.mp hRerr).1],by linarith only [(abs_le.mp hRerr).2,hx.le],hUr⟩
    (fun y hy => ⟨(jets y hy).1,by simpa only [h2n,Real.rpow_natCast] using (jets y hy).2.1,(jets y hy).2.2.1⟩)
  have hGB : Cb ≤ G := (le_max_right _ _).trans (le_max_left _ _)
  have hAB : A ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hBB : Cb ≤ B := hGB.trans ((le_max_left _ _).trans (le_max_left _ _))
  have half : -(1/2:ℝ) = -1/2 := by ring
  have ha : a = 1-1/(2*(n:ℝ)) := b0Par_c_sq n hn
  have hb (y : ℝ) (hy : y ∈ Icc V z) := back u hu' y ⟨hy.1,hy.2.trans hz.2⟩
  have hsub (y : ℝ) (hy : y ∈ Icc W w) : y ∈ Icc W 0 := ⟨hy.1,hy.2.trans hw.2⟩
  have result := bd_pair_from_slice_bounds (C4 := C) hn hu0 hx1 hTime hz hw hε.1
    (heB'.trans (he16.trans (by norm_num))) hη hK hB hG hs (gtContU_solution_two he)
    (fun y hy => (hb y hy).1) (fun y hy => dom y (hsub y hy))
    (fun y hy => (geo y (hsub y hy)).1)
    (fun y hy => ⟨(geo y (hsub y hy)).2.2.1.trans (le_max_right _ _),
      (jets y (hsub y hy)).2.2.2.2.trans (mul_le_mul_of_nonneg_right hAB (by positivity))⟩)
    (fun y hy => by
      have J := jets y (hsub y hy)
      rw [abs_of_pos J.1,← ha]
      constructor
      · simpa only [h2n,Real.rpow_natCast] using (J.2.1.trans (mul_le_mul_of_nonneg_right hAB (by positivity)))
      · simpa only [hn',Real.rpow_natCast,half] using (J.2.2.2.1.trans (mul_le_mul_of_nonneg_right hAB (by positivity))))
    (fun y hy => by rw [← ha]; exact (hb y hy).2.2.trans (mul_le_mul_of_nonneg_right hBB (by positivity)))
    (fun y hy => by rw [← ha]; exact (hb y hy).2.1.trans (mul_le_mul_of_nonneg_right hGB (by positivity)))
    (fun y hy => by
      rw [← ha]
      exact (geo y (hsub y hy)).2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (by simpa only [alphaC,← ha] using null) bar width.1
    (by simpa only [← ha] using width.2.1) (by simpa only [← ha] using width.2.2.1) width.2.2.2
    (hcut.trans ((min_le_right _ _).trans (min_le_right _ _))) (hcut.trans ((min_le_right _ _).trans (min_le_left _ _)))
  exact ⟨result.2,by simpa only [alphaC,← ha] using result.1⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_orderZeroPropagation
