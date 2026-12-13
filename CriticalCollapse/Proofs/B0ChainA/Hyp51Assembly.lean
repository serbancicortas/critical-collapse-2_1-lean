module

public import CriticalCollapse.Proofs.B0ChainA.HigherRows
public import CriticalCollapse.Proofs.B0ChainA.StationaryRows
public import CriticalCollapse.Proofs.B0ChainA.RadiusLimits

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 B0.Hyp51 Elem

/-- Graph node B0-HYP51 (BRANCH-ZERO L.284-294): assemble every H1-H13
row from the quantitative cone limits. The base weights, high mixed rows,
square-root removals, comparison thresholds and lapse derivative bound are
proved internally. One positive coefficient and one threshold are selected
before the initial cone and the fields. This is the quantitative assembly
helper; its source-row inputs are supplied by the full-contract producer. -/
theorem hyp51_assemble_rows (n : ℕ) (hn : 4 ≤ n) (Λ C : ℝ)
    (hΛ : Λ < 0) (hC : 0 < C) :
    ∃ U > 0, ∃ CH > 0, ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ω r φ →
      ConeInputs n Λ uIn r (fun p => Real.log (Ω p)) φ →
      (      let D := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
       let q := b0c n ^ 2
       let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
       let dU := partialU D
       let dV := partialV D
       ∀ u ∈ Ico uIn 0,
      C⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ C*|u| ∧
      C⁻¹*|u|^(b0c n^2) ≤ Ω (u,0) ∧ Ω (u,0) ≤ C*|u|^(b0c n^2) ∧
      |partialU D φ (u,0) - b0c n/(|u|)| ≤ C*|u|^(1-b0alpha n) ∧
      |partialU D (fun p => Real.log (Ω p)) (u,0)| ≤ C*|u|^(-1 : ℝ) ∧
      |r (u,0) - -u/2| ≤ C*|u|^(b0c n^2+2) ∧
      |partialU D r (u,0)+1/2| ≤ C*|u|^2 ∧
      |partialU D (partialU D r) (u,0)| ≤ C*|u| ∧
      |dV φ (u,0)| ≤ C * |u| ^ (q+1) ∧
      |dU (dV φ) (u,0)| ≤ C * |u| ^ q ∧
      |dV l (u,0)| ≤ C * |u| ^ (q+1) ∧
      |dV (dV r) (u,0)| ≤ C * |u| ^ (2*q+3) ∧
      |Real.sqrt (r (u,0)) * dV (dV φ) (u,0)| ≤ C * |u| ^ (2*q+5/2) ∧
      |dU (dV (dV φ)) (u,0)| ≤ C * |u| ^ (2*q+1) ∧
      |dU (dV l) (u,0)| ≤ C * |u| ^ q ∧
      |dV (dV l) (u,0)| ≤ C * |u| ^ (2*q+2) ∧
      |dU (dV (dV r)) (u,0)| ≤ C * |u| ^ (2*q+2) ∧
      |dV (dV (dV r)) (u,0)| ≤ C * |u| ^ (3*q+4) ∧
      |Real.sqrt (r (u,0)) * dV (dV (dV φ)) (u,0)| ≤ C * |u| ^ (3*q+7/2) ∧
      |dV (dV (dV l)) (u,0)| ≤ C * |u| ^ (3*q+3) ∧
      |dV (dV (dV (dV r))) (u,0)| ≤ C * |u| ^ (4*q+5) ∧
      |partialV D r (u,0) - kappaLN n (b0c n) Λ/2*|u|^(q+2)| ≤
        C*(|kappaLN n (b0c n) Λ/2*|u|^(q+2)| * |u|^(2-b0alpha n)) ∧
      |u|/2 ≤ r (u,0)) →
      (∀ u ∈ Ico uIn 0,
        b0c n/2 * |Real.log (-u)| ≤ |φ (u,0)| ∧
        |φ (u,0)| ≤ 3*b0c n/2 * |Real.log (-u)|) →
      let Dminus := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
      let c := b0c n
      let α := b0alpha n
      let lΩ : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
      (∀ u ∈ Set.Ico uIn 0,
          -- `phi on C0-` (L.1839)
          CH⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ CH * |Real.log (-u)| ∧
          CH⁻¹ * |u|⁻¹ ≤ |partialU Dminus φ (u, 0)| ∧
          |partialU Dminus φ (u, 0)| ≤ CH * |u|⁻¹ ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] φ) (u, 0)| ≤ CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus φ))) (u, 0)| ≤
              CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
          -- `r on C0-` (L.1840)
          |r (u, 0) - -u / 2| ≤ CH * |u| ^ (c ^ 2 + 2) ∧
          |partialU Dminus r (u, 0) + 1 / 2| ≤ CH * |u| ^ (c ^ 2 + 1) ∧
          |partialV Dminus r (u, 0) - (kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| ≤
            CH * (|(kappaLN n (b0c n) Λ) / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
          -- `der r on C0-` (L.1841)
          (∀ i : ℕ, i ≤ 3 + 1 →
            |((partialV Dminus)^[i] r) (u, 0)| ≤ CH * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
          |partialU Dminus r (u, 0)| ≤ CH ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
            |((partialV Dminus)^[i - 1] (partialU Dminus (partialV Dminus r))) (u, 0)| ≤
              CH * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          CH⁻¹ * |u| ^ (c ^ 2) ≤ Ω (u, 0) ∧ Ω (u, 0) ≤ CH * |u| ^ (c ^ 2) ∧
          |partialU Dminus Ω (u, 0)| ≤ CH * |u| ^ (c ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j] lΩ) (u, 0)| ≤ CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |((partialV Dminus)^[j - 1] (partialU Dminus (partialV Dminus lΩ))) (u, 0)| ≤
              CH * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) := by
  obtain ⟨C0,hC0,hBase⟩ := hyp51_baseBounds n hn Λ (kappaLN n (b0c n) Λ) C hC
  obtain ⟨K,hK,hHigh⟩ := hyp51_higherRows_from_limits n hn Λ (kappaLN n (b0c n) Λ) C hΛ hC
  obtain ⟨Ud,hUd,Cd,hCd,hDu⟩ := hyp51_du_comparison hn hC
  have hc := b0Par_c_pos n hn
  let CH := C+C0+K+Cd+2/b0c n+3*b0c n/2+C^2
  have hCC : C ≤ CH := by dsimp only [CH]; linarith [sq_nonneg C,show 0 < 2/b0c n by positivity,show 0 < 3*b0c n/2 by positivity]
  have hC0C : C0 ≤ CH := by dsimp only [CH]; linarith [sq_nonneg C,show 0 < 2/b0c n by positivity,show 0 < 3*b0c n/2 by positivity]
  have hKC : K ≤ CH := by dsimp only [CH]; linarith [sq_nonneg C,show 0 < 2/b0c n by positivity,show 0 < 3*b0c n/2 by positivity]
  have hCdC : Cd ≤ CH := by dsimp only [CH]; linarith [sq_nonneg C,show 0 < 2/b0c n by positivity,show 0 < 3*b0c n/2 by positivity]
  have h2c : 2/b0c n ≤ CH := by dsimp only [CH]; linarith [sq_nonneg C,show 0 < 3*b0c n/2 by positivity]
  have h3c : 3*b0c n/2 ≤ CH := by dsimp only [CH]; linarith [sq_nonneg C,show 0 < 2/b0c n by positivity]
  have hCsq : C*C ≤ CH := by dsimp only [CH]; nlinarith [show 0 < 2/b0c n by positivity,show 0 < 3*b0c n/2 by positivity]
  have hCH : 0 < CH := hC.trans_le hCC
  refine ⟨min 1 Ud,lt_min zero_lt_one hUd,CH,hCH,?_⟩
  intro uIn huIn hU Ω r φ hs hCone hrows hPhi
  have hU1 : |uIn| ≤ 1 := hU.trans (min_le_left _ _)
  have hUd' : |uIn| ≤ Ud := hU.trans (min_le_right _ _)
  let D := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
  let l : ℝ × ℝ → ℝ := fun p => Real.log (Ω p)
  have hlimits : ∀ u ∈ Ico uIn 0,
        |u|/2 ≤ r (u,0) ∧ r (u,0) ≤ C*|u| ∧
        |partialU D r (u,0)+1/2| ≤ C*|u|^2 ∧
        |partialV D r (u,0)-(kappaLN n (b0c n) Λ)/2*|u|^((b0c n^2)+2)| ≤ C*(|(kappaLN n (b0c n) Λ)/2*|u|^((b0c n^2)+2)| * |u|^(2-b0alpha n)) ∧
        |partialU D φ (u,0)-b0c n/(|u|)| ≤ C*|u|^(1-b0alpha n) ∧
        Ω (u,0) ≤ C*|u|^(b0c n^2) ∧
        |partialV D φ (u,0)| ≤ C*|u|^((b0c n^2)+1) ∧
        |partialU D (partialV D φ) (u,0)| ≤ C*|u|^(b0c n^2) ∧
        |partialV D l (u,0)| ≤ C*|u|^((b0c n^2)+1) ∧
        |partialV D (partialV D r) (u,0)| ≤ C*|u|^(2*(b0c n^2)+3) ∧
        |Real.sqrt (r (u,0))*partialV D (partialV D φ) (u,0)| ≤ C*|u|^(2*(b0c n^2)+5/2) ∧
        |partialU D (partialV D (partialV D φ)) (u,0)| ≤ C*|u|^(2*(b0c n^2)+1) ∧
        |partialV D (partialV D l) (u,0)| ≤ C*|u|^(2*(b0c n^2)+2) ∧
        |partialU D (partialV D (partialV D r)) (u,0)| ≤ C*|u|^(2*(b0c n^2)+2) ∧
        |partialV D (partialV D (partialV D r)) (u,0)| ≤ C*|u|^(3*(b0c n^2)+4) ∧
        |Real.sqrt (r (u,0))*partialV D (partialV D (partialV D φ)) (u,0)| ≤ C*|u|^(3*(b0c n^2)+7/2) ∧
        |partialV D (partialV D (partialV D l)) (u,0)| ≤ C*|u|^(3*(b0c n^2)+3) := by
    intro u hu
    obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,hrad,hLower⟩ := hrows u hu
    exact ⟨hLower,s2,s8,hrad,s5,s4,t1,t2,t3,t4,t5,t6,t8,t9,t10,t11,t12⟩
  have hb := hBase uIn huIn hU1 Ω r φ hs hlimits
  have hh := hHigh uIn huIn hU1 Ω r φ hs hCone hlimits
  dsimp only
  intro u hu
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,hrad,hLower⟩ := hrows u hu
  have hp := hb.pt hu
  obtain ⟨hiP,hiL2,hiL3,hiR3,hiR4⟩ := hh u hu
  obtain ⟨ecP,_,_,_,ecR,_,_⟩ := hyp51_canonical_mixed (by omega : 1 ≤ n) hΛ huIn hCone u hu
  have hu0 : 0 < |u| := abs_pos.mpr hu.2.ne
  have hu1 : |u| ≤ 1 := (by rw [abs_of_neg hu.2,abs_of_neg huIn]; linarith [hu.1] : |u| ≤ |uIn|).trans hU1
  have widen {A s x : ℝ} (hA : A ≤ CH) (hx : |x| ≤ A*|u|^s) : |x| ≤ CH*|u|^s :=
    hx.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hu0.le s))
  have wbase {s x : ℝ} (hx : WB C0 s u x) : |x| ≤ CH*|u|^s := widen hC0C hx
  have hdu := hDu uIn hUd' u hu (partialU D φ (u,0)) s5
  have lower {A x B : ℝ} (hA : 0 < A) (hAC : A ≤ CH) (hB : 0 ≤ B)
      (hx : A⁻¹*B ≤ x) : CH⁻¹*B ≤ x :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ hA hAC) hB).trans hx
  have hphiLo : CH⁻¹*|Real.log (-u)| ≤ |φ (u,0)| := by
    have hh' : (2/b0c n)⁻¹*|Real.log (-u)| ≤ |φ (u,0)| := by
      simpa only [inv_div,inv_inv,one_div] using (hPhi u hu).1
    exact lower (by positivity) h2c (abs_nonneg _) hh'
  have hpure : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |(partialV D)^[j] φ (u,0)| ≤ CH*|u|^((j : ℝ)*(b0c n^2+1)) := by
    intro j hj hj3
    interval_cases j
    · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn,Function.iterate_one,one_mul] using wbase hp.phiV
    · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn] using wbase hp.phiVV
    · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn] using wbase hp.phiVVV
  have hpmix : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |(partialV D)^[j-1] (partialU D (partialV D φ)) (u,0)| ≤
        CH*|u|^((j : ℝ)*(b0c n^2+1)-1) := by
    intro j hj hj3
    interval_cases j
    · simpa only [Function.iterate_zero_apply,Nat.reduceSub,Nat.cast_one,one_mul,add_sub_cancel_right] using widen hCC t2
    · have hh' := wbase hp.phiUVV
      rw [ecP] at hh'
      simpa only [Function.iterate_one,Nat.reduceSub,Nat.cast_ofNat] using hh'
    · exact widen hKC hiP
  have hrpure : ∀ i : ℕ, i ≤ 4 →
      |(partialV D)^[i] r (u,0)| ≤ CH*|u|^((i : ℝ)*(b0c n^2+1)+1) := by
    intro i hi
    interval_cases i
    · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn,Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add] using wbase hp.r
    · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn,add_comm,one_mul] using wbase hp.rV
    · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn,add_comm] using wbase hp.rVV
    · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn,add_comm] using wbase hp.rVVV
    · have he : 4*(b0c n^2+1)+1 = 4*b0c n^2+5 := by ring
      simpa only [he,Function.iterate_succ_apply',Function.iterate_zero_apply,Nat.cast_ofNat] using widen hCC t13
  have hrmix : ∀ i : ℕ, 1 ≤ i → i ≤ 4 →
      |(partialV D)^[i-1] (partialU D (partialV D r)) (u,0)| ≤
        CH*|u|^((i : ℝ)*(b0c n^2+1)) := by
    intro i hi hi4
    interval_cases i
    · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn,Function.iterate_one,Nat.reduceSub,Function.iterate_zero_apply,Nat.cast_one,one_mul] using wbase hp.rUV
    · have hh' := wbase hp.rUVV
      rw [ecR] at hh'
      simpa only [Function.iterate_one,Nat.reduceSub,Nat.cast_ofNat] using hh'
    · exact widen hKC hiR3
    · exact widen hKC hiR4
  have hlpure : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |(partialV D)^[j] l (u,0)| ≤ CH*|u|^((j : ℝ)*(b0c n^2+1)) := by
    intro j hj hj3
    interval_cases j
    · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn,Function.iterate_one,one_mul] using wbase hp.ellV
    · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn] using wbase hp.ellVV
    · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn] using wbase hp.ellVVV
  have hlmix : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |(partialV D)^[j-1] (partialU D (partialV D l)) (u,0)| ≤
        CH*|u|^((j : ℝ)*(b0c n^2+1)-1) := by
    intro j hj hj3
    interval_cases j
    · simpa only [Function.iterate_zero_apply,Nat.reduceSub,Nat.cast_one,one_mul,add_sub_cancel_right] using widen hCC t7
    · exact widen hKC hiL2
    · exact widen hKC hiL3
  have hruerr : |partialU D r (u,0)+1/2| ≤ CH*|u|^(b0c n^2+1) := by
    have hh' : |u|^(2 : ℝ) ≤ |u|^(b0c n^2+1) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith [(b0Par_c_sq_mem n hn).1.2])
    exact widen hCC (s8.trans (mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_two] using hh') hC.le))
  have hOmega : |partialU D Ω (u,0)| ≤ CH*|u|^(b0c n^2-1) := by
    have hmem : (u,0) ∈ D := Or.inr ⟨hu.1,hu.2,rfl⟩
    have hpos := hs.2.2.2.2.2.1 (u,0) hmem
    have hlog : DifferentiableWithinAt ℝ l D (u,0) :=
      ((hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).differentiableOn (by norm_num)) _ hmem
    have hd := (Real.hasDerivAt_exp (l (u,0))).comp_hasFDerivWithinAt (u,0) hlog.hasFDerivWithinAt
    have hexp : EqOn Ω (fun p => Real.exp (l p)) D := fun p hp => (Real.exp_log (hs.2.2.2.2.2.1 p hp)).symm
    have he : partialU D Ω (u,0) = Ω (u,0)*partialU D l (u,0) := by
      rw [DoubleNull.partialU_congr hexp hmem]
      change partialU D (Real.exp ∘ l) (u,0) = _
      rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hd (hs.2.1 _ hmem)]
      simp only [smul_apply,smul_eq_mul,show Real.exp (l (u,0)) = Ω (u,0) from Real.exp_log hpos]
      rfl
    have hOmB : WB C (b0c n^2) u (Ω (u,0)) := by
      simpa only [WB,abs_of_pos hpos] using s4
    have hL : WB C (-1) u (partialU D l (u,0)) := s6
    rw [he]
    exact widen hCsq (WB.mul hu.2.ne hOmB hL (by ring))
  refine ⟨hphiLo,?_,lower hCd hCdC (inv_nonneg.mpr hu0.le) hdu.1,?_,hpure,hpmix,
    widen hCC s7,hruerr,?_,hrpure,?_,hrmix,lower hC hCC (Real.rpow_nonneg hu0.le _) s3,
    s4.trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg hu0.le _)),hOmega,hlpure,hlmix⟩
  · exact (hPhi u hu).2.trans (mul_le_mul_of_nonneg_right h3c (abs_nonneg _))
  · exact hdu.2.trans (mul_le_mul_of_nonneg_right hCdC (inv_nonneg.mpr hu0.le))
  · exact hrad.trans (mul_le_mul_of_nonneg_right hCC (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hu0.le _)))
  · simpa only [Nat.cast_one,Nat.cast_ofNat,actualJetOn,WB,Real.rpow_zero,mul_one] using wbase hp.rU

end CriticalCollapse.B0ChainA
