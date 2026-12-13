module

public import CriticalCollapse.Proofs.CondRR_F1_FA.Jets
public import CriticalCollapse.Proofs.CondRR_F1_FA.SuppliedBounds

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem NCData Rrx294 RrChainA RrChainB RrChainC EpsChainB
  DoubleNull GammaCe B0 B0x287

set_option autoImplicit false

/-- The three unrenormalized jet bounds on the initial cone hold on a
uniform admissible ε range using the RR-64-B estimates. -/
theorem rrF1FA_initialCone_of_skel (hB : Skel.RR_64_B)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200*(n:ℝ)^2) ∧ ∃ D > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo 0 (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := firstStripIndex c eps
      let I := regionIEps uIn t c Λ eps
      let S := firstStrip c Λ uIn eps
      let vEnd := epsilonSeam c Λ eps
      let Vend := firstStripPowerV c eps vEnd
      let seam := firstStripPowerV c eps t
      let T := (fun q : ℝ × ℝ => (q.1, negativePowerChart b q.2)) '' S
      let w := fun q : ℝ × ℝ => (q.1, negativePowerChart b⁻¹ q.2)
      ∀ (Ω r φ : ℝ × ℝ → ℝ) (source : NonCollapsingSolutionData t vEnd eps Λ),
        source.domainEps = I →
        EqOn Ω source.OmegaEpsSq I → EqOn r source.radiusEps I → EqOn φ source.phiEps I →
        IsDoubleNullSolution 2 Λ (I ∪ S) Ω r φ →
        IsDoubleNullSolution 3 Λ S Ω r φ →
        HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧
          φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        let R := r ∘ w
        let P := φ ∘ w
        let H := fun W => eps*(2-eps)*Real.log
          (2*partialV source.domain source.radius (t,outgoingPowerInverse m (max seam W)))
        ∀ z < seam, ContDiffOn ℝ 1 H (Icc z Vend) → MapsTo Prod.snd T (Icc z Vend) →
          ∀ q ∈ T, q.1 = uIn →
            let Y := |uIn|
            let V := |q.2|
            let UC := (V / (curveCoeffEps c Λ eps)^b)^(1/(2-alphaC d))
            let B := D*(1 + eps*Y^(-c^2-1))
            |partialV T (partialV T R) q| ≤
              B*(Y^(2*a+3) + Y^(a+2)*V^(m-1)*UC^(-(1/2):ℝ) + V^(2*m-2)) ∧
            |partialU T (partialV T (partialV T R)) q| ≤
              B*(Y^(2*a+2) + Y^(a+1)*V^(m-1)*UC^(-(1/2):ℝ)) ∧
            |Real.sqrt (R q)*partialV T (partialV T P) q| ≤
              B*(Y^(2*a+5/2) + V^(m-2)) := by
  obtain ⟨U,hU,hU₁,e,he,heN,lo,hlo,hi,hhi,C,hC,J₀,hJ₀,C₂,hC₂,hBounds⟩ :=
    rrF1FA_supplied_bounds hB hn hΛ
  let B := max hi (max (|Λ| * hi) C)
  have hB₀ : 0 ≤ B := hhi.le.trans (le_max_left ..)
  refine ⟨U,hU,e,he,heN,2*C₂+J₀*B,by positivity,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hBack hBackCenter eps heps c t d a b m I S vEnd Vend seam T w
    Ω r φ source hDom hΩ hr hφ hSol hStrip hCenter hData R P H z hz hH hMap q hq hqu Y V UC K
  obtain ⟨hPower,hCl,_,_,hm,hRows⟩ :=
    hBounds uIn hu V₀ hV₀ Ωb rb φb hBack hBackCenter eps heps Ω r φ source
      hDom hΩ hr hφ hSol hStrip hCenter hData z hz hH hMap
  let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
  let j := derivWithin H (Icc z Vend) q.2
  let Q := fun f => Real.exp (-H q.2)^2*(partialV T (partialV T f) q-j*partialV T f q)
  let W := V^(m-1)*UC^(-(1/2):ℝ)
  have hYread : |q.1| = Y := congrArg abs hqu
  have hRows := hRows q hq
  simp only [hYread] at hRows
  obtain ⟨_,_,hV,hV₁,_,hj,hrmin,hrmax,hrvmin,hrvmax,hlmin,hlmax,_,hphiv,hgR,hgM,hgP⟩ := hRows
  have hY : 0 < Y := abs_pos.mpr hu.2.ne
  have hr₀ : 0 ≤ R q := (by positivity : 0 ≤ Y/4).trans hrmin
  have hl₀ : 0 ≤ L q := (by positivity : 0 ≤ lo*Y^a).trans hlmin
  have hrv₀ : 0 ≤ partialV T R q := (by positivity : 0 ≤ lo*(Y^(a+2)+V^(2*m-1))).trans hrvmin
  have hfR : |partialV T R q| ≤ B*(Y^(a+2)+V^(2*m-1)) := by
    rw [abs_of_nonneg hrv₀]
    exact hrvmax.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have hfM : |Λ*L q*R q| ≤ B*Y^(a+1) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hl₀,abs_of_nonneg hr₀,Real.rpow_add hY,Real.rpow_one]
    calc
      _ ≤ |Λ| * (hi*Y^a)*Y :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlmax (abs_nonneg _)) hrmax hr₀ (by positivity)
      _ = (|Λ| * hi)*(Y^a*Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (by positivity)
  have hfP : |Real.sqrt (R q)*partialV T P q| ≤ B*(Y^(a+3/2)+V^(m-1)) := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hInv : Real.sqrt Y*Y^(-(1/2):ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hY]
      norm_num
    have hPow : Real.sqrt Y*Y^(a+1) = Y^(a+3/2) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hY]
      congr 1
      ring
    calc
      _ ≤ Real.sqrt Y*(C*(V^(m-1)*Y^(-(1/2):ℝ)+Y^(a+1))) :=
        mul_le_mul (Real.sqrt_le_sqrt hrmax) hphiv (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = C*(Y^(a+3/2)+V^(m-1)) := by linear_combination C*V^(m-1)*hInv+C*hPow
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (by positivity)
  obtain ⟨hJR,hJM,hJP⟩ := rrF1FA_restore_jets hPower hCl hq (H q.2) j
  have hJM' : 2*partialU T (partialV T (partialV T R)) q =
      2*(Real.exp (2*H q.2)*Q (partialU T R))+j*(Λ*L q*R q) := by
    change partialU T (partialV T (partialV T R)) q =
      Real.exp (2*H q.2)*Q (partialU T R)+j*(Λ*L q*R q/2) at hJM
    rw [hJM]
    ring
  have hCoeff : 0 ≤ (curveCoeffEps c Λ eps)^b :=
    Real.rpow_nonneg (rrP_curveCoefficient_pos hΛ).le _
  have hUC : 0 ≤ UC := Real.rpow_nonneg (div_nonneg hV.le hCoeff) _
  have hW : 0 ≤ W := mul_nonneg (Real.rpow_nonneg hV.le _) (Real.rpow_nonneg hUC _)
  have hMixedOrder : W*Y^(a+1) = Y^(a+1)*V^(m-1)*UC^(-(1/2):ℝ) := by
    dsimp only [W]
    ring
  have hGoodR : |Real.exp (2*H q.2)*Q R| ≤ (2*C₂)*(Y^(2*a+3)+Y^(a+2)*W+V^(2*m-2)) := by
    dsimp only [W]
    rw [← mul_assoc (Y^(a+2))]
    exact hgR.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₂]) (by positivity))
  have hGoodM : |2*(Real.exp (2*H q.2)*Q (partialU T R))| ≤
      (2*C₂)*(Y^(2*a+2)+W*Y^(a+1)) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),hMixedOrder,mul_assoc (2:ℝ) C₂]
    exact mul_le_mul_of_nonneg_left hgM (by norm_num)
  have hGoodP : |Real.exp (2*H q.2)*(Real.sqrt (R q)*Q P)| ≤ (2*C₂)*(Y^(2*a+5/2)+V^(m-2)) :=
    hgP.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₂]) (by positivity))
  have hu₁ : -1 ≤ uIn := by linarith only [hu.1,hU₁]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have heps16 : eps ≤ 1/16 :=
    (heps.2.le.trans ((min_le_left ..).trans heN)).trans
      (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have hPar := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have ha : a ≤ c^2 := (rrP_parameterShifts hPar.1 hPar.2 heps.1.le heps16).2.2.2.2.1
  obtain ⟨hR,hM,hP⟩ := RrChainE.rrF1FA_initialConeRatios hu.2 hu₁ (sq_nonneg d) ha
    hV.le hV₁ hm hW heps.1.le (by positivity) hJ₀.le hB₀
    hj hfR hfM hfP hJR hJM' hJP hGoodR hGoodM hGoodP
  refine ⟨?_,?_,hP⟩
  · rw [mul_assoc (Y^(a+2))]
    exact hR
  · change |partialU T (partialV T (partialV T R)) q| ≤ K*(Y^(2*a+2)+W*Y^(a+1)) at hM
    rwa [hMixedOrder] at hM

end CriticalCollapse.Cond
