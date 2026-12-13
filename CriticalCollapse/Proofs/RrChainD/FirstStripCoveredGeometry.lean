module

public import CriticalCollapse.Proofs.RrChainD.FirstStripCoveredRadiusImprovement
public import CriticalCollapse.Proofs.RrChainD.FirstStripCoveredLapseImprovement
public import CriticalCollapse.Proofs.RrChainC.FirstStripUniformCoefficients

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set NCData Elem RrChainC EpsChainB Riixi300

/-- RR-64-B1 (RR64B-CLOSE §3.3). On the same physical covered past,
the weak coefficients and scalar bulk bound give the preliminary radius
rows, relative A3 and A4, and both half-sized coefficient improvements. -/
theorem rr64b1_coveredGeometry_uniform
    (n : ℕ) (c Λ A B : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*(n:ℝ)))
    (hΛ : Λ < 0) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ U > 0, ∃ E > 0, ∃ L > 0, ∃ G > 0, ∃ Cγ > 0, ∃ Cr > 0,
      ∀ eps ∈ Ioo (0:ℝ) E, ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
        let t := uEps eps
        let d := cEps c eps
        let a := d^2
        let β := 2-alphaC d
        let Full := firstStrip c Λ uIn eps
        ∀ {T D : Set (ℝ × ℝ)}, T ⊆ Full → T ⊆ D →
        (∀ p ∈ T, regionIIBootXi d Λ uIn p.1 p.2 ⊆ T) →
        uIn < t → MapsTo Prod.fst D (Icc uIn t) →
        (∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ D) →
        let γ := Model2.renormLapse D Ω r
        IsDoubleNullSolution 2 Λ D Ω r φ →
        (∀ u ∈ Icc uIn t, let v := vCurve d Λ u
          |(Model2.renormDvPhi D r φ (u,v))^2 * partialV D r (u,v) -
            (a / |v|)| ≤ A*(|u|^β*|v|^(-1:ℝ)) ∧
          |r (u,v)-(v-u)/2| ≤ A*|u|^(3:ℕ) ∧
          |Real.log (γ (u,v)) -
            (Real.log 2 - 2 * a * Real.log (4 * Real.sqrt (v/u)))| ≤ A*|u|^β ∧
          |partialV D r (u,v)-1/2| ≤ A*|u|^β ∧
          |partialU D r (u,v)+1/2| ≤ A*|u|^(2:ℕ)) →
        (∀ p ∈ T,
          |γ p-gammaA d Λ p| ≤ |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
          |partialV D r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))) →
        (∀ p ∈ T, (∫ x in p.1..uCurve d Λ p.2, ∫ w in vCurve d Λ x..p.2,
          |partialU D φ (x,w)*partialV D φ (x,w)|) ≤ B*|p.1|^β) →
        ∀ p ∈ T,
          |p.1|/4 ≤ r p ∧ |r p-|p.1|/2| ≤ L*|p.1|^(a+2) ∧
          |partialU D r p+1/2| ≤ L*|p.1|^2 ∧ Ω p ≤ G*|p.1|^a*|p.2|^(-a) ∧
          |γ p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
          |γ p-gammaA d Λ p| ≤ (1/2)*|p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
          (∃ e : ℝ, |e| ≤ Cr*|p.1|^β ∧ partialV D r p = dvRA d Λ p*(1+e)) ∧
          |partialV D r p-dvRA d Λ p| ≤
            (1/2)*|p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a)) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith only [hn']
  have hc' : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := by rw [hc]; field_simp
  have hc₁ : c^2 < 1 := by rw [hc]; exact sub_lt_self _ (by positivity)
  obtain ⟨Uweak,hUweak,gl,hgl,gh,hgh,dl,hdl,dh,hdh,Hweak⟩ :=
    rr64b1_uniformWeakCoefficients hn hΛ
  let G := gh*dh
  have hG : 0 < G := mul_pos hgh hdh
  obtain ⟨L,hL,Hradius⟩ := rr64b1_coveredRadiusRows hn hc' hΛ hA.le hdh.le hG.le
  let M := max L gh
  have hM : 0 < M := hL.trans_le (le_max_left _ _)
  obtain ⟨Uγ,hUγ,Eγ,hEγ,Cγ,hCγ,Hγ⟩ :=
    rr64b1_coveredLapseImprovement_uniform n c Λ A M G B hn' hc hΛ hA hM hG.le hB
  obtain ⟨Ur,hUr,Cr,hCr,Hr⟩ :=
    rr64b1_coveredRadiusImprovement hc₁ hΛ hA.le hL.le hCγ.le
  obtain ⟨Eindex,hEindex,_,Hindex⟩ := firstStrip_perturbedIndexWindow (n:ℝ) hn'
  let s := min 1 (min (1/(2*Cγ)) (1/(4*gh*Cγ)))
  have hs : 0 < s := lt_min one_pos (lt_min (by positivity) (by positivity))
  let U := min (min Uweak Uγ) (min Ur (min (min 1 (1/(4*L))) (s^(2*(n:ℝ)))))
  let E := min Eγ (min Eindex (1/16:ℝ))
  refine ⟨U,lt_min (lt_min hUweak hUγ) (lt_min hUr (lt_min (lt_min one_pos (by positivity))
    (Real.rpow_pos_of_pos hs _))),E,lt_min hEγ (lt_min hEindex (by norm_num)),
    L,hL,G,hG,Cγ,hCγ,Cr,hCr,?_⟩
  intro eps he uIn hu Ω r φ t d a β Full T D hTS hTD hPast hIn hMap hCurve γ hSol hTrace hWeak hBulk
  have hU {C : ℝ} (h : U ≤ C) : uIn ∈ Ico (-C) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have huWeak := hU ((min_le_left _ _).trans (min_le_left _ _))
  have huGamma := hU ((min_le_left _ _).trans (min_le_right _ _))
  have huRadius := hU ((min_le_right _ _).trans (min_le_left _ _))
  have hUtail : U ≤ min (min 1 (1/(4*L))) (s^(2*(n:ℝ))) :=
    (min_le_right (min Uweak Uγ) _).trans (min_le_right Ur _)
  have hUone : U ≤ 1 := (hUtail.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hUL : U ≤ 1/(4*L) := (hUtail.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hUs : U ≤ s^(2*(n:ℝ)) := hUtail.trans (min_le_right _ _)
  have he16 : eps ∈ Ioc (0:ℝ) (1/16) := ⟨he.1,he.2.le.trans
    ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨ha,ha₁,_,hmn,_⟩ := Hindex c hc eps ⟨he.1.le,he.2.le.trans
    ((min_le_right _ _).trans (min_le_left _ _))⟩
  have ha₀ : 0 < a := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hd := sq_pos_iff.mp ha₀
  have ht := uEps_neg he.1
  have hGap : (2*(n:ℝ))⁻¹ ≤ 1-a := by
    have hmul := (div_le_iff₀ (show 0 < 2*(1-a) by positivity)).mp hmn
    apply (inv_le_iff_one_le_mul₀ (show 0 < 2*(n:ℝ) by positivity)).mpr
    linarith only [hmul]
  have hβ : (2*(n:ℝ))⁻¹ ≤ β/2 := by
    rw [show β = (1-a)*(a+2) by dsimp [β,a,alphaC]; ring]
    nlinarith only [hGap,mul_nonneg (sub_nonneg.mpr ha₁.le) ha₀.le]
  have hβ₀ : 0 < β := by linarith only [hβ, inv_pos.mpr (show 0 < 2*(n:ℝ) by positivity)]
  have hRegion (p : ℝ × ℝ) (hp : p ∈ T) : p ∈ regionII d Λ uIn :=
    Eps290.regionIIEps_mem_regionII ht (hTS hp).1
      ((hTS hp).2.trans_lt (vCurveEps_neg c Λ eps t hΛ hd ht))
  have hGeometry (p : ℝ × ℝ) (hp : p ∈ T) :=
    Hweak hc' ⟨he.1.le,he16.2⟩ huWeak p (hRegion p hp) (Ω p) (partialV D r p)
      (hWeak p hp).1 (hWeak p hp).2
  have hSlope (p : ℝ × ℝ) (hp : p ∈ T) : 0 < partialV D r p :=
    (mul_pos hdl (show 0 < 1+|p.1|^(a+2)*|p.2|^(-a) by positivity)).trans_le
      (hGeometry p hp).2.1.1
  have hRad := Hradius uIn (hU hUone) eps he16 ha Ω r φ hTS hTD hPast hSol
    (fun x hx => ⟨(hTrace x hx).2.1,(hTrace x hx).2.2.2.2⟩)
    (fun p hp => by rw [abs_of_pos (hSlope p hp)]; exact (hGeometry p hp).2.1.2)
    (fun p hp => by simpa only [G,mul_assoc] using (hGeometry p hp).2.2.2)
  have hGamma := Hγ eps ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ uIn huGamma Ω r φ
    hTS hTD hPast hIn hMap hCurve hSol
    (fun x hx => ⟨(hTrace x hx).1,(hTrace x hx).2.1,(hTrace x hx).2.2.1,(hTrace x hx).2.2.2.1⟩)
    (fun p hp => ⟨hSlope p hp,(hRad p hp).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      (hGeometry p hp).1.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      by simpa only [G,mul_assoc] using (hGeometry p hp).2.2.2⟩) hBulk
  have hγa (p : ℝ × ℝ) (hp : p ∈ T) : 0 < gammaA d Λ p := by
    have hr := hRegion p hp
    rw [A3g306.gammaA_eq_rii153 ha₀ hΛ]
    exact Rii153.riiGa_pos (abs_pos.mpr hΛ.ne) ha₀ hr.2.2.2
      ((CompRem183.mem_regionII_iff hΛ ha₀ hr.2.2.2).mp hr).2
  have hGammaRel (p : ℝ × ℝ) (hp : p ∈ T) :
      ∃ e : ℝ, |e| ≤ Cγ*|p.1|^β ∧ γ p = gammaA d Λ p*(1+e) := by
    refine ⟨γ p/gammaA d Λ p-1,hGamma p hp,?_⟩
    field_simp [(hγa p hp).ne']
    ring
  have hRadius := Hr uIn huRadius eps ⟨he.1,he16.2.trans (by norm_num)⟩ ha Ω r φ hTS hTD hPast
    hSol (fun x hx => (hTrace x hx).2.2.2.1) hSlope
    (fun p hp => by
      simpa only [abs_of_neg (hRegion p hp).2.1,neg_div,sub_neg_eq_add] using (hRad p hp).1)
    hGammaRel
  intro p hp
  let W := (|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹
  have hW : 0 < W := by
    dsimp [W]
    have hX := abs_pos.mpr (hRegion p hp).2.1.ne
    positivity
  have hp₀ := (hRegion p hp).2.1
  have hx := abs_pos.mpr hp₀.ne
  have hXU : |p.1| ≤ U := by rw [abs_of_neg hp₀]; exact neg_le.mp (hu.1.trans (hRegion p hp).1)
  have hXone := hXU.trans hUone
  have hScale : |p.1|^(β/2) ≤ s := calc
    _ ≤ |p.1|^((2*(n:ℝ))⁻¹) := Real.rpow_le_rpow_of_exponent_ge hx hXone hβ
    _ ≤ (s^(2*(n:ℝ)))^((2*(n:ℝ))⁻¹) :=
      Real.rpow_le_rpow hx.le (hXU.trans hUs) (by positivity)
    _ = s := by rw [← Real.rpow_mul hs.le,mul_inv_cancel₀ (by positivity),Real.rpow_one]
  have hSquare : |p.1|^β = |p.1|^(β/2)*|p.1|^(β/2) := by
    rw [← Real.rpow_add hx,show β/2+β/2 = β by ring]
  have hΓhalf : Cγ*|p.1|^β ≤ 1/2 := by
    have hh := (mul_le_mul_of_nonneg_left
      (hScale.trans ((min_le_right _ _).trans (min_le_left _ _))) hCγ.le)
    have heq : Cγ*(1/(2*Cγ)) = 1/2 := by field_simp
    have hpw := Real.rpow_le_rpow_of_exponent_ge hx hXone (show β/2 ≤ β by linarith)
    exact (mul_le_mul_of_nonneg_left hpw hCγ.le).trans (hh.trans_eq heq)
  obtain ⟨e,heγ,hrepr⟩ := hGammaRel p hp
  have hΓupper : gammaA d Λ p ≤ 2*gh*W := by
    have hγ := (hGeometry p hp).1.2
    change γ p ≤ gh*W at hγ
    rw [hrepr] at hγ
    have hLower := mul_le_mul_of_nonneg_left
      (show (1/2:ℝ) ≤ 1+e by linarith [(abs_le.mp (heγ.trans hΓhalf)).1]) (hγa p hp).le
    linarith only [hγ,hLower]
  have hWeakHalf : |γ p-gammaA d Λ p| ≤ (1/2)*|p.1|^(β/2)*W := by
    rw [hrepr,show gammaA d Λ p*(1+e)-gammaA d Λ p = gammaA d Λ p*e by ring,
      abs_mul,abs_of_pos (hγa p hp)]
    have hcut : (2*gh*Cγ)*|p.1|^(β/2) ≤ 1/2 := calc
      _ ≤ (2*gh*Cγ)*(1/(4*gh*Cγ)) := mul_le_mul_of_nonneg_left
        (hScale.trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
      _ = 1/2 := by
        field_simp
        norm_num
    calc
      _ ≤ (2*gh*W)*(Cγ*|p.1|^β) := mul_le_mul hΓupper heγ (abs_nonneg _) (by positivity)
      _ = ((2*gh*Cγ)*|p.1|^(β/2)) * |p.1|^(β/2)*W := by rw [hSquare]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcut (by positivity)) hW.le
  have hRadiusLower : |p.1|/4 ≤ r p := by
    have hpow : |p.1|^(a+1) ≤ |p.1| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hXone
        (show 1 ≤ a+1 by linarith)
    have hSmall : L*|p.1|^(a+1) ≤ 1/4 := calc
      _ ≤ L*(1/(4*L)) := mul_le_mul_of_nonneg_left (hpow.trans (hXU.trans hUL)) hL.le
      _ = _ := by field_simp
    have hErr := (abs_le.mp (hRad p hp).1).1
    rw [show a+2 = (a+1)+1 by ring,Real.rpow_add_one hx.ne',← mul_assoc] at hErr
    linarith only [hErr,mul_le_mul_of_nonneg_right hSmall hx.le]
  exact ⟨hRadiusLower,(hRad p hp).1,(hRad p hp).2,
    by simpa only [G,mul_assoc] using (hGeometry p hp).2.2.2,
    hGamma p hp,hWeakHalf,(hRadius p hp).1,(hRadius p hp).2.2⟩

end CriticalCollapse.RrChainD
