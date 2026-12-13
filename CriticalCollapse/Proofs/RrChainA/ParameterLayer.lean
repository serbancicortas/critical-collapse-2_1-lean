module

public import CriticalCollapse.Proofs.RrChainA.SourceCurveRatio
public import CriticalCollapse.Proofs.RrChainA.ThresholdPowers
public import CriticalCollapse.Proofs.RrChainA.Parameters
public import CriticalCollapse.Proofs.RrChainC.WeightWidths
public import CriticalCollapse.Proofs.Rrx294.LogPower
public import CriticalCollapse.Proofs.Rrx294.ParameterIndex

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294 Ri211

/-- RR-P4(v) (P63-65-RERUNS L123–125): a logarithmic width controls
all powers with exponent of size epsilon, with base sixteen. -/
private theorem powerOfLogWidth {x eps : ℝ} (hx : 0 < x) (heps : 0 ≤ eps)
    (h : eps*|Real.log x| ≤ 4*Real.log 2) (b : ℝ) :
    (16 : ℝ)^(-|b|) ≤ x^(b*eps) ∧ x^(b*eps) ≤ (16 : ℝ)^|b| := by
  have h16 : Real.log 16 = 4*Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
  have hb : |(b*eps)*Real.log x| ≤ |b| *Real.log 16 := by
    rw [abs_mul,abs_mul,abs_of_nonneg heps,mul_assoc,h16]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [Real.rpow_def_of_pos hx,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 16),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 16)]
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith only [(abs_le.mp hb).1]
  · apply Real.exp_le_exp.mpr
    nlinarith only [(abs_le.mp hb).2]

/-- RR-P1–P5 (P63-65-RERUNS L83–145, correction C6):
the choice of the epsilon scale, the parameter ranges, power calculus,
curve and region comparisons, and the second-strip weights use one
epsilon cutoff. The first-strip width is measured in its own region. -/
theorem rrP_sourceParameterLayer {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : 0 < η) :
    ∃ U > 0, U ≤ 1 ∧ ∃ B > 0, ∃ e > 0,
    e ≤ 1/(200*(n : ℝ)^2) ∧ e ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) ∧
    (∀ x t : ℝ, 0 < x → x ≤ 1 → 0 < t → t ≤ 1 →
      Real.log (1/x) ≤ (Real.exp 1*t)⁻¹*x^(-t) ∧
      ∀ a b : ℝ, |x^a-x^b| ≤ |a-b| * Real.log (1/x) * max (x^a) (x^b)) ∧
    (∀ y t : ℝ, 1 ≤ y → 0 < t → t ≤ 1 → 1+Real.log y ≤ t⁻¹*y^t) ∧
    (∀ x M : ℝ, |x| ≤ M → |Real.exp x-1| ≤ Real.exp M*|x|) ∧
    ∀ c eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ e →
    let uEnd := uEps eps
    let a := c^2
    let ae := (cEps c eps)^2
    let K := curveCoeffEps c Λ 0
    let Ke := curveCoeffEps c Λ eps
    |uEnd| = (2 : ℝ)^(-(1/eps)) ∧
    (∀ x : ℝ, |uEnd| ≤ x → x ≤ 1 →
      eps*Real.log (1/x) ≤ Real.log 2 ∧
      ∀ b : ℝ, (2 : ℝ)^(-|b|) ≤ x^(b*eps) ∧ x^(b*eps) ≤ (2 : ℝ)^|b|) ∧
    (|uEnd|^(2-a*(a+1)) ≤ eps ∧ |uEnd|^(η/(40*(n : ℝ))) ≤ eps^2) ∧
    (a-ae = eps*(2-eps)*a ∧ eps*a ≤ a-ae ∧ a-ae ≤ 2*eps ∧
      3/4 < ae ∧ ae < 1 ∧
      0 ≤ a*(a+1)-alphaEps c eps ∧ a*(a+1)-alphaEps c eps ≤ 6*eps ∧
      0 ≤ zEps c 0-zEps c eps ∧ zEps c 0-zEps c eps ≤ 2*eps ∧
      1-ae = 1/(2*(n : ℝ))+eps*(2-eps)*a ∧
      nEps n eps = 1/(2*(1-ae)) ∧
      nEps n eps = (n : ℝ)/(1+2*(n : ℝ)*eps*(2-eps)*a) ∧
      (n : ℝ)-4*(n : ℝ)^2*eps ≤ nEps n eps ∧ nEps n eps ≤ (n : ℝ)) ∧
    (Ke/K = (4 : ℝ)^(zEps c eps-zEps c 0)*|Λ|^(1/ae-1/a) ∧
      (2 : ℝ)^(-(1/2 : ℝ)) ≤ Ke/K ∧ Ke/K ≤ (2 : ℝ)^(1/2 : ℝ)) ∧
    (2 : ℝ)^(11/10 : ℝ)*|vCurveEps c Λ 0 uEnd| ≤ |vCurveEps c Λ eps uEnd| ∧
    (|epsilonVSeam n c Λ eps| = Ke^(1/(2*(n : ℝ)))*|uEnd|^((ae+2)/(2*(n : ℝ))) ∧
      B⁻¹*|uEnd|^((ae+2)/(2*(n : ℝ))) ≤ |epsilonVSeam n c Λ eps| ∧
      |epsilonVSeam n c Λ eps| ≤ B*|uEnd|^((ae+2)/(2*(n : ℝ)))) ∧
    ∀ uIn ∈ Ico (-U) 0,
    let G := regionIEps uIn uEnd c Λ eps
    (∀ u ∈ Icc uIn uEnd,
      |vCurveEps c Λ eps u|/|vCurveEps c Λ 0 u| = (Ke/K)*|u|^(-(a-ae)) ∧
      (2 : ℝ)^(-(1/2 : ℝ)) ≤ |vCurveEps c Λ eps u|/|vCurveEps c Λ 0 u| ∧
      |vCurveEps c Λ eps u|/|vCurveEps c Λ 0 u| ≤ (2 : ℝ)^(1/2 : ℝ)*(4 : ℝ)^a) ∧
    G ⊆ regionK a (K/4) uIn ∧
    (∀ p ∈ G, uEnd ≤ p.2 → (uEnd,p.2) ∈ regionK a K uIn) ∧
    (∀ p ∈ G, eps*Real.log (|p.1|/|p.2|) ≤ 4*Real.log 2) ∧
    (∀ p, p ∈ G ∨ (p ∈ regionIIEps uIn uEnd c Λ eps ∧ p.2 ≤ epsilonSeam c Λ eps) →
      |epsilonSeam c Λ eps| ≤ |p.2| ∧
      (2 : ℝ)^(-(1/2 : ℝ))*K*|uEnd|^(3 : ℝ) ≤ |p.2| ∧
      eps*|Real.log (|p.2|)| ≤ 4*Real.log 2 ∧
      ∀ b : ℝ, (16 : ℝ)^(-|b|) ≤ |p.2|^(b*eps) ∧ |p.2|^(b*eps) ≤ (16 : ℝ)^|b|) ∧
    (∀ p ∈ strip2 uIn uEnd (epsilonVSeam n c Λ eps),
      eps*|Real.log (|p.1|)| ≤ Real.log 2 ∧
      B⁻¹*(|p.1|^(a+2)+|p.2|^(2*(n : ℝ)-1)) ≤
        |p.1|^(ae+2)+|p.2|^((2*(n : ℝ)-1)*(1-eps)^2) ∧
      |p.1|^(ae+2)+|p.2|^((2*(n : ℝ)-1)*(1-eps)^2) ≤
        B*(|p.1|^(a+2)+|p.2|^(2*(n : ℝ)-1))) := by
  obtain ⟨eP,hP,hP16,HP⟩ := rrP_commonCutoffPowers hn hη
  obtain ⟨eI,hI,_,HI⟩ := rrP_regionWidths hn hΛ
  obtain ⟨U,hU,hU1,eII,hII,_,HII⟩ := RrChainC.rr64bW_firstStripWidths hn hΛ
  obtain ⟨B,hB,eV,hV,_,HV⟩ := regionIIEpsilonPart2_parameterComparabilities hn hΛ
  let eP4 : ℝ := 1/(16*(1+|Real.log (|Λ|)/Real.log 4|))
  let e := min eP (min eI (min eII (min eV (min eP4 (1/(200*(n : ℝ)^2))))))
  have hCap : 0 < 1/(200*(n : ℝ)^2) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have he : 0 < e := lt_min hP (lt_min hI (lt_min hII (lt_min hV
    (lt_min (by dsimp [eP4]; positivity) hCap))))
  have heTail : e ≤ min eP4 (1/(200*(n : ℝ)^2)) := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨U,hU,hU1,B,hB,e,he,heTail.trans (min_le_right _ _),heTail.trans (min_le_left _ _),
    fun x t hx hx1 ht _ => ⟨rrP_logPower hx ht,fun _ _ => rrP_powerDifference hx hx1⟩,
    fun y t hy ht ht1 => rrP_one_add_log_le (zero_lt_one.trans_le hy) ht ht1,
    fun _ _ h => rrP_exp_sub_one h,?_⟩
  intro c eps hc heps he0 uEnd a ae K Ke
  have heP : eps ≤ eP := he0.trans (min_le_left _ _)
  have he16 : eps ≤ 1/16 := heP.trans hP16
  have heP4 : eps ≤ eP4 := he0.trans (heTail.trans (min_le_left _ _))
  have heWidths : eps ≤ min eI (min eII eV) := by
    have h : eps ≤ min eI (min eII (min eV (min eP4 (1/(200*(n : ℝ)^2))))) :=
      he0.trans (min_le_right _ _)
    exact le_min (h.trans (min_le_left _ _)) (le_min
      (h.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (h.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hPar := rrP_sourceParameterBounds hn hc
  obtain ⟨hd,hdlo,hdhi,haelo,haehi,hαlo,hαhi,hzlo,hzhi⟩ :=
    rrP_parameterShifts hPar.1 hPar.2 heps.le he16
  obtain ⟨hnEq,hnLo,hnHi⟩ := rrP_realIndex hn heps.le he16
  have hA : 1-1/(2*(n : ℝ)) = a := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [a]
    rw [hc]
    field_simp
  rw [hA] at hnEq
  have heffective : 1-ae = 1/(2*(n : ℝ))+eps*(2-eps)*a := by
    change a-ae = eps*(2-eps)*a at hd
    linarith only [hA,hd]
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnorm : 2*(n : ℝ)*(1-a) = 1 := by
    rw [← hA]
    field_simp
    ring
  have hden : 1+2*(n : ℝ)*eps*(2-eps)*a = 2*(n : ℝ)*(1-ae) := by
    rw [show 1-ae = (1-a)+(a-ae) by ring,hd,mul_add,hnorm]
    ring
  have hIndex : nEps n eps = 1/(2*(1-ae)) := by
    rw [hnEq,hden]
    have hne : 1-ae ≠ 0 := (sub_pos.mpr (haehi.trans_lt hPar.2)).ne'
    field_simp
  have hKexact : Ke/K = (4 : ℝ)^(zEps c eps-zEps c 0)*|Λ|^(1/ae-1/a) := by
    dsimp only [Ke,K,curveCoeffEps,a,ae]
    rw [mul_div_mul_comm]
    change ((4 : ℝ)^(zEps c eps)/(4 : ℝ)^(zEps c 0)) *
      (|Λ|^(1/(cEps c eps)^2)/|Λ|^(1/(cEps c 0)^2)) = _
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 4),
      ← Real.rpow_sub (abs_pos.mpr hΛ.ne),show cEps c 0 = c by simp [cEps]]
  have hz : zEps c 0 = -2-1/(2*c^2) := by simp [zEps,cEps]
  have hratio := rrP_curveCoefficientRatio hΛ hPar.1 hPar.2 heps.le he16 heP4
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [haelo])
  have hEnd := uEps_neg heps
  have hEnd0 : 0 < |uEnd| := abs_pos.mpr hEnd.ne
  have hEnd1 : |uEnd| ≤ 1 := by
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_pos.mpr heps).le)
  have H0 := HV c eps hc heps (heWidths.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨abs_uEps _,?_,HP c eps hc heps heP,
    ⟨hd,hdlo,hdhi,haelo,haehi.trans_lt hPar.2,hαlo,hαhi,(by simpa only [hz] using hzlo),(by simpa only [hz] using hzhi),heffective,hIndex,hnEq,hnLo,hnHi⟩,
    ⟨hKexact,hratio⟩,(rrP_sourceCurveRatio (uIn := -1) hΛ hPar.1 hPar.2 heps he16 heP4 le_rfl).2,
    ⟨rrP_epsilonVSeam_formula hΛ hce,H0.1.1,H0.1.2⟩,?_⟩
  · intro x hx hx1
    have hx0 := hEnd0.trans_le hx
    have hlog : Real.log (1/x) = |Real.log x| := by
      rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1),Real.log_div one_ne_zero hx0.ne',Real.log_one,zero_sub]
    rw [hlog]
    exact ⟨rrP_logWidth heps hx hx1,rrP_powerWidth heps hx hx1⟩
  intro uIn huIn G
  have hu1 : -1 ≤ uIn := (neg_le_neg hU1).trans huIn.1
  have hIW := HI c eps uIn hc heps (heWidths.trans (min_le_left _ _)) hu1
  have hIIW := HII c eps uIn hc heps (heWidths.trans ((min_le_right _ _).trans (min_le_left _ _))) huIn.1
  refine ⟨(rrP_sourceCurveRatio hΛ hPar.1 hPar.2 heps he16 heP4 hu1).1,
    rrP_enlargedRegionInclusion hΛ hPar.1 hPar.2 heps he16 hu1 heP4,
    fun _ hp hv => rrP_boundaryInclusion hΛ hPar.1 hPar.2 heps he16 heP4 hp hv,
    fun p hp => (hIW p hp).2.2.2.2.2.2.2,?_,?_⟩
  · intro p hp
    have hpow : |uEnd|^(3 : ℝ) ≤ |uEnd|^(ae+2) :=
      Real.rpow_le_rpow_of_exponent_ge hEnd0 hEnd1 (by linarith only [haehi,hPar.2])
    have hK : 0 < K := rrP_curveCoefficient_pos hΛ
    have hKe : 0 < Ke := rrP_curveCoefficient_pos hΛ
    have h1 := mul_le_mul ((le_div_iff₀ hK).mp hratio.1) hpow (by positivity) hKe.le
    have h2 : Ke*|uEnd|^(ae+2) ≤ |p.2| := by
      rcases hp with hp | ⟨hp,hpEnd⟩
      · have hw := hIW p hp
        have hm := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hEnd0.le hw.2.2.1 (by positivity : 0 ≤ ae+2)) hKe.le
        have hv := hp.2.2.2
        rw [rrP_curveFormula hce] at hv
        rw [abs_of_neg hw.2.1]
        linarith only [hm,hv]
      · have hw := hIIW p hp hpEnd
        change p.2 ≤ vCurveEps c Λ eps uEnd at hpEnd
        rw [rrP_curveFormula hce] at hpEnd
        rw [abs_of_neg hw.2.1]
        linarith only [hpEnd]
    have hwidth : eps*|Real.log (|p.2|)| ≤ 4*Real.log 2 := by
      rcases hp with hp | ⟨hp,hpEnd⟩
      · exact (hIW p hp).2.2.2.2.2.2.1
      · exact (hIIW p hp hpEnd).2.2.2.2.2.2
    have hSeamEq : |epsilonSeam c Λ eps| = Ke*|uEnd|^(ae+2) := by
      change |vCurveEps c Λ eps uEnd| = _
      rw [rrP_curveFormula hce,abs_neg,abs_of_nonneg (mul_nonneg hKe.le (Real.rpow_nonneg (abs_nonneg _) _))]
    exact ⟨(by simpa only [hSeamEq] using h2), (by simpa only [mul_assoc] using h1.trans h2),hwidth,
      powerOfLogWidth ((mul_pos hKe (Real.rpow_pos_of_pos hEnd0 _)).trans_le h2) heps.le hwidth⟩
  · intro p hp
    obtain ⟨hlog,_,hlo,hhi⟩ := H0.2 uIn hu1 huIn.2 p hp
    exact ⟨hlog,hlo,hhi⟩

end CriticalCollapse.RrChainA
