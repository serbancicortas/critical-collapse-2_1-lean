module

public import CriticalCollapse.Proofs.RrChainC.MatchingCurveRightRaw
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveRightAdded
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveRightNormalized
public import CriticalCollapse.Proofs.RrChainC.MatchingConePowerAnomaly
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry

@[expose] public section
namespace CriticalCollapse.RrChainC

open Filter Set Elem NCData GammaCe Rrx294 RrChainA RrChainB
open scoped Topology

/-- RR-F1-T2 (RR-F1-DOWNSTREAM, T2 and (3.2)). On the actual
right-hand matching curve, a physical field with an added chart
term has three right power-chart and normalized traces. The anomaly
derivatives in the conversion are the within-domain jets on the
fixed right interval ending at the outgoing cone endpoint. -/
theorem rrF1T2_rightSourceTrace {c Λ eps uIn s m : ℝ}
    (D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hΛ : Λ < 0) (he : 0 < eps) (hc : cEps c eps ≠ 0) (hm : 0 < m)
    (hs : s ∈ Icc uIn (uEps eps)) (hSeam : vCurveEps c Λ eps s = uEps eps)
    (hD : D.domainEps = regionIEps uIn (uEps eps) c Λ eps) :
    let a := uEps eps
    let b := epsilonSeam c Λ eps
    let G := regionIEps uIn a c Λ eps
    let g := vCurveEps c Λ eps
    let Q := fun v : ℝ => -|v|^(1/(2*m))
    let v := outgoingPowerInverse m
    let V := Q ∘ g
    let I := Icc (Q a) (Q b)
    let J := fun u => Icc (Q a) (V u)
    let H := fun t => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,t))
    let E := fun t => if Q a < t then H (v t) else H (v (Q a))
    let F := renormalizedV E (Q b)
    let K := fun u => Icc (F (Q a)) (F (V u))
    let l := 𝓝[Ioc s a] s
    ∀ (f : ℝ × ℝ → ℝ) (B : ℝ → ℝ) (L : ℝ → ℝ → ℝ),
      ContDiffOn ℝ 3 f G → ContDiffOn ℝ 3 B I →
      (∀ u ∈ Ioc s a, EqOn (L u) (fun t => f (u,v t)+B t) (J u)) →
      let p := (s,a)
      let W := -Q a
      let j₁ := 2*m*W^(2*m-1)
      let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
      let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
      let f₁ := partialV G f p
      let f₂ := partialV G (partialV G f) p
      let f₃ := partialV G (partialV G (partialV G f)) p
      let d₁ := j₁*f₁ + derivWithin B I (Q a)
      let d₂ := j₂*f₁+j₁^2*f₂ + iteratedDerivWithin 2 B I (Q a)
      let d₃ := j₃*f₁+3*j₁*j₂*f₂+j₁^3*f₃ + iteratedDerivWithin 3 B I (Q a)
      let h₁ := derivWithin E I (Q a)
      let h₂ := iteratedDerivWithin 2 E I (Q a)
      let Lhat := fun u => L u ∘ Function.invFunOn F (J u)
      Tendsto (fun u => derivWithin (L u) (J u) (V u)) l (𝓝 d₁) ∧
      Tendsto (fun u => iteratedDerivWithin 2 (L u) (J u) (V u)) l (𝓝 d₂) ∧
      Tendsto (fun u => iteratedDerivWithin 3 (L u) (J u) (V u)) l (𝓝 d₃) ∧
      Tendsto (fun u => derivWithin (Lhat u) (K u) (F (V u))) l
        (𝓝 (Real.exp (-E (Q a))*d₁)) ∧
      Tendsto (fun u => iteratedDerivWithin 2 (Lhat u) (K u) (F (V u))) l
        (𝓝 (Real.exp (-2*E (Q a))*(d₂-h₁*d₁))) ∧
      Tendsto (fun u => iteratedDerivWithin 3 (Lhat u) (K u) (F (V u))) l
        (𝓝 (Real.exp (-3*E (Q a))*(d₃-3*h₁*d₂+(2*h₁^2-h₂)*d₁))) := by
  intro a b G g Q v V I J H E F K l f B L hf hB hL p W j₁ j₂ j₃ f₁ f₂ f₃ d₁ d₂ d₃ h₁ h₂ Lhat
  change g s = a at hSeam
  have ha : a < 0 := uEps_neg he
  have hb : b < 0 := vCurveEps_neg c Λ eps a hΛ hc ha
  have hsa : s < a := lt_of_le_of_ne hs.2 fun h => by
    have eq : b = a := by change g a = a; rw [← h]; exact hSeam.trans h.symm
    exact D.hab.ne eq.symm
  let S := Icc s a
  have hS : s ∈ S := ⟨le_rfl,hsa.le⟩
  have hMono : StrictMonoOn g (Iic 0) := rr64bW_curveStrictMono hΛ hc
  have hcont : Continuous g := by
    change Continuous (vCurveEps c Λ eps)
    rw [show vCurveEps c Λ eps = (fun u => -(curveCoeffEps c Λ eps*|u|^((cEps c eps)^2+2)))
      from funext (rrP_curveFormula hc)]
    exact (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by positivity))).neg
  have hcurve u (hu : u ∈ S) : g u ∈ Icc a b ∧ (u,g u) ∈ G := by
    have hlo := hMono.monotoneOn (hsa.trans ha).le (hu.2.trans ha.le) hu.1
    have hhi := hMono.monotoneOn (hu.2.trans ha.le) ha.le hu.2
    have hgu := hSeam ▸ hlo
    exact ⟨⟨hgu,hhi⟩,hs.1.trans hu.1,hu.2,hu.2.trans hgu,le_rfl⟩
  have hFibre u (hu : u ∈ S) z (hz : z ∈ Icc a (g u)) : (u,z) ∈ G :=
    ⟨hs.1.trans hu.1,hu.2,hu.2.trans hz.1,hz.2⟩
  have hSol : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    change D.domainEps = G at hD
    rw [← hD]
    exact D.solutionEps
  have hG := hSol.2.1
  have hVS : V s = Q a := congrArg Q hSeam
  have hl : S ∩ g ⁻¹' Ioi a = Ioc s a := by
    ext u
    constructor
    · rintro ⟨hu,hr⟩
      refine ⟨lt_of_le_of_ne hu.1 ?_,hu.2⟩
      intro eq
      have hr' : a < g u := hr
      rw [← eq,hSeam] at hr'
      exact (lt_irrefl _) hr'
    · intro hu
      refine ⟨⟨hu.1.le,hu.2⟩,?_⟩
      change a < g u
      rw [← hSeam]
      exact hMono (hsa.trans ha).le (hu.2.trans ha.le) hu.1
  have hQcont : Continuous Q :=
    (continuous_abs.rpow_const fun _ => Or.inr (by positivity)).neg
  have hQlt : Q a < Q b := by
    apply neg_lt_neg
    rw [abs_of_neg ha,abs_of_neg hb]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hb.le) (neg_lt_neg D.hab) (by positivity)
  have hVmap u (hu : u ∈ Ioc s a) : V u ∈ Ioc (Q a) (Q b) := by
    have hu₁ : a < g u := hSeam ▸ hMono (hsa.trans ha).le (hu.2.trans ha.le) hu.1
    have hu₂ := (hcurve u ⟨hu.1.le,hu.2⟩).1.2
    have hgu := hu₂.trans_lt hb
    refine ⟨?_,?_⟩
    · apply neg_lt_neg
      rw [abs_of_neg hgu,abs_of_neg ha]
      exact Real.rpow_lt_rpow (neg_nonneg.mpr hgu.le) (neg_lt_neg hu₁) (by positivity)
    · apply neg_le_neg
      rw [abs_of_neg hgu,abs_of_neg hb]
      exact Real.rpow_le_rpow (neg_nonneg.mpr hb.le) (neg_le_neg hu₂) (by positivity)
  have hV : Tendsto V l (𝓝[I] (Q a)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hVS ▸ (hQcont.comp hcont).continuousAt.continuousWithinAt.tendsto,?_⟩
    exact (show ∀ᶠ u in l, u ∈ Ioc s a from self_mem_nhdsWithin).mono
      fun u hu => Ioc_subset_Icc_self (hVmap u hu)
  let R := fun u t => f (u,v t)
  have hR (u : ℝ) (hu : u ∈ Ioc s a) : ContDiffOn ℝ 3 (R u) (J u) := by
    have hu₁ : a < g u := hSeam ▸ hMono (hsa.trans ha).le (hu.2.trans ha.le) hu.1
    exact (rr64A_physicalChartJets hu₁ ((hcurve u ⟨hu.1.le,hu.2⟩).1.2.trans_lt hb)
      hm hG hf (hFibre u ⟨hu.1.le,hu.2⟩)).2.1
  have eventuallyMem : ∀ᶠ u in l, u ∈ Ioc s a := self_mem_nhdsWithin
  have hRaw := rrF1T2_rightRawTrace (g := g) (a := a) hS hG hf hm hb hSeam hcont.continuousOn hcurve hFibre
  simp only [hl,hSeam] at hRaw
  have hRaw₁ : Tendsto (fun u => derivWithin (R u) (J u) (V u)) l (𝓝 (j₁*f₁)) := hRaw.1
  have hRaw₂ : Tendsto (fun u => iteratedDerivWithin 2 (R u) (J u) (V u)) l
      (𝓝 (j₂*f₁+j₁^2*f₂)) := hRaw.2.1
  have hRaw₃ : Tendsto (fun u => iteratedDerivWithin 3 (R u) (J u) (V u)) l
      (𝓝 (j₃*f₁+3*j₁*j₂*f₂+j₁^3*f₃)) := hRaw.2.2
  have t := rrF1T2_rightAddedTrace hQlt hB hV
    (eventuallyMem.mono fun u hu => ⟨hVmap u hu,hR u hu⟩) hRaw₁ hRaw₂ hRaw₃
  have g₁ : Tendsto (fun u => derivWithin (L u) (J u) (V u)) l (𝓝 d₁) := by
    refine t.1.congr' (eventuallyMem.mono fun u hu => ?_)
    have hx : V u ∈ J u := ⟨(hVmap u hu).1.le,le_rfl⟩
    exact (derivWithin_congr (hL u hu) (hL u hu hx)).symm
  have g₂ : Tendsto (fun u => iteratedDerivWithin 2 (L u) (J u) (V u)) l (𝓝 d₂) := by
    refine t.2.1.congr' (eventuallyMem.mono fun u hu => ?_)
    have hx : V u ∈ J u := ⟨(hVmap u hu).1.le,le_rfl⟩
    exact (iteratedDerivWithin_congr (hL u hu) hx).symm
  have g₃ : Tendsto (fun u => iteratedDerivWithin 3 (L u) (J u) (V u)) l (𝓝 d₃) := by
    refine t.2.2.congr' (eventuallyMem.mono fun u hu => ?_)
    have hx : V u ∈ J u := ⟨(hVmap u hu).1.le,le_rfl⟩
    exact (iteratedDerivWithin_congr (hL u hu) hx).symm
  have hE : ContDiffOn ℝ 3 E I := (rrF1T2_matchingConePowerAnomaly D hb hm).1
  have hF x (hx : x ∈ I) : HasDerivWithinAt F (Real.exp (E x)) I x :=
    rrF1ChDef_hasDerivWithinAt hE.continuousOn hx
  have hL' : ∀ᶠ u in l, V u ∈ Ioc (Q a) (Q b) ∧ ContDiffOn ℝ 3 (L u) (J u) := by
    filter_upwards [eventuallyMem] with u hu
    refine ⟨hVmap u hu, ?_⟩
    exact ((hR u hu).add (hB.mono (Icc_subset_Icc_right (hVmap u hu).2))).congr (hL u hu)
  exact ⟨g₁,g₂,g₃,rrF1T2_rightNormalizedTrace hQlt (hE.of_le (by norm_num)) hF hV hL' g₁ g₂ g₃⟩

end CriticalCollapse.RrChainC
