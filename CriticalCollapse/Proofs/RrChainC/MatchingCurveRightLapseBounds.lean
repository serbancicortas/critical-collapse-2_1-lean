module

public import CriticalCollapse.Proofs.RrChainC.MatchingCurveRightFields

@[expose] public section
namespace CriticalCollapse.RrChainC

open Filter Set Elem NCData GammaCe Rrx294 RrChainA RrChainB
open scoped Topology

/-- RR-F1-T2 (RR-F1-DOWNSTREAM, T2). The right anomaly-subtracted
curve lapse keeps the open-side weights at its matching-curve limit.
The limit of the leading Garfinkle jet is carried with the same
exponential factor as the open-side normalized third jet. -/
theorem rrF1T2_rightMatchingLapseBounds {c Λ eps uIn s m C : ℝ}
    (D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hΛ : Λ < 0) (he : 0 < eps) (hc : cEps c eps ≠ 0) (hm : 0 < m)
    (hs : s ∈ Icc uIn (uEps eps)) (hSeam : vCurveEps c Λ eps s = uEps eps)
    (hD : D.domainEps = regionIEps uIn (uEps eps) c Λ eps) :
    let a := uEps eps
    let b := epsilonSeam c Λ eps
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
    let L := fun u t => Real.log ((2*m*|t|^(2*m-1)*D.OmegaEpsSq (u,v t))*Real.exp (-E t))
    let M := fun u t => Real.log (1+|t|^m*|u|^(-1/2:ℝ))
    let Lhat := fun u => L u ∘ Function.invFunOn F (J u)
    let lead := fun u => 4*(cEps c eps)^2 * iteratedDerivWithin 3 (M u) (J u) (V u)
    (∀ u ∈ Ioc s a,
      |derivWithin (Lhat u) (K u) (F (V u))| ≤ C*|u|^(-1/2:ℝ)*|V u|^(m-1) ∧
      |iteratedDerivWithin 2 (L u) (J u) (V u)| ≤ C*|u|^(-1/2:ℝ)*|V u|^(m-2) ∧
      |iteratedDerivWithin 3 (L u) (J u) (V u)-lead u| ≤ C*|V u|^(m-2) ∧
      |iteratedDerivWithin 3 (Lhat u) (K u) (F (V u))-Real.exp (-3*E (V u))*lead u| ≤
        C*|u|^(-1/2:ℝ)*|V u|^(m-2)) →
    ∃ d₁ d₂ d₃ model : ℝ,
      let h₁ := derivWithin E I (Q a)
      let h₂ := iteratedDerivWithin 2 E I (Q a)
      let g₁ := Real.exp (-E (Q a))*d₁
      let g₂ := Real.exp (-2*E (Q a))*(d₂-h₁*d₁)
      let g₃ := Real.exp (-3*E (Q a))*(d₃-3*h₁*d₂+(2*h₁^2-h₂)*d₁)
      Tendsto (fun u => derivWithin (L u) (J u) (V u)) l (𝓝 d₁) ∧
      Tendsto (fun u => iteratedDerivWithin 2 (L u) (J u) (V u)) l (𝓝 d₂) ∧
      Tendsto (fun u => iteratedDerivWithin 3 (L u) (J u) (V u)) l (𝓝 d₃) ∧
      Tendsto (fun u => derivWithin (Lhat u) (K u) (F (V u))) l (𝓝 g₁) ∧
      Tendsto (fun u => iteratedDerivWithin 2 (Lhat u) (K u) (F (V u))) l (𝓝 g₂) ∧
      Tendsto (fun u => iteratedDerivWithin 3 (Lhat u) (K u) (F (V u))) l (𝓝 g₃) ∧
      Tendsto lead l (𝓝 model) ∧
      |g₁| ≤ C*|s|^(-1/2:ℝ)*|Q a|^(m-1) ∧
      |d₂| ≤ C*|s|^(-1/2:ℝ)*|Q a|^(m-2) ∧
      |d₃-model| ≤ C*|Q a|^(m-2) ∧
      |g₃-Real.exp (-3*E (Q a))*model| ≤ C*|s|^(-1/2:ℝ)*|Q a|^(m-2) := by
  intro a b g Q v V I J H E F K l L M Lhat lead hOpen
  obtain ⟨d₁,d₂,d₃,t₁,t₂,t₃,t₄,t₅,t₆⟩ :=
    rrF1T2_rightMatchingFields D hΛ he hc hm hs hSeam hD L (Or.inl rfl)
  obtain ⟨_,_,dM,_,_,tM,_,_,_⟩ :=
    rrF1T2_rightMatchingFields D hΛ he hc hm hs hSeam hD M (Or.inr (Or.inr (Or.inr rfl)))
  let model := 4*(cEps c eps)^2*dM
  have tLead : Tendsto lead l (𝓝 model) := tM.const_mul _
  change g s = a at hSeam
  have ha : a < 0 := uEps_neg he
  have hb : b < 0 := vCurveEps_neg c Λ eps a hΛ hc ha
  have hsa : s < a := lt_of_le_of_ne hs.2 fun h => by
    have eq : b = a := by change g a = a; rw [← h]; exact hSeam.trans h.symm
    exact D.hab.ne eq.symm
  have hCl : s ∈ closure (Ioc s a) := by
    rw [closure_Ioc hsa.ne]
    exact ⟨le_rfl,hsa.le⟩
  have hNonempty : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hCl
  have haMem : ∀ᶠ u in l, u ∈ Ioc s a := self_mem_nhdsWithin
  have hQcont : Continuous Q :=
    (continuous_abs.rpow_const fun _ => Or.inr (by positivity)).neg
  have hcont : Continuous g := by
    change Continuous (vCurveEps c Λ eps)
    rw [show vCurveEps c Λ eps = (fun u => -(curveCoeffEps c Λ eps*|u|^((cEps c eps)^2+2)))
      from funext (rrP_curveFormula hc)]
    exact (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by positivity))).neg
  have hVS : V s = Q a := congrArg Q hSeam
  have tV : Tendsto V l (𝓝 (Q a)) :=
    hVS ▸ (hQcont.comp hcont).continuousAt.continuousWithinAt.tendsto
  have tVI : Tendsto V l (𝓝[I] (Q a)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tV,haMem.mono fun u hu => ?_⟩
    have hMono : StrictMonoOn g (Iic 0) := rr64bW_curveStrictMono hΛ hc
    have hlow := hMono.monotoneOn (hsa.le.trans ha.le) (hu.2.trans ha.le) hu.1.le
    have hhigh : g u ≤ b := hMono.monotoneOn (hu.2.trans ha.le) ha.le hu.2
    have hgu : g u < 0 := hhigh.trans_lt hb
    refine ⟨?_,?_⟩
    · apply neg_le_neg
      rw [abs_of_neg ha,abs_of_neg hgu]
      exact Real.rpow_le_rpow (neg_nonneg.mpr hgu.le) (neg_le_neg (hSeam ▸ hlow)) (by positivity)
    · apply neg_le_neg
      rw [abs_of_neg hb,abs_of_neg hgu]
      exact Real.rpow_le_rpow (neg_nonneg.mpr hb.le) (neg_le_neg hhigh) (by positivity)
  have hQab : Q a < Q b := by
    apply neg_lt_neg
    rw [abs_of_neg ha,abs_of_neg hb]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hb.le) (neg_lt_neg D.hab) (by positivity)
  have hE : ContDiffOn ℝ 3 E I := (rrF1T2_matchingConePowerAnomaly D hb hm).1
  have tE := ((hE.continuousOn (Q a) ⟨le_rfl,hQab.le⟩).tendsto.comp tVI)
  have tExp : Tendsto (fun u => Real.exp (-3*E (V u))) l (𝓝 (Real.exp (-3*E (Q a)))) := by
    simpa only [← Real.exp_eq_exp_ℝ,Function.comp_apply] using (tE.const_mul (-3)).exp
  have hQ0 : Q a < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)
  have tW (q : ℝ) : Tendsto (fun u => |V u|^q) l (𝓝 (|Q a|^q)) :=
    tV.abs.rpow_const (Or.inl (abs_pos.mpr hQ0.ne).ne')
  have tU : Tendsto (fun u : ℝ => |u|^(-1/2:ℝ)) l (𝓝 (|s|^(-1/2:ℝ))) :=
    (show Tendsto (id : ℝ → ℝ) l (𝓝 s) from nhdsWithin_le_nhds).abs.rpow_const
      (Or.inl (abs_pos.mpr (hsa.trans ha).ne).ne')
  exact ⟨d₁,d₂,d₃,model,t₁,t₂,t₃,t₄,t₅,t₆,tLead,
    le_of_tendsto_of_tendsto t₄.abs ((tU.const_mul C).mul (tW (m-1)))
      (haMem.mono fun u hu => (hOpen u hu).1),
    le_of_tendsto_of_tendsto t₂.abs ((tU.const_mul C).mul (tW (m-2)))
      (haMem.mono fun u hu => (hOpen u hu).2.1),
    le_of_tendsto_of_tendsto (t₃.sub tLead).abs ((tW (m-2)).const_mul C)
      (haMem.mono fun u hu => (hOpen u hu).2.2.1),
    le_of_tendsto_of_tendsto (t₆.sub (tExp.mul tLead)).abs ((tU.const_mul C).mul (tW (m-2)))
      (haMem.mono fun u hu => (hOpen u hu).2.2.2)⟩

end CriticalCollapse.RrChainC
