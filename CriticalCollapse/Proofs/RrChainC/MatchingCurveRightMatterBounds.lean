module

public import CriticalCollapse.Proofs.RrChainC.MatchingCurveRightFields

@[expose] public section
namespace CriticalCollapse.RrChainC

open Filter Set Elem NCData GammaCe Rrx294 RrChainA RrChainB
open scoped Topology

/-- RR-F1-T2 (RR-F1-DOWNSTREAM, T2). The right normalized radius
and weighted scalar estimates on the matching curve pass to all
three right seam traces with the same constants. -/
theorem rrF1T2_rightMatchingMatterBounds {c Λ eps uIn s m C : ℝ}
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
    let J := fun u => Icc (Q a) (V u)
    let H := fun t => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,t))
    let E := fun t => if Q a < t then H (v t) else H (v (Q a))
    let F := renormalizedV E (Q b)
    let K := fun u => Icc (F (Q a)) (F (V u))
    let l := 𝓝[Ioc s a] s
    let R := fun u t => D.radiusEps (u,v t)
    let P := fun u t => D.phiEps (u,v t)
    let ρ := fun u => Real.sqrt (D.radiusEps (u,g u))
    let jet := fun (j : ℕ) (f : ℝ → ℝ → ℝ) u =>
      iteratedDerivWithin j (f u ∘ Function.invFunOn F (J u)) (K u) (F (V u))
    (∀ u ∈ Ioc s a, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |jet j R u| ≤ C*|V u|^(2*m-j) ∧ ρ u*|jet j P u| ≤ C*|V u|^(m-j)) →
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      ∃ rj pj : ℝ,
        Tendsto (jet j R) l (𝓝 rj) ∧ Tendsto (jet j P) l (𝓝 pj) ∧
        |rj| ≤ C*|Q a|^(2*m-j) ∧ ρ s*|pj| ≤ C*|Q a|^(m-j) := by
  intro a b g Q v V J H E F K l R P ρ jet hOpen
  obtain ⟨_,_,_,_,_,_,tR₁,tR₂,tR₃⟩ :=
    rrF1T2_rightMatchingFields D hΛ he hc hm hs hSeam hD R (Or.inr (Or.inl rfl))
  obtain ⟨_,_,_,_,_,_,tP₁,tP₂,tP₃⟩ :=
    rrF1T2_rightMatchingFields D hΛ he hc hm hs hSeam hD P (Or.inr (Or.inr (Or.inl rfl)))
  change g s = a at hSeam
  have ha : a < 0 := uEps_neg he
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
  have hQ0 : Q a < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)
  have tW (q : ℝ) : Tendsto (fun u => |V u|^q) l (𝓝 (|Q a|^q)) :=
    tV.abs.rpow_const (Or.inl (abs_pos.mpr hQ0.ne).ne')
  have hCurve : MapsTo (fun u => (u,g u)) (Icc s a) D.domainEps := by
    intro u hu
    rw [hD]
    have hMono : StrictMonoOn g (Iic 0) := rr64bW_curveStrictMono hΛ hc
    have hl := hMono.monotoneOn (hsa.trans ha).le (hu.2.trans ha.le) hu.1
    exact ⟨hs.1.trans hu.1,hu.2,hu.2.trans (hSeam ▸ hl),le_rfl⟩
  have hρ : ContinuousOn ρ (Icc s a) :=
    (D.solutionEps.2.2.2.1.continuousOn.comp
      (continuous_id.prodMk hcont).continuousOn hCurve).sqrt
  have tρ : Tendsto ρ l (𝓝 (ρ s)) :=
    ((hρ s ⟨le_rfl,hsa.le⟩).mono Ioc_subset_Icc_self).tendsto
  intro j hj hj'
  have hLim : ∃ rj pj, Tendsto (jet j R) l (𝓝 rj) ∧ Tendsto (jet j P) l (𝓝 pj) := by
    interval_cases j
    · exact ⟨_,_,by simpa only [jet,iteratedDerivWithin_one] using tR₁,
        by simpa only [jet,iteratedDerivWithin_one] using tP₁⟩
    · exact ⟨_,_,tR₂,tP₂⟩
    · exact ⟨_,_,tR₃,tP₃⟩
  obtain ⟨rj,pj,tr,tp⟩ := hLim
  exact ⟨rj,pj,tr,tp,le_of_tendsto_of_tendsto tr.abs ((tW (2*m-j)).const_mul C)
    (haMem.mono fun u hu => (hOpen u hu j hj hj').1),
    le_of_tendsto_of_tendsto (tρ.mul tp.abs) ((tW (m-j)).const_mul C)
      (haMem.mono fun u hu => (hOpen u hu j hj hj').2)⟩

end CriticalCollapse.RrChainC
