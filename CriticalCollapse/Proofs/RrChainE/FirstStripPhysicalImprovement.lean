module

public import CriticalCollapse.Proofs.RrChainE.FirstStripPhysicalEnergy
public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangleRestriction
public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangleImprovement

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set RiiEps DoubleNull MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.4–2.9).
Apply the energy improvement on the prescribed first-strip triangle. The
pointwise source coefficients and curve flux bounds are inputs to this
analytic step. The matching inverse identifies every slice of the
bootstrap energy with its corresponding triangle in the strip. -/
theorem rr64c1_improvePhysicalTriangle {n : ℕ} (hn : 4 ≤ n) {Λ eta B₁ B₂ L : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta₁ : eta ≤ 1)
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hL : 0 ≤ L) :
    ∃ U₀ ∈ Ioc (0 : ℝ) 1, ∀ {uIn eps : ℝ}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ},
    0 < eps → eps ≤ 1/16 →
    uIn < sourceConeCutoff eps → |uIn| ≤ U₀ →
    let c := Elem.b0c n
    let D := firstStripSourceDomain n Λ uIn eps
    IsDoubleNullSolution 3 Λ D O r phi →
    IsDoubleNullSolution 3 Λ D OE rE phiE →
    (∀ q ∈ D, 0 < r q ∧ 0 < rE q ∧ 0 ≤ partialV D rE q) →
    ∀ p ∈ D,
      let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
      let b := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
      let s := Function.invFunOn t (Icc p.1 b)
      let T := (Icc p.1 b ×ˢ Icc (t p.1) (t b)) ∩ {q | t q.1 ≤ q.2}
      let a := c^2
      let ae := (NCData.cEps c eps)^2
      let mu := fun W : ℝ => ((1-a)/(1-ae))*|W|^(2*(n : ℝ)*(ae-a))
      let P := fun q => mu q.2*partialV D phiE q-(1-eps)*partialV D phi q
      let Q := fun q => partialU D phiE q-(1-eps)*partialU D phi q
      let au := fun q => partialU D rE q/rE q
      let bv := fun q => mu q.2*(partialV D rE q/rE q)
      let bu := fun q => partialV D rE q/rE q
      let G := fun q => -(1-eps)*
        ((au q-partialU D r q/r q)*partialV D phi q+(bv q-partialV D r q/r q)*partialU D phi q)
      let e₁ := 2-(8*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta
      let e₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta
      let theta := eta/(40*(n : ℝ))
      let d₁ := a^2+2*a-1-4*theta
      let d₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*theta
      let F₂ := fun q => -(1-eps)*((bu q-partialV D r q/r q)*partialU D phi q)
      let F₃ := fun q => -(1-eps)*((au q*(mu q.2)⁻¹-partialU D r q/r q)*partialV D phi q)
      (∀ q ∈ T,
        |-au q-1/(|q.1|)| ≤ L*|q.1|^(a-theta) ∧
        |bv q| ≤ L*(|q.2|^(2*(n : ℝ)-1)+|q.1|^(a+2))/|q.1| ∧
        |au q*(mu q.2)⁻¹| ≤ L*|q.1|^(-1 : ℝ)) →
      (∀ q ∈ T,
        |G q| ≤ L*|eps| *(|q.1|^(a-theta)*
          (|q.2|^((n : ℝ)-1)*|q.1|^(-1/2 : ℝ)+|q.1|^(a+1))+
          |q.1|^(-2-theta)*(|q.2|^(2*(n : ℝ)-1)+|q.1|^(a+2))) ∧
        |F₂ q| ≤ L*|eps| *|q.2|^(-2*(n : ℝ)*theta)*
          (|q.2|^(2*(n : ℝ)-1)*|q.1|^(-2-theta)+|q.1|^(a-theta)) ∧
        |F₃ q| ≤ L*|eps| *|q.2|^(-2*(n : ℝ)*theta)*
          (|q.2|^((n : ℝ)-1)*|q.1|^(-3/2-theta)+|q.1|^(a-theta))) →
      (∫ y in t p.1..t b, (P (s y,y))^2) ≤ B₁*eps^2*|p.1|^d₁ →
      (∫ x in p.1..b, |x|^a*(Q (x,t x))^2) ≤ B₂*eps^2*|p.1|^d₂ →
      (∫ y in t p.1..t b, (P (p.1,y))^2)+(∫ q in T, (P q)^2/|q.1|) ≤
        (8*B₁)*eps^2*|p.1|^d₁ →
      (∀ q ∈ T,
        (∫ x in q.1..Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) q.2,
          |x|^a*(Q (x,q.2))^2) ≤ (4*B₂)*eps^2*|q.1|^d₂) →
      t b = p.2 ∧
      (∫ y in t p.1..t b, (P (p.1,y))^2)+(∫ q in T, (P q)^2/|q.1|) ≤
        ((8*B₁)/2)*eps^2*|p.1|^d₁ ∧
      (∫ x in p.1..b, |x|^a*(Q (x,t b))^2) ≤ ((4*B₂)/2)*eps^2*|p.1|^d₂ ∧
      (∫ y in t p.1..t b, (P (p.1,y))^2)+(∫ q in T, (P q)^2/|q.1|) ≤
        ((8*B₁)/2)*eps^2*|p.1|^e₁ ∧
      (∫ x in p.1..b, |x|^a*(Q (x,t b))^2) ≤ ((4*B₂)/2)*eps^2*|p.1|^e₂ := by
  have hc : (Elem.b0c n)^2 = 1-1/(2*(n : ℝ)) := Elem.b0Par_c_sq n hn
  obtain ⟨K,hK,k,hk,hWidths⟩ := rr64c1_triangleCurveWidths hn hΛ
  obtain ⟨U₀,hU₀,improve⟩ := rr64c1_triangleImprovement hn heta heta₁ hK hk hB₁ hB₂ hL
  refine ⟨U₀,hU₀,?_⟩
  intro uIn eps O r phi OE rE phiE he he₁ hIn huIn c D hSol hSolE hR p hp
    t b s T a ae mu P Q au bv bu G e₁ e₂ theta d₁ d₂ F₂ F₃ hCoeffs hForcing hFluxP hFluxQ hBootP hBootQ
  let H := fun q => -au q*(mu q.2)⁻¹*P q-(1-eps)*
        ((au q*(mu q.2)⁻¹-partialU D r q/r q)*partialV D phi q+
          (bu q-partialV D r q/r q)*partialU D phi q)
  have heLt : eps < 1 := he₁.trans_lt (by norm_num)
  have hn₀ : 0 < n := by omega
  have hcE : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr heLt).ne' (Elem.b0Par_c_pos n hn).ne'
  obtain ⟨hub,hbEnd,hAt,hSub,hClosure,_⟩ := rr64c1_energyDomain hn hΛ he heLt hIn p hp
  have hEndNeg : sourceConeCutoff eps < 0 := Elem.uEps_neg he
  have hb : b < 0 := hbEnd.trans_lt hEndNeg
  have hpNeg := hub.trans_lt hb
  have hpIn : uIn ≤ p.1 := hp.1
  have huInNeg := hIn.trans hEndNeg
  have hpAbs : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hpNeg,abs_of_neg huInNeg]
    linarith only [hpIn]
  obtain ⟨htc,hsc,hends,hs,ht,hJ,hOrder,_⟩ :=
    rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hub hb
  have hBneg : t b < 0 := hJ (right_mem_Icc.mpr hends)
  have hpLo : -1 ≤ p.1 := by
    have h := hpAbs.trans (huIn.trans hU₀.2)
    rw [abs_of_neg hpNeg] at h
    linarith only [h]
  obtain ⟨hWidth,hSlice⟩ := hWidths he he₁ hpLo hub hbEnd
  obtain ⟨_,_,_,hsFull,htFull,_,hOrdFull,_⟩ :=
    rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hIn.le hEndNeg
  have hLocal : MonotoneOn t (Icc p.1 b) := by
    intro x _ z hz hxz
    exact (rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hxz (hz.2.trans_lt hb)).2.2.1
  have hBoundQ (y : ℝ) (hy : y ∈ Icc (t p.1) (t b)) :
      (∫ x in p.1..s y, |x|^a*(Q (x,y))^2) ≤ (4*B₂)*eps^2*|p.1|^d₂ := by
    have hPair : (p.1,y) ∈ T := ⟨⟨⟨le_rfl,hub⟩,hy⟩,hy.1⟩
    have hMem := hs hy
    have hPre : y ∈ t '' Icc p.1 b := by
      rwa [htc.continuousOn.image_Icc_of_monotoneOn hub hLocal]
    have hPreFull : y ∈ t '' Icc uIn (sourceConeCutoff eps) :=
      image_mono (Icc_subset_Icc hpIn hbEnd) hPre
    have hfMem : y ∈ Icc (t uIn) (t (sourceConeCutoff eps)) := by
      obtain ⟨z,hz,rfl⟩ := hPreFull
      exact htFull hz
    let f := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) y
    have hsf : s y ≤ f :=
      (hOrdFull (s y) (Icc_subset_Icc hpIn hbEnd hMem) y hfMem).1
        (Function.invFunOn_eq hPre).le
    have hfHi : f ≤ b := by
      change f ≤ Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
      rw [← hAt]
      exact (hOrdFull f (hsFull hfMem) (t b) (htFull ⟨hpIn.trans hub,hbEnd⟩)).1
        (by change t (Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) y) ≤ t b
            simpa only [Function.invFunOn_eq hPreFull] using hy.2)
    have hfs : f ≤ s y := (hOrder f ⟨hMem.1.trans hsf,hfHi⟩ y hy).1
      (Function.invFunOn_eq hPreFull).le
    have hSame : s y = Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) y :=
      le_antisymm hsf hfs
    rw [hSame]
    exact hBootQ (p.1,y) hPair
  have hc₁ := (Elem.b0Par_c_sq_mem n hn).1.2
  have hce₁ : ae < 1 := by
    dsimp only [ae]
    rw [NCData.cEps,mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg c)
      (pow_le_one₀ (sub_nonneg.mpr heLt.le) (sub_le_self 1 he.le))).trans_lt hc₁
  have hFactor : ∀ W < 0, 0 < mu W ∧ DifferentiableAt ℝ mu W :=
    (rr64c1_chartFactorInV (eps := eps) hn₀ hc₁ hce₁).1
  have hr (q : ℝ × ℝ) (hq : q ∈ T) : r q ≠ 0 := (hR q (hSub hq)).1.ne'
  have hrE (q : ℝ × ℝ) (hq : q ∈ T) : rE q ≠ 0 := (hR q (hSub hq)).2.1.ne'
  have hm (q : ℝ × ℝ) (hq : q ∈ T) := hFactor q.2 (hJ hq.1.2)
  obtain ⟨hP,hQ,hau,hbv,hbu,hG,hH,_,_⟩ :=
    rr64c1_sourceEnergySlices (eps := eps) hSol hSolE hSub hClosure hr hrE
      (fun q hq => (hm q hq).1.ne') (fun q hq => (hm q hq).2.differentiableWithinAt)
  have hmuC : ContinuousOn (fun q : ℝ × ℝ => mu q.2) T :=
    fun q hq => (hm q hq).2.continuousAt.comp continuous_snd.continuousAt |>.continuousWithinAt
  have hmuI := hmuC.inv₀ (fun q hq => (hm q hq).1.ne')
  have hRad : ContDiffOn ℝ 2 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hPhi : ContDiffOn ℝ 2 phi D := hSol.2.2.2.2.1.of_le (by norm_num)
  have hU := (contDiffOn_partialU (n := 1) hPhi hSol.2.1).continuousOn.mono hSub
  have hV := (contDiffOn_partialV (n := 1) hPhi hSol.2.1).continuousOn.mono hSub
  have hAr := ((contDiffOn_partialU (n := 1) hRad hSol.2.1).continuousOn.mono hSub).div
    (hRad.continuousOn.mono hSub) hr
  have hBr := ((contDiffOn_partialV (n := 1) hRad hSol.2.1).continuousOn.mono hSub).div
    (hRad.continuousOn.mono hSub) hr
  have hF₂ : ContinuousOn F₂ T := ((hbu.sub hBr).mul hU).const_mul (-(1-eps))
  have hF₃ : ContinuousOn F₃ T := (((hau.mul hmuI).sub hAr).mul hV).const_mul (-(1-eps))
  have hDrift : ContinuousOn (fun q => -au q-1/(|q.1|)) T :=
    hau.neg.sub (continuousOn_const.div continuous_fst.abs.continuousOn
      (fun q hq => (abs_pos.mpr (hq.1.1.2.trans_lt hb).ne).ne'))
  have hCoef (q : ℝ × ℝ) (hq : q ∈ T) :
      |-au q-1/(|q.1|)| ≤ L*|q.1|^(a-theta) ∧
      |bv q| ≤ L*(|q.2|^(2*(n : ℝ)-1)+|q.1|^(a+2))/|q.1| ∧
      |H q| ≤ L*|q.1|^(-1 : ℝ)*|P q|+|F₂ q|+|F₃ q| := by
    obtain ⟨hd,hv,hu⟩ := hCoeffs q hq
    refine ⟨hd,hv,?_⟩
    rw [show H q = (-(au q*(mu q.2)⁻¹)*P q+F₂ q)+F₃ q by dsimp [H,F₂,F₃]; ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
    rw [abs_mul,abs_neg]
    exact add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) le_rfl
  have hDiss : (∫ q in T, (P q)^2/|q.1|) ≤ (8*B₁)*eps^2*|p.1|^d₁ := by
    have hNonneg : 0 ≤ ∫ y in t p.1..t b, (P (p.1,y))^2 :=
      intervalIntegral.integral_nonneg hends (fun _ _ => sq_nonneg _)
    exact (le_add_of_nonneg_left hNonneg).trans hBootP
  obtain ⟨hEnergyP,hEnergyQ⟩ :=
    rr64c1_prescribedSourceEnergy hΛ hcE hn₀ hub hb hc₁ hce₁ hSol hSolE hSub hClosure
      (fun q hq => hR q (hSub hq))
  simp only [← hc] at improve
  obtain ⟨hImprovedP,hImprovedQ⟩ := improve hub hb hends hBneg (hpAbs.trans huIn) hWidth hsc htc
    (fun y hy => ⟨hs hy, (hSlice y hy).trans_eq (abs_of_neg ((hs hy).2.trans_lt hb)).symm⟩)
    (fun _ hx => ht hx) hOrder hP hQ hDrift hbv hG hH hF₂ hF₃ hCoef hForcing
    hFluxP hFluxQ hDiss hBoundQ hEnergyP hEnergyQ
  have hRange : |p.1| ∈ Ioc (0 : ℝ) 1 :=
    ⟨abs_pos.mpr hpNeg.ne,(hpAbs.trans huIn).trans hU₀.2⟩
  obtain ⟨hpWeight,hqWeight⟩ := rr64c1_printedEnergyWeights hn hc heta.le hRange
  have hPrintedP : |p.1|^d₁ ≤ |p.1|^e₁ := by
    simpa only [d₁,a,c,theta,e₁,show (Elem.b0c n)^4 = ((Elem.b0c n)^2)^2 by ring]
      using hpWeight
  exact ⟨hAt,hImprovedP,hImprovedQ,
    hImprovedP.trans (mul_le_mul_of_nonneg_left hPrintedP (by positivity)),
    hImprovedQ.trans (mul_le_mul_of_nonneg_left hqWeight (by positivity))⟩

end CriticalCollapse.RrChainE
