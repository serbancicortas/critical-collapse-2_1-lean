module

public import CriticalCollapse.Proofs.RrChainA.ParameterLayer
public import CriticalCollapse.Proofs.RrChainA.SourceOutgoingChart
public import CriticalCollapse.Proofs.RrChainA.SourceUniformity
public import CriticalCollapse.Proofs.RrChainA.SourceWeightSums

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294 GammaCe Ri211

/-- Graph node RR-P (P63-65-RERUNS L83–176, correction C6):
the source parameter, curve, chart and compact-uniformity estimates.
The cone and parameter cutoffs are chosen after eta. The epsilon cutoff
can then be intersected with the standing later-strip cutoff without
changing any coefficient or reselecting eta. -/
theorem rrP_source {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : 0 < η) :
    ∃ U > 0, U ≤ 1 ∧ ∃ B > 0, ∃ κ > 0, ∃ Kchart > 0, ∃ eBase > 0,
    ∀ eps5 : ℝ, 0 < eps5 →
    let e := min eBase eps5
    0 < e ∧ e ≤ eps5 ∧
    e ≤ 1/(200*(n : ℝ)^2) ∧ e ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) ∧
    (∀ x t : ℝ, 0 < x → x ≤ 1 → 0 < t → t ≤ 1 →
      Real.log (1/x) ≤ (Real.exp 1*t)⁻¹*x^(-t) ∧
      ∀ a b : ℝ, |x^a-x^b| ≤ |a-b| * Real.log (1/x) * max (x^a) (x^b)) ∧
    (∀ y t : ℝ, 1 ≤ y → 0 < t → t ≤ 1 → 1+Real.log y ≤ t⁻¹*y^t) ∧
    (∀ x M : ℝ, |x| ≤ M → |Real.exp x-1| ≤ Real.exp M*|x|) ∧
    (∀ c eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ e →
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
    (∀ x W : ℝ, |uEnd| ≤ x → x ≤ 1 → 0 ≤ W → W ≤ 1 →
      x^(a+2)+W^(2*(n : ℝ)-1) ≤ x^(ae+2)+W^((2*(n : ℝ)-1)*(1-eps)^2) ∧
      x^(ae+2)+W^((2*(n : ℝ)-1)*(1-eps)^2) ≤ 64*(x^(a+2)+W^(2*(n : ℝ)-1))) ∧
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
        B*(|p.1|^(a+2)+|p.2|^(2*(n : ℝ)-1)))) ∧
    (∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*n) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ, 0 < eps → eps ≤ e →
    uIn ≤ uEps eps → ∀ V0 : ℝ, 0 ≤ V0 →
    ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
      (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps) (epsilonVSeam n c Λ eps) V0),
    let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
    HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
        D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
    let a := uEps eps
    let VC := epsilonVSeam n c Λ eps
    let J := Icc VC 0
    let g := fun V => E.OmegaSq (a,V)/partialV E.domain E.radius (a,V)
    let w := tildeV eps (c^2) |a| g
    let inv := inverseV w VC
    let I := Icc (w VC) 0
    let ell := fun x => Real.log (g (inv x))
    let normal := fun x => E.OmegaEpsSq (a,inv x)/derivWithin w J (inv x)
    (∀ V ∈ J,
      derivWithin w J V = (2*|a|^(c^2)/g V)^(eps*(2-eps)) ∧
      derivWithin w J V ∈ Icc κ Kchart ∧
      κ*|V| ≤ |w V| ∧ |w V| ≤ Kchart*|V| ∧
      E.OmegaEpsSq (a,V)/derivWithin w J V =
        |a|^(-(c^2)*eps*(2-eps))*E.OmegaSq (a,V) ∧
      derivWithin (fun t => Real.log (E.OmegaEpsSq (a,t))) J V =
        derivWithin (fun t => Real.log (E.OmegaSq (a,t))) J V -
          eps*(2-eps)*derivWithin (fun t => Real.log (g t)) J V) ∧
    (∀ x ∈ I,
      0 < derivWithin inv I x ∧ derivWithin inv I x ≤ κ⁻¹ ∧
      0 ≤ derivWithin ell I x ∧
      derivWithin (fun y => Real.log (normal y)) I x =
        derivWithin inv I x * partialV E.domain (fun q => Real.log (E.OmegaSq q)) (a,inv x) ∧
      derivWithin (derivWithin inv I) I x =
        eps*(2-eps)*derivWithin inv I x*derivWithin ell I x ∧
      derivWithin (derivWithin (derivWithin inv I) I) I x =
        eps*(2-eps)*derivWithin inv I x*
          (eps*(2-eps)*(derivWithin ell I x)^2 + derivWithin (derivWithin ell I) I x) ∧
      |derivWithin (derivWithin inv I) I x| ≤
        2*κ⁻¹*eps*derivWithin ell I x ∧
      |derivWithin (derivWithin (derivWithin inv I) I) I x| ≤
        2*κ⁻¹*(eps*|derivWithin (derivWithin ell I) I x| +
          2*eps^2*(derivWithin ell I x)^2))) ∧
    (∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      let S := rrCompactParameters c (zEps c 0) e
      (∀ C m : ℝ × ℝ × ℝ → ℝ, ContinuousOn C S → ContinuousOn m S →
        (∀ p ∈ S, 0 < m p) →
        ∃ M ≥ 1, ∃ delta > 0, ∃ U0 > 0, U0 ≤ 1 ∧
          ∀ p ∈ S, |C p| ≤ M ∧ delta ≤ m p ∧
            ∀ t ∈ Icc (0 : ℝ) U0, |C p| *t^(m p) ≤ 1/2) ∧
      (∀ a m : ℝ × ℝ × ℝ → ℝ, ContinuousOn a S → (∀ p ∈ S, a p ≠ 1) →
        ContinuousOn m S → (∀ p ∈ S, 0 < m p) →
        let C := fun p : ℝ × ℝ × ℝ =>
          1+|Λ|^(1/p.1^2)+|Λ|^(-1/p.1^2)+(4 : ℝ)^p.2.1+|1-a p|⁻¹
        ContinuousOn C S ∧
        ∃ M ≥ 1, ∃ delta > 0, ∃ U0 > 0, U0 ≤ 1 ∧
          ∀ p ∈ S, C p ≤ M ∧ delta ≤ m p ∧
            ∀ t ∈ Icc (0 : ℝ) U0, C p*t^(m p) ≤ 1/2)) := by
  obtain ⟨UP,hUP,hUP1,B,hB,e0,he0,hCap,hP4,hLog,hLogY,hExp,HP⟩ :=
    rrP_sourceParameterLayer hn hΛ hη
  obtain ⟨UC,hUC,κ,hκ,Kchart,hKchart,HC⟩ := rrP_sourceOutgoingChart n hn Λ hΛ
  let U := min UP UC
  refine ⟨U,lt_min hUP hUC,(min_le_left _ _).trans hUP1,B,hB,κ,hκ,Kchart,hKchart,e0,he0,?_⟩
  intro eps5 h5 e
  have he : 0 < e := lt_min he0 h5
  have he' : e ≤ e0 := min_le_left _ _
  have he16 : e ≤ 1/16 := by
    apply he'.trans (hP4.trans _)
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [abs_nonneg (Real.log (|Λ|)/Real.log 4)]
  refine ⟨he,min_le_right _ _,he'.trans hCap,he'.trans hP4,hLog,hLogY,hExp,?_,?_,?_⟩
  · intro c eps hc heps hep uEnd a ae K Ke
    obtain ⟨hT,hPow,hCut,hParam,hCoeff,hEnd,hV,Hcone⟩ := HP c eps hc heps (hep.trans he')
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨hT,hPow,hCut,hParam,hCoeff,hEnd,hV,?_,?_⟩
    · intro x W hx hx1 hW hW1
      exact rrP_sourceWeightSums (rrP_sourceParameterBounds hn hc).2.le heps
        (hep.trans he16) hx hx1 hW hW1 (by linarith)
    intro uIn huIn
    exact Hcone uIn ⟨(neg_le_neg (min_le_left UP UC)).trans huIn.1,huIn.2⟩
  · intro c hc uIn huIn eps heps hep hu V0 hV0 D E
    exact HC c hc uIn ⟨(neg_le_neg (min_le_right UP UC)).trans huIn.1,huIn.2⟩
      eps heps (hep.trans he16) hu V0 hV0 D E
  · intro c hc S
    obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
    have hcne : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
    exact ⟨fun C m hC hm hmpos =>
        rrP_compactUniformity hc1 he.le (he16.trans (by norm_num)) C m hC hm hmpos,
      fun _ _ ha ha1 hm hmpos =>
        rrP_sourceUniformity hcne hc1 hΛ he.le (he16.trans_lt (by norm_num)) ha ha1 hm hmpos⟩

end CriticalCollapse.RrChainA
