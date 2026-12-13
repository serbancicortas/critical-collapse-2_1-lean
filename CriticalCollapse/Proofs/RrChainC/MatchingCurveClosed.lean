module

public import CriticalCollapse.Proofs.RrChainC.MatchingCurveJets
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveRightLapseBounds
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveRightMatterBounds

@[expose] public section
namespace CriticalCollapse.RrChainC

open Filter Set Elem NCData GammaCe Ri211 Ria279 Rrx294 RrChainA RrChainB
open scoped Topology

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM §3.4, T2).
The actual matching-curve rows in the two charts, including the
third-lapse leading term, hold with common inherited cutoffs.
The normalized right seam traces preserve the same weights as the
open-side rows on this very development. -/
theorem rrF1T2_matchingCurveClosed {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ η ∈ Ioc (0 : ℝ) 1,
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) 0,
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let b := epsilonSeam c Λ eps
    let ce := cEps c eps
    let m := firstStripIndex c eps
    let G := regionIEps uIn a c Λ eps
    ∃ D : NonCollapsingSolutionData a b eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0/4) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      let Q := fun v : ℝ => -|v|^(1/(2*m))
      let v := outgoingPowerInverse m
      let H := fun t => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,t))
      let E := fun t => if Q a < t then H (v t) else H (v (Q a))
      let F := renormalizedV E (Q b)
      (∀ u ∈ Icc uIn a,
        let p := (u,vCurveEps c Λ eps u)
        let l := if a < p.2 then a else u
        let V := Q p.2
        let J := Icc (Q l) V
        let K := Icc (F (Q l)) (F V)
        let w := Function.invFunOn F J
        let L := fun t => Real.log ((2*m*|t|^(2*m-1)*D.OmegaEpsSq (u,v t))*Real.exp (-E t))
        let R := fun t => D.radiusEps (u,v t)
        let P := fun t => D.phiEps (u,v t)
        let h₁ := derivWithin E J V
        let h₂ := iteratedDerivWithin 2 E J V
        let X := |u|
        let W := |V|
        let lead := 4*ce^2*iteratedDerivWithin 3
          (fun t => Real.log (1+|t|^m*X^(-1/2:ℝ))) J V
        p ∈ G ∧
        |derivWithin (L ∘ w) K (F V)| ≤ C*X^(-1/2:ℝ)*W^(m-1) ∧
        |iteratedDerivWithin 2 L J V| ≤ C*X^(-1/2:ℝ)*W^(m-2) ∧
        |iteratedDerivWithin 3 L J V-lead| ≤ C*W^(m-2) ∧
        |iteratedDerivWithin 3 (L ∘ w) K (F V)-Real.exp (-3*E V)*lead| ≤
          C*X^(-1/2:ℝ)*W^(m-2) ∧
        (∀ f : ℝ → ℝ, (f = L ∨ f = R ∨ f = P) →
          derivWithin (f ∘ w) K (F V) = Real.exp (-E V)*derivWithin f J V ∧
          iteratedDerivWithin 2 (f ∘ w) K (F V) =
            Real.exp (-2*E V)*(iteratedDerivWithin 2 f J V-h₁*derivWithin f J V) ∧
          iteratedDerivWithin 3 (f ∘ w) K (F V) =
            Real.exp (-3*E V)*(iteratedDerivWithin 3 f J V-
              3*h₁*iteratedDerivWithin 2 f J V+(2*h₁^2-h₂)*derivWithin f J V)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (R ∘ w) K (F V)| ≤ C*W^(2*m-j) ∧
          Real.sqrt (D.radiusEps p)*|iteratedDerivWithin j (P ∘ w) K (F V)| ≤ C*W^(m-j))) ∧
      (∀ s ∈ Icc uIn a, vCurveEps c Λ eps s = a →
        let g := vCurveEps c Λ eps
        let V := Q ∘ g
        let I := Icc (Q a) (Q b)
        let J := fun u => Icc (Q a) (V u)
        let K := fun u => Icc (F (Q a)) (F (V u))
        let l := 𝓝[Ioc s a] s
        let L := fun u t => Real.log ((2*m*|t|^(2*m-1)*D.OmegaEpsSq (u,v t))*Real.exp (-E t))
        let M := fun u t => Real.log (1+|t|^m*|u|^(-1/2:ℝ))
        let R := fun u t => D.radiusEps (u,v t)
        let P := fun u t => D.phiEps (u,v t)
        let Lhat := fun u => L u ∘ Function.invFunOn F (J u)
        let lead := fun u => 4*ce^2 * iteratedDerivWithin 3 (M u) (J u) (V u)
        let jet := fun (j : ℕ) (f : ℝ → ℝ → ℝ) u =>
          iteratedDerivWithin j (f u ∘ Function.invFunOn F (J u)) (K u) (F (V u))
        (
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
            |g₃-Real.exp (-3*E (Q a))*model| ≤ C*|s|^(-1/2:ℝ)*|Q a|^(m-2)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          ∃ rj pj : ℝ,
            Tendsto (jet j R) l (𝓝 rj) ∧ Tendsto (jet j P) l (𝓝 pj) ∧
            |rj| ≤ C*|Q a|^(2*m-j) ∧
            Real.sqrt (D.radiusEps (s,g s))*|pj| ≤ C*|Q a|^(m-j))) := by
  intro η hη
  obtain ⟨U,hU,e,he,C,hC,sourceRows⟩ := rrF1T2_matchingCurveJets hn hΛ η hη
  refine ⟨U,hU,min e (1/16),lt_min he (by norm_num),C,hC,?_⟩
  intro c hc uIn huIn eps hε a b ce m G
  have he' : eps ∈ Ioo 0 (min e (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have he₁ : eps ≤ 1/16 := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨D,hDB,hDG,hDC,hDE,hRows⟩ := sourceRows c hc uIn huIn eps he'
  refine ⟨D,hDB,hDG,hDC,hDE,?_⟩
  intro Q v H E F
  refine ⟨hRows,?_⟩
  intro s hs hSeam g V I J K l L M R P Lhat lead jet
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := rrP_parameterShifts hc0 hc1 hε.1.le he₁
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hPar.2.2.2.1])
  have hm : 0 < m := div_pos one_pos (by linarith only [hPar.2.2.2.2.1,hc1])
  have ha : a < 0 := uEps_neg hε.1
  have hS : g s = a := hSeam
  have hRight (u : ℝ) (hu : u ∈ Ioc s a) : a < g u := by
    rw [← hS]
    exact (rr64bW_curveStrictMono hΛ hce) (hs.2.trans ha.le) (hu.2.trans ha.le) hu.1
  have hRange (u : ℝ) (hu : u ∈ Ioc s a) : u ∈ Icc uIn a :=
    ⟨hs.1.trans hu.1.le,hu.2⟩
  refine ⟨rrF1T2_rightMatchingLapseBounds D hΛ hε.1 hce hm hs hSeam hDG ?_,
    rrF1T2_rightMatchingMatterBounds D hΛ hε.1 hce hm hs hSeam hDG ?_⟩
  · intro u hu
    obtain ⟨_,b₁,b₂,b₃,b₄,_,_⟩ := hRows u (hRange u hu)
    have hr : uEps eps < vCurveEps c Λ eps u := hRight u hu
    exact ⟨by simpa only [ite_eq_left hr, m, Function.comp_apply] using b₁,
      by simpa only [ite_eq_left hr, m, Function.comp_apply] using b₂,
      by simpa only [ite_eq_left hr, m, Function.comp_apply] using b₃,
      by simpa only [ite_eq_left hr, m, Function.comp_apply] using b₄⟩
  · intro u hu j hj hj'
    have bounds := (hRows u (hRange u hu)).2.2.2.2.2.2 j hj hj'
    have hr : uEps eps < vCurveEps c Λ eps u := hRight u hu
    simpa only [ite_eq_left hr, m, Function.comp_apply] using bounds

end CriticalCollapse.RrChainC
