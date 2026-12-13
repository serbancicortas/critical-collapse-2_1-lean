module

public import CriticalCollapse.Proofs.Rij276.UniformOffCentre
public import CriticalCollapse.Proofs.Rij276.CentreValues
public import CriticalCollapse.Proofs.Rij276.WeightedMajorants

@[expose] public section
namespace CriticalCollapse.Rij276
open Set MeasureTheory Ri211 Riabc272 GarfExact

/-- Graph node RR-63A-C1 (RR-63A-CLOSE L186–260): the complete
uniform C1 chain, in source order, with all quantitative bounds on the
closed Region I domain and all actual nonnegative null majorants retained.
The weighted wave identity and its r^(-1/2) mixed majorant are stated on
their intrinsic positive-radius domain. The first weighted derivatives,
scalar/lapse estimates and pure radius estimates include Gamma.
C and U depend only on n and |Lambda| and precede every family parameter. -/
theorem rr63aC1 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∀ c K uIn : ℝ,
      (c^2,K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ →
      (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p) →
      (∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
        partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
        φ (t,t) = phiCenterLog c t) →
      let D := regionK (c^2) K uIn
      let f := fun q => φ q-phi c q
      let δ := (1-c^2)*(3+2*c^2)/2
      let M := fun q => |partialU D φ q*partialV D f q|+|partialV D (phi c) q*partialU D f q|+(|Λ|/2)*Ω q
      ∀ p ∈ D,
        |f p| ≤ C*r p*|p.1|^δ ∧
        |scalarForcing D r c p| ≤ C*r p*(|p.1|/|p.2|)^(c^2) ∧
        (p.1 < p.2 →
          partialU D (partialV D (weightedScalar r φ c)) p =
            scalarForcing D r c p/(2*Real.sqrt (r p)) +
            (Λ/4)*f p*Real.sqrt (r p)*Ω p - f p*partialU D r p*partialV D r p/(4*r p*Real.sqrt (r p)) ∧
          |partialU D (partialV D (weightedScalar r φ c)) p| ≤
            C*(Real.sqrt (r p)*(|p.1|/|p.2|)^(c^2)+|p.1|^δ/Real.sqrt (r p))) ∧
        |partialU D (weightedScalar r φ c) p| ≤ C*Real.sqrt (r p)*|p.1|^δ ∧
        |partialV D (weightedScalar r φ c) p| ≤
          C*Real.sqrt (r p)*(|p.1| *(|p.1|/|p.2|)^(c^2)+|p.1|^δ) ∧
        |partialU D f p| ≤ C*|p.1|^δ ∧
        |partialV D f p| ≤ C*(|p.1| *(|p.1|/|p.2|)^(c^2)+|p.1|^δ) ∧
        |partialV D (logLapseError Ω c) p| ≤ C*|p.1|^δ*Real.sqrt (|p.1|/|p.2|) ∧
        |partialU D (logLapseError Ω c) p| ≤ C*|p.1|^δ ∧
        |partialV D Ω p| ≤ C*(|p.1|/|p.2|)^(c^2)/|p.2| ∧
        |partialU D Ω p| ≤ C*(|p.1|/|p.2|)^(c^2)/|p.1| ∧
        |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(c^2+1) ∧
        |partialU D (partialU D r) p| ≤ C*|p.1| ∧
        |f p| ≤ ∫ t in p.1..p.2, |partialV D f (p.1,t)| ∧
        |partialV D (weightedScalar r φ c) p| ≤ ∫ s in p.1..p.2,
          (2*radiusConstant Λ (c^2)*Real.sqrt (r p)*(|p.1|/|p.2|)^(c^2)+
            2*weightedConstant Λ (c^2) K*|p.1|^δ*(p.2-s)^(-(1:ℝ)/2)) ∧
        |partialU D (weightedScalar r φ c) p| ≤ ∫ t in p.1..p.2,
          (2*radiusConstant Λ (c^2)*Real.sqrt (r p)*(|p.1|/|t|)^(c^2)+
            2*weightedConstant Λ (c^2) K*|p.1|^δ*(t-p.1)^(-(1:ℝ)/2)) ∧
        (|partialV D (logLapseError Ω c) p| ≤ ∫ s in p.1..p.2, M (s,p.2) ∧
          |partialU D (logLapseError Ω c) p| ≤ ∫ t in p.1..p.2, M (p.1,t) ∧
          |partialV D (partialV D r) p| ≤ (|Λ|/2)*∫ s in p.1..p.2,
            (|r (s,p.2)*partialV D Ω (s,p.2)|+|Ω (s,p.2)*partialV D r (s,p.2)|) ∧
          |partialU D (partialU D r) p| ≤ (|Λ|/2)*∫ t in p.1..p.2,
            (|r (p.1,t)*partialU D Ω (p.1,t)|+|Ω (p.1,t)*partialU D r (p.1,t)|)) := by
  obtain ⟨C,hC,U₁,hU₁,hOff⟩ := rr63aC1_offCentre hn hΛ
  obtain ⟨_,_,U₂,hU₂,hCut⟩ := rr63aC1_uniform_constants hn hΛ
  refine ⟨C,hC,min U₁ U₂,lt_min hU₁ hU₂,?_⟩
  intro c K uIn hparam huIn huCut Ω r φ hs hpos hcentre D f δ M p hp
  have hpar := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hcut := (huCut.trans (min_le_right U₁ U₂)).trans (hCut (c^2,K) hparam).2.2.2.2.2.2.2.2.2.2.2
  have hcutOff := huCut.trans (min_le_left U₁ U₂)
  have hC0I := (rr63aC1_c0 hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p hp).1
  by_cases he : p.1 = p.2
  · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
    have ht : p.1 ∈ Ico uIn 0 := ⟨hp.1,hp.2.1⟩
    obtain ⟨f0,F0,Wu0,Wv0,fu0,fv0,lu0,lv0,du0,dv0,ruu0,rvv0⟩ :=
      rr63aC1_centreValues hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p.1 ht
    have hr0 : r p = 0 := by rw [ep]; exact (hcentre p.1 (by rwa [← ep])).1
    have hno : ¬ p.1 < p.2 := by linarith only [he]
    have hf0 : f p = 0 := by rw [ep]; exact f0
    have hF0 : scalarForcing D r c p = 0 := by rw [ep]; exact F0
    have hWu0 : partialU D (weightedScalar r φ c) p = 0 := by rw [ep]; exact Wu0
    have hWv0 : partialV D (weightedScalar r φ c) p = 0 := by rw [ep]; exact Wv0
    have hfu0 : partialU D f p = 0 := by rw [ep]; exact fu0
    have hfv0 : partialV D f p = 0 := by rw [ep]; exact fv0
    have hlu0 : partialU D (logLapseError Ω c) p = 0 := by rw [ep]; exact lu0
    have hlv0 : partialV D (logLapseError Ω c) p = 0 := by rw [ep]; exact lv0
    have hdu0 : partialU D Ω p = 0 := by rw [ep]; exact du0
    have hdv0 : partialV D Ω p = 0 := by rw [ep]; exact dv0
    have hruu0 : partialU D (partialU D r) p = 0 := by rw [ep]; exact ruu0
    have hrvv0 : partialV D (partialV D r) p = 0 := by rw [ep]; exact rvv0
    refine ⟨?_,?_,fun h => (hno h).elim,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hC0I,?_,?_,?_,?_,?_,?_⟩
    all_goals simp only [← he, intervalIntegral.integral_same, hf0,hF0,hWu0,hWv0,hfu0,hfv0,hlu0,hlv0,hdu0,hdv0,hruu0,hrvv0,abs_zero,hr0,Real.sqrt_zero,zero_mul,mul_zero]
    all_goals positivity
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hp.2.2.1 he
    obtain ⟨h0,hF,hEq,hMix,hWu,hWv,hfu,hfv,hLv,hLu,hDv,hDu,hRv,hRu⟩ :=
      hOff c K uIn hparam huIn hcutOff Ω r φ hs hpos hcentre p hp hlt
    obtain ⟨hWIv,hWIu⟩ := rr63aC1_weightedNullMajorants hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p hp hlt
    obtain ⟨hLIv,hLIu⟩ := rr63aC1_lapseIntegrals hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p hp hlt
    obtain ⟨hRIv,hRIu⟩ := rr63aC1_radiusIntegrals hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hcentre p hp hlt
    exact ⟨h0,hF,fun _ => ⟨hEq,hMix⟩,hWu,hWv,hfu,hfv,hLv,hLu,hDv,hDu,hRv,hRu,hC0I,
      hWIv,hWIu,hLIv,hLIu,hRIv,hRIu⟩

end CriticalCollapse.Rij276
