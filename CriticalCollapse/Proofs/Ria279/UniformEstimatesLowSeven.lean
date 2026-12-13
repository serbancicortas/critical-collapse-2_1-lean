module

public import CriticalCollapse.Proofs.Ria279.UniformInputsSeven
public import CriticalCollapse.Proofs.Ria279.UniformGeometrySeven
public import CriticalCollapse.Proofs.Ria279.UniformC1Seven
public import CriticalCollapse.Proofs.Ria279.UniformLowerSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull GarfExact Ri211 Riabc272 Rij276
open scoped ContDiff

/-- Graph node RR-63A-U (RR-63A-CLOSE L48–57,L103–142):
the unconditional uniform geometric, C1 and lower C2PHI/B15 estimates. -/
theorem rr63aU_estimatesLow7 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C0 ≥ 3, ∃ P > 0, ∃ U > 0, U ≤ 1 ∧
      let CG := 7*C0+8*|Λ| *C0^2
      let A := 4*CG+16*C0
      let B := 4*CG+2*A
      let T := 1+32*C0+4*A+A+B+(4*C0+(3/2)*A)
      ∀ C : ℝ, P ≤ C → ∀ c K uIn : ℝ, (c^2,K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ →
      let D := regionK (c^2) K uIn
      let f := fun q => φ q-phi c q
      let δ := (1-c^2)*(3+2*c^2)/2
      let β := (2-c^2*(c^2+1))/2
      let γ := fun p => Ω p/partialV D r p
      let M := fun q => |partialU D φ q*partialV D f q|+|partialV D (phi c) q*partialU D f q|+(|Λ|/2)*Ω q
      let _G := partialV D (partialV D (partialU D (partialV D (fun q => Real.sqrt (r q)*f q))))
      (∀ p ∈ D,
        |γ p-gamma c p| ≤ C*(|p.1|^β*|gamma c p|) ∧
        C⁻¹*|gamma c p| ≤ |γ p| ∧ |γ p| ≤ C*|gamma c p| ∧
        |r p-radius p| ≤ C*(|p.1|^β*|p.2-p.1|) ∧
        C⁻¹*(|p.1|-|p.2|) ≤ r p ∧ r p ≤ C*(|p.1|-|p.2|) ∧
        |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2) ∧
        |partialV D r p-1/2| ≤ C*|p.1|^(2-c^2*(c^2+1)) ∧
        |partialU D r p+1/2| ≤ C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) ∧
        |r p-radius p| ≤ C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) ∧
        energy D f p ≤ C*(r p*|p.1|^(2*((1-c^2)*(3+2*c^2)/2))) ∧
        |Real.log (γ p)-Real.log (gamma c p)| ≤ C*|p.1|^(2-c^2*(c^2+1)) ∧
        C⁻¹*(|p.1|/|p.2|)^(c^2) ≤ Ω p ∧ Ω p ≤ C*(|p.1|/|p.2|)^(c^2) ∧
        C⁻¹*(|p.1|/|p.2|)^(c^2) ≤ γ p ∧ γ p ≤ C*(|p.1|/|p.2|)^(c^2)) ∧
      (∀ p ∈ D,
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
            (|r (p.1,t)*partialU D Ω (p.1,t)|+|Ω (p.1,t)*partialU D r (p.1,t)|))) ∧
      ((∀ p ∈ D,
        (1/4 ≤ partialV D r p ∧ partialV D r p ≤ 3/4 ∧
        1/4 ≤ -partialU D r p ∧ -partialU D r p ≤ 3/4 ∧
        (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
        2*r p/3 ≤ radius p ∧ radius p ≤ 2*r p) ∧
        |scalarForcing D r c p| ≤ C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
        energy D f p ≤ C*(r p)^5*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 ∧
        |f p| ≤ C*min ((r p)^3*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
        |partialU D f p| ≤ C*min ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        (r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
        |partialV D f p| ≤ C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
        |partialU D (partialV D f) p| ≤ C*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))) ∧
      (∀ p ∈ D,
        |partialU D φ p| ≤ C/|p.1| ∧
        |partialV D φ p| ≤ C*|p.1*p.2|^(-(1:ℝ)/2) ∧
        |partialV D (fun q => Real.log (Ω q)) p| ≤ C/|p.2| ∧
        |partialV D Ω p| ≤ C*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(c^2+1)) ∧
      (∀ p ∈ D,
        |partialV D (scalarForcing D r c) p| ≤ C*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
        C*Real.sqrt (r p)*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialV D (partialV D f) p| ≤ C*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialU D (partialV D (partialV D f)) p| ≤ C*|p.1|^(c^2)*|p.2|^(-c^2-1)) ∧
      (∀ p ∈ D,
        (∀ a b, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        (∫ s in a..b, |partialU D (partialV D (logLapseError Ω c)) (s,p.2)|) ≤
          ∫ s in p.1..p.2, (ribB15Majorant (c^2) Λ C0 T T r) (s,p.2)) ∧
        (∫ s in p.1..p.2, (ribB15Majorant (c^2) Λ C0 T T r) (s,p.2)) ≤ C*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) ∧
        |partialV D (logLapseError Ω c) p| ≤ C*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) ∧
        |logLapseError Ω c p| ≤ C*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2)) ∧
        |Ω p-lapse c p| ≤ C*r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)))) := by
  obtain ⟨C0,hC03,UI,hUI,hUI1,HI⟩ := rr63aU_inputs7 hn hΛ
  have hC0 : 1 ≤ C0 := by linarith only [hC03]
  have hC00 : 0 < C0 := by linarith only [hC03]
  obtain ⟨PG,hPG,UG,hUG,HG⟩ := rr63aU_geometry7 hn hΛ
  obtain ⟨P1,hP1,U1,hU1,H1⟩ := rr63aU_c17 hn hΛ
  obtain ⟨PL,hPL,HL⟩ := rr63aU_lower7 Λ C0 hΛ hC0
  obtain ⟨PB,hPB,HB⟩ := rr63aU_lowerLapseExport7 Λ C0 hΛ hC0
  let P := 1+C0+PG+P1+PL+PB
  have hP : 0 < P := by dsimp only [P]; positivity
  let U := min UI (min UG U1)
  have hU : 0 < U := lt_min hUI (lt_min hUG hU1)
  have hU1' : U ≤ 1 := (min_le_left _ _).trans hUI1
  refine ⟨C0,hC03,P,hP,U,hU,hU1',?_⟩
  intro CG A B T C hPC
  have hCPG : PG ≤ C := by dsimp only [P] at hPC; linarith only [hPC,hC00,hPG,hP1,hPL,hPB]
  have hCP1 : P1 ≤ C := by dsimp only [P] at hPC; linarith only [hPC,hC00,hPG,hP1,hPL,hPB]
  have hCPL : PL ≤ C := by dsimp only [P] at hPC; linarith only [hPC,hC00,hPG,hP1,hPL,hPB]
  have hCPB : PB ≤ C := by dsimp only [P] at hPC; linarith only [hPC,hC00,hPG,hP1,hPL,hPB]
  intro c K uIn hparam huIn huCut Ω r φ hs hdata D f δ β γ M G
  have huI : |uIn| ≤ UI := huCut.trans (min_le_left _ _)
  have huG : |uIn| ≤ UG := huCut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu1 : |uIn| ≤ U1 := huCut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hunit : |uIn| ≤ 1 := huI.trans hUI1
  have hpar := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hpos : ∀ p ∈ D, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    exact lt_of_le_of_ne (hdata.1 p hp).1 (fun he => hlt.ne ((hdata.1 p hp).2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ D → r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  obtain ⟨_,hInputs⟩ := HI c K uIn hparam huIn huI
  obtain ⟨hcut,hsmall,hp1,_,hΩ,hr,hφ,hΓ,hpR,hqR,hrrR,hΩR⟩ := hInputs Ω r φ hs hpos hcentre
  have hφ3 : ContDiffOn ℝ 3 φ D := hφ.of_le (by norm_num)
  have LS := HL C hCPL
  have LC := HB C hCPB
  obtain ⟨L0,L2⟩ := LS c K uIn hpar.1 hpar.2.1 hpar.2.2 huIn hsmall hp1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR
  obtain ⟨L1,L3⟩ := LC c K uIn hpar.1 hpar.2.1 hpar.2.2 huIn hsmall hp1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR
  exact ⟨HG C hCPG c K uIn hparam huIn huG Ω r φ hs hpos hcentre,
    H1 C hCP1 c K uIn hparam huIn hu1 Ω r φ hs hpos hcentre,⟨L0,L1,L2,L3⟩⟩

end CriticalCollapse.Ria279
