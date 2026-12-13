module

public import CriticalCollapse.Proofs.Ria279.UniformInputsSeven
public import CriticalCollapse.Proofs.Ria279.UniformHigherSeven
public import CriticalCollapse.Proofs.Ria279.UniformThirdSeven
public import CriticalCollapse.Proofs.Ria279.UniformDerivativeOrdersSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull GarfExact Ri211 Riabc272 Rij276
open scoped ContDiff

/-- Graph node RR-63A-U (RR-63A-CLOSE L48–57,L103–142):
the unconditional uniform B19–B25 and manuscript-order third estimates. -/
theorem rr63aU_estimatesHigh7 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ P > 0, ∃ U > 0, U ≤ 1 ∧ ∀ C : ℝ, P ≤ C →
      ∀ c K uIn : ℝ, (c^2,K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ →
      let D := regionK (c^2) K uIn
      let f := fun q => φ q-phi c q
      let G := partialV D (partialV D (partialU D (partialV D (fun q => Real.sqrt (r q)*f q))))
      (∀ p ∈ D,
        |partialV D (partialU D (partialV D (logLapseError Ω c))) p| ≤ C*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        (p.1 = p.2 → partialV D (partialV D (fun q => Real.log (Ω q))) p =
        |Λ|/2+partialV D (partialV D (fun q => Real.log (lapse c q))) p) ∧
        |partialV D (partialV D (fun q => Real.log (Ω q))) p-
        partialV D (partialV D (fun q => Real.log (lapse c q))) p+Λ/2| ≤ C*(|p.1|/|p.2|)^(c^2+1) ∧
        |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ C/|p.2|^2 ∧
        |partialV D (partialV D Ω) p| ≤ C*|p.1|^(c^2)*|p.2|^(-c^2-2) ∧
        |partialV D (partialV D Ω) p-partialV D (partialV D (lapse c)) p| ≤
      C*(|p.1|/|p.2|)^(2*c^2+3/2) ∧
        |partialV D (partialV D (partialV D r)) p| ≤
      C*|p.1|^(c^2+2)*|p.2|^(-c^2-2) ∧
        |partialV D (partialV D (scalarForcing D r c)) p| ≤
      C*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      ((∀ p ∈ D, p.1 < p.2 → |G p| ≤ C*(r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialV D f)) p| ≤ C*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, ∀ a b : ℝ, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        IntervalIntegrable (fun s => G (s,p.2)) volume p.1 p.2 ∧
        (∫ s in a..b, |G (s,p.2)|) ≤ 8*C*Real.sqrt (r p)*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) p| ≤
        C*|p.1|^(c^2)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, partialV D (partialV D (partialV D (logLapseError Ω c))) p =
        -∫ s in p.1..p.2, partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) (s,p.2) ∧
        |partialV D (partialV D (partialV D (logLapseError Ω c))) p| ≤
          C*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ t, (t,t) ∈ D → partialV D (partialV D (partialV D (logLapseError Ω c))) (t,t) = 0) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p-
        partialV D (partialV D (partialV D (fun q => Real.log (lapse c q)))) p| ≤
          C*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ t, (t,t) ∈ D →
        partialU D (partialV D (logLapseError Ω c)) (t,t) = Λ/2 ∧
        partialV D (partialU D (partialV D (logLapseError Ω c))) (t,t) = 0)) ∧
      (∀ p ∈ D,
        |partialU D (partialV D (partialV D (fun q => Real.log (Ω q)))) p-
          partialU D (partialV D (partialV D (fun q => Real.log (lapse c q)))) p| ≤
            C*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        (p.1 < p.2 →
          |partialU D (partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q)))) p| ≤
            C*(r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2))) := by
  obtain ⟨C0,hC03,UI,hUI,hUI1,HI⟩ := rr63aU_inputs7 hn hΛ
  have hC0 : 1 ≤ C0 := by linarith only [hC03]
  have hC00 : 0 < C0 := by linarith only [hC03]
  obtain ⟨PH,hPH,HH⟩ := rr63aU_higher7 Λ C0 hΛ hC0
  obtain ⟨PT,hPT,HT⟩ := rr63aU_third7 Λ C0 hΛ hC0
  let P := 1+C0+PH+PT
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨P,hP,UI,hUI,hUI1,?_⟩
  intro C hPC
  have hCPH : PH ≤ C := by dsimp only [P] at hPC; linarith only [hPC,hC00,hPH,hPT]
  have hCPT : PT ≤ C := by dsimp only [P] at hPC; linarith only [hPC,hC00,hPH,hPT]
  intro c K uIn hparam huIn huCut Ω r φ hs hdata D f G
  have huI : |uIn| ≤ UI := huCut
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
  have H := HH C hCPH c K uIn hpar.1 hpar.2.1 hpar.2.2 huIn hsmall hp1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR
  have S := HT C hCPT c K uIn hpar.1 hpar.2.1 hpar.2.2 huIn hsmall hp1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR
  refine ⟨H,S,?_⟩
  have hOrders := rr63aU_derivativeOrders7 hpar.2.2 huIn hp1 hs hpos hΩ hr hφ
  intro p hp
  refine ⟨?_,?_⟩
  · rw [(hOrders p hp).1]
    exact (H p hp).1
  · intro hlt
    rw [(hOrders p hp).2 hlt]
    exact S.1 p hp hlt

end CriticalCollapse.Ria279
