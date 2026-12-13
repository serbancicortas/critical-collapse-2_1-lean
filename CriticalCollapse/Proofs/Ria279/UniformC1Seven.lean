module

public import CriticalCollapse.Proofs.Rij276.Root

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- Graph node RR-63A-U, uniform C1 and null majorants
(RR-63A-CLOSE L186–260): the landed full RR-63A-C1 package permits
one common coefficient enlarged before every admissible parameter and field;
its source integrands and subinterval majorants are preserved literally. -/
theorem rr63aU_c17 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ P > 0, ∃ U > 0, ∀ C : ℝ, P ≤ C → ∀ c K uIn : ℝ,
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
            (|r (p.1,t)*partialU D Ω (p.1,t)|+|Ω (p.1,t)*partialU D r (p.1,t)|))  := by
  obtain ⟨P,hP,U,hU,H⟩ := rr63aC1 hn hΛ
  refine ⟨P,hP,U,hU,?_⟩
  intro C hPC c K uIn hparam huIn huCut Ω r φ hs hpos hcentre D f δ M p hp
  have HH := H c K uIn hparam huIn huCut Ω r φ hs hpos hcentre p hp
  have hr : 0 ≤ r p := by
    by_cases he : p.1 = p.2
    · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      rw [ep,(hcentre p.1 (ep ▸ hp)).1]
    · exact (hpos p hp (lt_of_le_of_ne hp.2.2.1 he)).le
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (HH.1).trans (by gcongr)
  · exact (HH.2.1).trans (by gcongr)
  · intro hlt
    have hh := HH.2.2.1 hlt
    exact ⟨hh.1,hh.2.trans (by gcongr)⟩
  · exact (HH.2.2.2.1).trans (by gcongr)
  · exact (HH.2.2.2.2.1).trans (by gcongr)
  · exact (HH.2.2.2.2.2.1).trans (by gcongr)
  · exact (HH.2.2.2.2.2.2.1).trans (by gcongr)
  · exact (HH.2.2.2.2.2.2.2.1).trans (by gcongr)
  · exact (HH.2.2.2.2.2.2.2.2.1).trans (by gcongr)
  · exact (HH.2.2.2.2.2.2.2.2.2.1).trans (by gcongr)
  · exact (HH.2.2.2.2.2.2.2.2.2.2.1).trans (by gcongr)
  · exact (HH.2.2.2.2.2.2.2.2.2.2.2.1).trans (by gcongr)
  · exact (HH.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (by gcongr)
  · exact HH.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact HH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact HH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact HH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end CriticalCollapse.Ria279
