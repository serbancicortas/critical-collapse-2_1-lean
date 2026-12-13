module

public import CriticalCollapse.Proofs.Prio7.SourceC2Differences
public import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe

/-- RR-63-DC2 (RR-63D-C2 §2.4). Put the I2 absorption threshold
inside the uniform cone cutoff, using the fixed source value of c². -/
private theorem absorptionCutoff {n : ℕ} (hn : 4 ≤ n) {T : ℝ} (hT : 0 < T) :
    ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*T) := by
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  have hx1 : x < 1 := (div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ))).2 (by linarith)
  have hpow : 0 < 2-x*(x+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0 < x+2 by positivity)]
  obtain ⟨U,hU,H⟩ := LocRi191.improveA3_small_rpow T _ hT.le hpow
  refine ⟨U,hU,?_⟩
  intro c hc uIn hu
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hSmall := H |uIn| ⟨abs_nonneg _,hAbs⟩
  rw [hc]
  apply (le_div_iff₀ (show 0 < 2*T by positivity)).2
  nlinarith only [hSmall]

/-- Graph node RR-63-DC2 (RR-63D-C2 §§3.5–3.8 and 5.1–5.2).
The six C² difference estimates on the same prescribed fields, with
one uniform constant on a cutoff chosen to satisfy the I2 absorption condition. -/
theorem rr63Dc2_sourceContractOnCutoff {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ uRR > 0, ∃ epsRR > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let f := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      ∀ p ∈ D,
        |partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p| ≤
          C*eps*theta⁻¹*S.radius p/|p.2| *|p.1/p.2|^(c^2+theta) ∧
        |partialV D (partialV D f) p| ≤
          C*eps*theta⁻¹^2*S.radius p*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
        |partialU D (partialV D (partialV D f)) p| ≤
          C*eps*theta⁻¹^2*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
        |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*S.radius p*
          |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) ∧
        |partialU D (partialV D (partialV D dr)) p| ≤ C*eps*theta⁻¹*|p.1/p.2|^(c^2+1+theta) ∧
        |partialU D (partialU D dr) p| ≤ C*eps*theta⁻¹*|p.1| := by
  intro theta
  obtain ⟨C,hC,T,hT,U,hU,e,he,H⟩ := rr63Dc2_sourceContract hn hL heta
  obtain ⟨US,hUS,HS⟩ := absorptionCutoff hn hT
  refine ⟨C,hC,min U US,lt_min hU hUS,e,he,?_⟩
  intro c hc uIn hu
  have huC : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U US)).trans hu.1,hu.2⟩
  have huS : uIn ∈ Ico (-US) 0 :=
    ⟨(neg_le_neg (min_le_right U US)).trans hu.1,hu.2⟩
  exact H c hc uIn huC (HS c hc uIn huS)

/-- Graph node RR-63-DC2 (RR-63D-C2 §§3.5–3.8 and 5.1–5.2).
Apply the full difference estimate to the constructed source family.
The background identifications and the non-collapsing development
come from the completed Region I construction. -/
theorem rr63Dc2_constructedSourceContractOnCutoff {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ uRR > 0, ∃ epsRR > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∃ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
        S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn ∧
        S.domainEps = regionIEps uIn (uEps eps) c L eps ∧
        EqOn S.OmegaSq (MiscBGB.bgSourceLapse hn hL uIn) S.domain ∧
        EqOn S.radius (MiscBGB.bgSourceRadius hn hL uIn) S.domain ∧
        EqOn S.phi (fun p => (c/b0c n)*MiscBGB.bgSourceScalar hn hL uIn p) S.domain ∧
        HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
        HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps ∧
        let D := S.domainEps
        let f := scalarDifference S.phi S.phiEps eps
        let dr := radiusDifference S.radius S.radiusEps
        ∀ p ∈ D,
          |partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p| ≤
            C*eps*theta⁻¹*S.radius p/|p.2| *|p.1/p.2|^(c^2+theta) ∧
          |partialV D (partialV D f) p| ≤
            C*eps*theta⁻¹^2*S.radius p*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
          |partialU D (partialV D (partialV D f)) p| ≤
            C*eps*theta⁻¹^2*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
          |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*S.radius p*
            |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) ∧
          |partialU D (partialV D (partialV D dr)) p| ≤ C*eps*theta⁻¹*|p.1/p.2|^(c^2+1+theta) ∧
          |partialU D (partialU D dr) p| ≤ C*eps*theta⁻¹*|p.1| := by
  intro theta
  obtain ⟨C,hC,T,hT,U,hU,e,he,H⟩ := rr63Dc2_constructedSourceContract hn hL heta
  obtain ⟨US,hUS,HS⟩ := absorptionCutoff hn hT
  refine ⟨C,hC,min U US,lt_min hU hUS,e,he,?_⟩
  intro c hc uIn hu
  have huC : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U US)).trans hu.1,hu.2⟩
  have huS : uIn ∈ Ico (-US) 0 :=
    ⟨(neg_le_neg (min_le_right U US)).trans hu.1,hu.2⟩
  exact H c hc uIn huC (HS c hc uIn huS)

end CriticalCollapse.Prio7
