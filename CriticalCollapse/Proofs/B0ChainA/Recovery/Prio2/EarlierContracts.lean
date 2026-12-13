module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.LapseV
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.LapseU
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.RadiusSecond
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.ScalarTraceLimit
public import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.DuPhiSource

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

open Set Filter Topology

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-u: the entire predecessor conclusion,
including every identity, estimate and extension, on the same actual source. -/
theorem lapseU_contract (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      0 < C ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let l := fun q => Real.log (O q)
          partialU (regionIIV n c Λ uIn) l p = partialU (regionIIV n c Λ uIn) l (p.1, coordV n (vCurve c Λ p.1)) +
            ∫ W in coordV n (vCurve c Λ p.1)..p.2,
              (Λ / 2) * O (p.1, W) - partialU (regionIIV n c Λ uIn) Φ (p.1, W) * partialV (regionIIV n c Λ uIn) Φ (p.1, W) ∧
          |partialU (regionIIV n c Λ uIn) l p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
        ∃ F : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          EqOn F (partialU ((regionIIV n c Λ uIn)) (fun p => Real.log (O p)))
            ((regionIIV n c Λ uIn)) := by
  obtain ⟨U,hU,C,hC,HH⟩ := mainPropositionRegionII_lapseFirstDerivativeU n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve R O Φ
  have H := HH c hc uIn huIn Ω2 r φ hSol hData hCurve
  refine ⟨hC,?_,H.2.2⟩
  intro p hp
  exact ⟨H.1 p hp,H.2.1 p hp⟩

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V: the entire predecessor conclusion,
including every identity, estimate and extension, on the same actual source. -/
theorem lapseV_contract (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      0 < C ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let l := fun q => Real.log (O q)
          let uC := uCurve c Λ (-|p.2| ^ (2 * n))
          partialV (regionIIV n c Λ uIn) l p = partialV (regionIIV n c Λ uIn) l (uC, p.2) +
            ∫ t in uC..p.1, (Λ / 2) * O (t, p.2) - partialU (regionIIV n c Λ uIn) Φ (t, p.2) * partialV (regionIIV n c Λ uIn) Φ (t, p.2) ∧
          |partialV (regionIIV n c Λ uIn) l p| + |partialV (regionIIV n c Λ uIn) l (uC, p.2)| ≤
            C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (n - 1) * |uC| ^ (-1 / 2 : ℝ))) ∧
        (∀ p ∈ regionI c Λ uIn,
          Real.log ((2 * (n : ℝ)) * |p.2| ^ (c ^ 2) * Ω2 p) =
            4 * c ^ 2 * Real.log (1 + Real.sqrt (p.2 / p.1)) +
              (Real.log (Ω2 p) - Real.log (GarfExact.lapse c p)) +
              Real.log (2 * (n : ℝ) * (4 : ℝ) ^ (-2 * c ^ 2) * |p.1| ^ (c ^ 2)) ∧
          |partialV (regionI c Λ uIn)
              (fun q => Real.log ((2 * (n : ℝ)) * |q.2| ^ (c ^ 2) * Ω2 q)) p| ≤
            C * |p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-1 / 2 : ℝ)) ∧
        ∃ F : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          EqOn F (partialV ((regionIIV n c Λ uIn)) (fun p => Real.log (O p)))
            ((regionIIV n c Λ uIn)) := by
  obtain ⟨U,hU,C,hC,HH⟩ := mainPropositionRegionII_lapseFirstDerivativeV n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve R O Φ
  have H := HH c hc uIn huIn Ω2 r φ hSol hData hCurve
  refine ⟨hC,?_,?_,H.2.2.2⟩
  · intro p hp
    refine ⟨H.1 p hp,?_⟩
    simpa only [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, neg_div] using H.2.2.1 p hp
  · intro p hp
    have hcB := Phia285.canonicalParameter_bounds hn hc
    have hp0 : p ∈ GarfExact.D0 :=
      ⟨hp.2.2.1,hp.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hp.2.1)⟩
    have HH := H.2.1 p hp
    rw [GarfProv.lapse_eq c hp0] at HH
    simpa only [neg_div] using HH

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r: the entire predecessor conclusion,
including every identity, estimate and extension, on the same actual source. -/
theorem radiusSecond_contract (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      0 < C ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) R) p| ≤ C *
            (|p.1| ^ (2*c^2+3) + |p.1| ^ (c^2+2) * |p.2| ^ ((n:ℝ)-1) *
              |uCurve c Λ (-|p.2| ^ (2*n))| ^ (-1/2 : ℝ) + |p.2| ^ (2*(n:ℝ)-2)) ∧
          |partialU (regionIIV n c Λ uIn) (partialU (regionIIV n c Λ uIn) R) p| ≤ C * |p.1|) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) R)) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialU (regionIIV n c Λ uIn) R)) (regionIIV n c Λ uIn) := by
  obtain ⟨U,hU,C,hC,HH⟩ := mainPropositionRegionII_dV2RAndDu2R n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve R O Φ
  have H := HH c hc uIn huIn Ω2 r φ hSol hData hCurve
  refine ⟨hC,?_,?_⟩
  · intro p hp
    simpa only [mul_assoc,neg_div] using H.1 p hp
  · obtain ⟨F,G,hF,eF,hG,eG⟩ := H.2
    exact ⟨F,G,hF,hG,eF,eG⟩

/-- Graph node P:main-proposition-region-ii#dV-phi-first-derivatives: the entire predecessor conclusion,
including every identity, estimate and extension, on the same actual source. -/
theorem scalarFirst_contract (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      0 < C ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          Real.sqrt (R p) * partialV (regionIIV n c Λ uIn) Φ p = Real.sqrt (R (uC,p.2)) * partialV (regionIIV n c Λ uIn) Φ (uC,p.2) -
            ∫ t in uC..p.1, (1 / (2 * Real.sqrt (R (t,p.2)))) * partialV (regionIIV n c Λ uIn) R (t,p.2) * partialU (regionIIV n c Λ uIn) Φ (t,p.2) ∧
          |partialV (regionIIV n c Λ uIn) Φ p| ≤ C * (|p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-1/2 : ℝ) + |p.1| ^ (c^2+1)) ∧
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ) p| ≤ C * (|p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-3/2 : ℝ) + |p.1| ^ (c^2))) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) Φ) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ)) (regionIIV n c Λ uIn) := by
  obtain ⟨U,hU,C,hC,HH⟩ := RiiOwnerB.dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve R O Φ
  have H := HH c hc uIn huIn Ω2 r φ hSol hData hCurve
  refine ⟨hC,?_,?_⟩
  · intro p hp
    exact ⟨H.1 p hp,by simpa only [neg_div] using H.2.1 p hp⟩
  · obtain ⟨F,G,hF,eF,hG,eG⟩ := H.2.2
    exact ⟨F,G,hF,hG,eF,eG⟩

/-- Graph node P:main-proposition-region-ii#dV2-phi: the entire predecessor conclusion,
including every identity, estimate and extension, on the same actual source. -/
theorem scalarSecond_contract (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      0 < C ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (R q) * partialV (regionIIV n c Λ uIn) Φ q) p =
            partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (R q) * partialV (regionIIV n c Λ uIn) Φ q) (uC,p.2) -
              ∫ t in uC..p.1, partialV (regionIIV n c Λ uIn)
                (fun q => (1/(2*Real.sqrt (R q))) * partialV (regionIIV n c Λ uIn) R q * partialU (regionIIV n c Λ uIn) Φ q) (t,p.2) ∧
          |partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (R q) * partialV (regionIIV n c Λ uIn) Φ q) (uC,p.2)| ≤ C * |p.2| ^ ((n:ℝ)-2) ∧
          |Real.sqrt (R p) * partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ) p| ≤ C *
            (|p.2| ^ ((n:ℝ)-2) + |p.1| ^ (2*c^2+5/2)) ∧
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ)) p| ≤ C *
            (|p.1| ^ (-3/2 : ℝ) * |p.2| ^ ((n:ℝ)-2) + |p.1| ^ (2*c^2+1))) ∧
        Tendsto (fun V : ℝ => partialV ((regionIIV n c Λ uIn))
          (fun q => Real.sqrt (R q) * partialV ((regionIIV n c Λ uIn)) Φ q)
            (uCurve c Λ (-|V| ^ (2*n)), V)) (𝓝[<] 0) (𝓝 0) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ)) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ))) (regionIIV n c Λ uIn) := by
  obtain ⟨U,hU,C,hC,HH⟩ := mainPropositionRegionII_dV2Phi n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve R O Φ
  have H := HH c hc uIn huIn Ω2 r φ hSol hData hCurve
  refine ⟨hC,?_,?_,?_⟩
  · intro p hp
    exact ⟨H.1 p hp,H.2.1 p hp,by simpa only [neg_div] using H.2.2.2.1 p hp⟩
  · obtain ⟨T,hT,eT,zT⟩ := H.2.2.1
    exact trace_limit_of_zero_extension hn hc hΛ huIn.2 hT eT zT
  · obtain ⟨F,G,hF,eF,hG,eG⟩ := H.2.2.2.2
    exact ⟨F,G,hF,hG,eF,eG⟩

/-- Graph node RII-DUPHI: the entire predecessor conclusion,
including every identity, estimate and extension, on the same actual source. -/
theorem duPhi_contract (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      0 < C ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      |partialU (regionIIV n c Λ uIn) Φ p - c/(|p.1|)| ≤ C*|p.1|^(1-alphaC c)) ∧
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialU (regionIIV n c Λ uIn) Φ) (regionIIV n c Λ uIn) ∧
      ∀ p ∈ coneC0Minus uIn, |F p - c/(|p.1|)| ≤ C*|p.1|^(1-alphaC c) := by
  obtain ⟨U,hU,C,hC,HH⟩ := RiiOwnerB.riiDuphi_of_centerData n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve R O Φ
  have H := HH c hc uIn huIn Ω2 r φ hSol hData hCurve
  exact H

end CriticalCollapse.B0ChainARecovery.Prio2
