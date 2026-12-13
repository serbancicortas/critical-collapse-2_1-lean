module

public import CriticalCollapse.Proofs.NonColl.SourceLapse
public import CriticalCollapse.Proofs.NonColl.JetCompatibility

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter CentreExt Loc4 Loc4b Gcc258 LocRi191
open scoped Topology ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(arXiv v1 L.2439--2382 and footnote): construct the prescribed positive
physical lapse and a mixed C3 realization from the smooth normalized
source background alone. The lapse has its complete Ray equation and
uniqueness; all scalar/physical-lapse mixed corner limits through order
3 and radius limits through order 4 agree. Every sufficiently small C4
realization is excluded. No lapse, compatibility, transverse jet or
unproved predecessor conclusion is assumed. -/
theorem nonCollapsingDataDefinition_constructedJetCompatibility
    {a t b Λ c ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hat : a < t) (htb : t < b) (hb : b < 0) (hΛ : Λ < 0)
    (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcs : HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ) :
    ∃ w : ℝ → ℝ, ContDiffOn ℝ 3 w (Icc t b) ∧
      (∀ v ∈ Icc t b, 0 < w v) ∧ w t = 1 ∧
      (∀ v ∈ Icc t b,
        HasDerivWithinAt (fun s => Real.log ((w s)^2))
          ((derivWithin (derivWithin (fun s => r (t,s)) (Icc t b)) (Icc t b) v +
            r (t,v)*((1-ε)*derivWithin (fun s => φ (t,s)) (Icc t b) v)^2) /
              derivWithin (fun s => r (t,s)) (Icc t b) v) (Icc t b) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Icc t b, 0 < other v) → other t = 1 →
        (∀ v ∈ Icc t b,
          HasDerivWithinAt (fun s => Real.log ((other s)^2))
            ((derivWithin (derivWithin (fun s => r (t,s)) (Icc t b)) (Icc t b) v +
              r (t,v)*((1-ε)*derivWithin (fun s => φ (t,s)) (Icc t b) v)^2) /
                derivWithin (fun s => r (t,s)) (Icc t b) v) (Icc t b) v) →
        EqOn other w (Icc t b)) ∧
    ∃ δ ∈ Ioc (0:ℝ) (min (t-a) (b-t)), ∃ W R F : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Geom.kM (t-δ) t (t+δ)) W R F ∧
      HasCenterData (Geom.kM (t-δ) t (t+δ))
        (fun s => (1-ε)*phiCenterLog c s) W R F ∧
      (∀ v ∈ Icc t (t+δ), W (t,v) = (w v)^2 ∧
        R (t,v) = r (t,v) ∧ F (t,v) = (1-ε)*φ (t,v)) ∧
      (∀ i j, i+j ≤ 3 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,t)))) ∧
      (∀ i j, i+j ≤ 3 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,t)))) ∧
      (∀ i j, i+j ≤ 4 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,t)))) ∧
      (∀ η ∈ Ioc (0:ℝ) δ, ¬ ∃ W' R' F' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 4 Λ (Geom.kM (t-η) t (t+η)) W' R' F' ∧
        HasCenterData (Geom.kM (t-η) t (t+η))
          (fun s => (1-ε)*phiCenterLog c s) W' R' F' ∧
        (∀ v ∈ Icc t (t+η), R' (t,v) = r (t,v))) := by
  obtain ⟨w,hw,hwp,hw0,hODE,huniq⟩ :=
    nonCollapsingDataDefinition_sourceLapse (ε := ε) hat htb hΛ hs hcs
  exact ⟨w,hw,hwp,hw0,hODE,huniq,
    nonCollapsingDataDefinition_jetCompatibility hat htb hb hΛ hc hε hε2
      hs hcs hw hwp hw0 hODE⟩

end CriticalCollapse.NonColl
