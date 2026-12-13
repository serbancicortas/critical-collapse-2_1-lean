module

public import CriticalCollapse.Proofs.MgEndA.MassSource
public import CriticalCollapse.Proofs.LocPos.DataMass

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology Asymptotics B0 DoubleNull Elem CextO

section
variable {n : ℕ} {Λ κ uIn V0 ε : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
variable
    (hB0Sol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ huIn hV0 hB0Sol hB0Extpos


variable {CE CG : ℝ} {Ωminus rminus φminus : ℝ × ℝ → ℝ}
variable (e0 e1 : ℝ × ℝ → ℝ)
variable
    (hB0In51 :
      IsDoubleNullSolution 3 Λ (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 r φ ∧
      (∀ u ∈ Ico uIn 0,
        Ω2 (u, 0) = Ωminus (u, 0) ∧ r (u, 0) = rminus (u, 0) ∧ φ (u, 0) = φminus (u, 0)) ∧
      (∀ p ∈ (Ico uIn 0 ×ˢ Icc 0 V0),
            CE⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE * |Real.log (-p.1)| ∧
            CE⁻¹ * |p.1|⁻¹ ≤ |partialU (Ico uIn 0 ×ˢ Icc 0 V0) φ p| ∧ |partialU (Ico uIn 0 ×ˢ Icc 0 V0) φ p| ≤ CE * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] φ) p| ≤ CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) φ))) p| ≤
                CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1)) ∧
            |r p - -p.1 / 2| ≤ CE * |p.1| ^ ((b0c n) ^ 2 + 2) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) r p + 1 / 2| ≤ CE * |p.1| ^ ((b0c n) ^ 2 + 1) ∧
            |partialV (Ico uIn 0 ×ˢ Icc 0 V0) r p - κ / 2 * |p.1| ^ ((b0c n) ^ 2 + 2)| ≤
              CE * (|p.1| ^ ((b0c n) ^ 2 + 2) * |p.1| ^ (2 - (b0alpha n))) ∧
            (∀ i : ℕ, i ≤ 3 + 1 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[i] r) p| ≤ CE * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1) + 1)) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) r p| ≤ CE ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[i - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) r))) p| ≤
                CE * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            CE⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ CE * |p.1| ^ ((b0c n) ^ 2) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 p| ≤ CE * |p.1| ^ ((b0c n) ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤ CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) (fun q => Real.log (Ω2 q))))) p| ≤
                CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1))))
    (hGammaBackgroundExterior : ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0,
      physicalGamma (b0P n uIn V0) Ω2 r (u,V) =
        physicalGamma (b0P n uIn V0) Ω2 r (u,0) * (1+e0 (u,V)) ∧
      |e0 (u,V)| ≤ CG * V * |u| ^ (b0c n^2+1) ∧
      physicalGamma (b0P n uIn V0) Ω2 r (u,V) =
        (4*(b0c n^2+2)/|Λ|) * |u|^(-2 : ℝ) * (1+e1 (u,V)) ∧
      |e1 (u,V)| ≤ CG * |u| ^ (2-b0alpha n))


include hGammaBackgroundExterior


include hB0In51

/-- Graph node MG-APP: for the largest source
threshold, the ACTUAL forward datum is C3 and has the precise strict mass
margin, and every maximal C2 development fills its whole finite triangle.
The finite-cone predecessor is its FULL frozen statement for all inputs,
not just the endpoint instance or a conclusion fragment. -/
theorem mgApp_source_of_inputs
    (hMassGapFiniteCone : ∀ (Λ : ℝ), Λ < 0 → ∀ (R : ℝ) (φd : ℝ → ℝ),
      ContDiffOn ℝ 3 φd (Icc 0 R) → ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ R φd D Ω r φ → ∀ v0 ∈ Ioc 0 (2*R),
      hawkingMass Λ D Ω r (0,v0) < 1 → {p ∈ domainOfDependence R | p.2 ≤ v0} ⊆ D) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |uEps ε| < |uIn| ∧ CG*|uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
        |radiusError r V0 ε| ≤ 1/100 ∧
        (2:ℝ)^(ε*(2-ε))*(physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V0))^(-ε*(2-ε)) ≤ 129/1600} ε₁ ∧
      ∀ ε ∈ Ioo 0 ε₁,
        0 < forwardRadius r V0 ε ∧
        ContDiffOn ℝ 3 (forwardDatum n r φ V0 ε) (Icc 0 (forwardRadius r V0 ε)) ∧
        Elem.dataMass Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ≤
          1-(7/4)/Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ∧
        Elem.dataMass Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) < 1 ∧
        ∀ (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 2 Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) D Ω' r' φ' →
          D = domainOfDependence (forwardRadius r V0 ε) := by
  have hfamily := mgAppMass_sourceFamily_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos
    e0 e1 hB0In51 hGammaBackgroundExterior
  obtain ⟨ε₁,hε₁,hgreat,hmass⟩ := hfamily.1
  refine ⟨ε₁,hε₁,hgreat,?_⟩
  intro ε hε
  have hh := hmass ε hε
  refine ⟨hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1,?_⟩
  intro D Ω' r' φ' hmax
  let R := forwardRadius r V0 ε
  have hR : 0 < R := hh.1
  have hm := (LocPos.mgDataMass hΛ hh.2.1 hmax.1 (v := 2*R) ⟨by positivity,le_rfl⟩).2.2
  rw [show 2*R/2=R by ring] at hm
  have hinc := hMassGapFiniteCone Λ hΛ R (forwardDatum n r φ V0 ε) hh.2.1 D Ω' r' φ' hmax
    (2*R) ⟨by positivity,le_rfl⟩ (by rw [hm]; exact hh.2.2.2.2.1)
  exact Subset.antisymm hmax.1.2.1 (fun p hp => hinc ⟨hp,hp.2.2⟩)

end
end CriticalCollapse.MgEndA
