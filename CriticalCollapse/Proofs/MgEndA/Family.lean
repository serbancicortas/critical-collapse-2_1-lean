module

public import CriticalCollapse.Proofs.MgEndA.ApplicationSource

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology Asymptotics B0 DoubleNull Elem CextO

section
variable (uIn V0 κ CE CG : ℕ → ℝ → ℝ)
variable (Ω2 r φ Ωminus rminus φminus e0 e1 : ℕ → ℝ → ℝ × ℝ → ℝ)
variable (hParams : ∀ n, 4 ≤ n → ∀ L, 0 < L → uIn n L < 0 ∧ 0 < V0 n L)
variable
    (hB0Sol : ∀ n, 4 ≤ n → ∀ L, 0 < L →

      IsDoubleNullSolution 3 (-L) (b0P n (uIn n L) (V0 n L)) (Ω2 n L) (r n L) (φ n L) ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n (Ω2 n L)) (b0D (uIn n L)) ∧
        ContDiffOn ℝ k (fun p => (r n L) (toUV n p)) (b0D (uIn n L)) ∧
        ContDiffOn ℝ k (fun p => (φ n L) (toUV n p)) (b0D (uIn n L))) ∧
      ∀ u ∈ Ico (uIn n L) 0,
        (r n L) (u, b0VGamma n u) = 0 ∧
        hawkingMass (-L) (b0P n (uIn n L) (V0 n L)) (Ω2 n L) (r n L) (u, b0VGamma n u) = 0 ∧
        (φ n L) (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n (uIn n L) (V0 n L)) (r n L) (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0Extpos : ∀ n, 4 ≤ n → ∀ L, 0 < L →
 ∀ p ∈ regionExt (uIn n L) (V0 n L),
      (κ n L) / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt (uIn n L) (V0 n L)) (r n L) p ∧
      0 < (κ n L) / 4 * |p.1| ^ (b0c n ^ 2 + 2))
    (hB0In51 : ∀ n, 4 ≤ n → ∀ L, 0 < L →

      IsDoubleNullSolution 3 (-L) (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (Ω2 n L) (r n L) (φ n L) ∧
      (∀ u ∈ Ico (uIn n L) 0,
        (Ω2 n L) (u, 0) = (Ωminus n L) (u, 0) ∧ (r n L) (u, 0) = (rminus n L) (u, 0) ∧ (φ n L) (u, 0) = (φminus n L) (u, 0)) ∧
      (∀ p ∈ (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)),
            (CE n L)⁻¹ * |Real.log (-p.1)| ≤ |(φ n L) p| ∧ |(φ n L) p| ≤ (CE n L) * |Real.log (-p.1)| ∧
            (CE n L)⁻¹ * |p.1|⁻¹ ≤ |partialU (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (φ n L) p| ∧ |partialU (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (φ n L) p| ≤ (CE n L) * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)))^[j] (φ n L)) p| ≤ (CE n L) * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)))^[j - 1] (partialU (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (partialV (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (φ n L)))) p| ≤
                (CE n L) * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1)) ∧
            |(r n L) p - -p.1 / 2| ≤ (CE n L) * |p.1| ^ ((b0c n) ^ 2 + 2) ∧
            |partialU (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (r n L) p + 1 / 2| ≤ (CE n L) * |p.1| ^ ((b0c n) ^ 2 + 1) ∧
            |partialV (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (r n L) p - (κ n L) / 2 * |p.1| ^ ((b0c n) ^ 2 + 2)| ≤
              (CE n L) * (|p.1| ^ ((b0c n) ^ 2 + 2) * |p.1| ^ (2 - (b0alpha n))) ∧
            (∀ i : ℕ, i ≤ 3 + 1 →
              |((partialV (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)))^[i] (r n L)) p| ≤ (CE n L) * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1) + 1)) ∧
            |partialU (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (r n L) p| ≤ (CE n L) ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
              |((partialV (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)))^[i - 1] (partialU (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (partialV (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (r n L)))) p| ≤
                (CE n L) * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (CE n L)⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ (Ω2 n L) p ∧ (Ω2 n L) p ≤ (CE n L) * |p.1| ^ ((b0c n) ^ 2) ∧
            |partialU (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (Ω2 n L) p| ≤ (CE n L) * |p.1| ^ ((b0c n) ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)))^[j] (fun q => Real.log ((Ω2 n L) q))) p| ≤ (CE n L) * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)))^[j - 1] (partialU (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (partialV (Ico (uIn n L) 0 ×ˢ Icc 0 (V0 n L)) (fun q => Real.log ((Ω2 n L) q))))) p| ≤
                (CE n L) * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1))))
    (hGammaBackgroundExterior : ∀ n, 4 ≤ n → ∀ L, 0 < L →
 ∀ u ∈ Ico (uIn n L) 0, ∀ V ∈ Icc 0 (V0 n L),
      physicalGamma (b0P n (uIn n L) (V0 n L)) (Ω2 n L) (r n L) (u,V) =
        physicalGamma (b0P n (uIn n L) (V0 n L)) (Ω2 n L) (r n L) (u,0) * (1+(e0 n L) (u,V)) ∧
      |(e0 n L) (u,V)| ≤ (CG n L) * V * |u| ^ (b0c n^2+1) ∧
      physicalGamma (b0P n (uIn n L) (V0 n L)) (Ω2 n L) (r n L) (u,V) =
        (4*(b0c n^2+2)/|(-L)|) * |u|^(-2 : ℝ) * (1+(e1 n L) (u,V)) ∧
      |(e1 n L) (u,V)| ≤ (CG n L) * |u| ^ (2-b0alpha n))

include hParams hB0Sol hB0In51 hGammaBackgroundExterior

/-- Graph node MG-APP#eps1-choice: one largest
positive threshold FUNCTION OF n AND L=|Lambda| for the fixed source families;
all physical predecessor hypotheses retain their complete conclusions. -/
theorem mgApp_eps1_choice_family_of_inputs
    : ∃ ε₁ : ℕ → ℝ → ℝ, ∀ n, 4 ≤ n → ∀ L, 0 < L →
      0 < (ε₁ n L) ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |uEps ε| < |(uIn n L)| ∧ (CG n L)*|uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
        |radiusError (r n L) (V0 n L) ε| ≤ 1/100 ∧
        (2:ℝ)^(ε*(2-ε))*(physicalGamma (b0P n (uIn n L) (V0 n L)) (Ω2 n L) (r n L) (uEps ε,(V0 n L)))^(-ε*(2-ε)) ≤ 129/1600} (ε₁ n L) ∧
      ∀ ε ∈ Ioo 0 (ε₁ n L), uEps ε ∈ Ioo (uIn n L) 0 := by
  classical
  have hc : ∀ n L, 4 ≤ n ∧ 0 < L → ∃ t : ℝ, 0 < t ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |uEps ε| < |(uIn n L)| ∧ (CG n L)*|uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
        |radiusError (r n L) (V0 n L) ε| ≤ 1/100 ∧
        (2:ℝ)^(ε*(2-ε))*(physicalGamma (b0P n (uIn n L) (V0 n L)) (Ω2 n L) (r n L) (uEps ε,(V0 n L)))^(-ε*(2-ε)) ≤ 129/1600} t ∧
      ∀ ε ∈ Ioo 0 t, uEps ε ∈ Ioo (uIn n L) 0 := by
    intro n L h
    obtain ⟨hn,hL⟩ := h
    exact mgApp_eps1_sourceChoice_of_inputs (hn := hn) (hΛ := neg_neg_of_pos hL)
      (huIn := (hParams n hn L hL).1) (hV0 := (hParams n hn L hL).2)
      (hB0Sol := hB0Sol n hn L hL) 
      (e0 := e0 n L) (e1 := e1 n L) (hB0In51 := hB0In51 n hn L hL)
      (hGammaBackgroundExterior := hGammaBackgroundExterior n hn L hL)
  let ε₁ := fun n L => if h : 4 ≤ n ∧ 0 < L then Classical.choose (hc n L h) else 1
  refine ⟨ε₁,fun n hn L hL => ?_⟩
  dsimp only [ε₁]
  rw [dite_eq_left ⟨hn,hL⟩]
  exact Classical.choose_spec (hc n L ⟨hn,hL⟩)

include hB0Extpos

/-- Graph node MG-APP-MASS: the same fixed n,L
source families have a largest-threshold function, all endpoint mass clauses,
and the normalized lower-margin limit; no cross-n uniformity is imposed. -/
theorem mgAppMass_family_of_inputs
    : ∃ ε₁ : ℕ → ℝ → ℝ, ∀ n, 4 ≤ n → ∀ L, 0 < L →
      (0 < (ε₁ n L) ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |uEps ε| < |(uIn n L)| ∧ (CG n L)*|uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
        |radiusError (r n L) (V0 n L) ε| ≤ 1/100 ∧
        (2:ℝ)^(ε*(2-ε))*(physicalGamma (b0P n (uIn n L) (V0 n L)) (Ω2 n L) (r n L) (uEps ε,(V0 n L)))^(-ε*(2-ε)) ≤ 129/1600} (ε₁ n L) ∧
      ∀ ε ∈ Ioo 0 (ε₁ n L),
        0 < forwardRadius (r n L) (V0 n L) ε ∧
        ContDiffOn ℝ 3 (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (Icc 0 (forwardRadius (r n L) (V0 n L) ε)) ∧
        |(-L)| * (forwardRadius (r n L) (V0 n L) ε)^2 *
          Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ≤ 1/4 ∧
        Elem.dataMass (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ≤
          1-(7/4)/Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ∧
        Elem.dataMass (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) < 1 ∧
        (7/4)/Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ≤
          1-Elem.dataMass (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ∧
        0 < (7/4:ℝ)/Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε)) ∧ Tendsto (fun ε : ℝ =>
      ((7/4)/Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε)) /
        |uEps ε|^2) (𝓝[>] 0) (𝓝 (7*|(-L)|/(b0c n^2+2))) := by
  classical
  have hc : ∀ n L, 4 ≤ n ∧ 0 < L → ∃ t : ℝ, (0 < t ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |uEps ε| < |(uIn n L)| ∧ (CG n L)*|uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
        |radiusError (r n L) (V0 n L) ε| ≤ 1/100 ∧
        (2:ℝ)^(ε*(2-ε))*(physicalGamma (b0P n (uIn n L) (V0 n L)) (Ω2 n L) (r n L) (uEps ε,(V0 n L)))^(-ε*(2-ε)) ≤ 129/1600} t ∧
      ∀ ε ∈ Ioo 0 t,
        0 < forwardRadius (r n L) (V0 n L) ε ∧
        ContDiffOn ℝ 3 (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (Icc 0 (forwardRadius (r n L) (V0 n L) ε)) ∧
        |(-L)| * (forwardRadius (r n L) (V0 n L) ε)^2 *
          Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ≤ 1/4 ∧
        Elem.dataMass (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ≤
          1-(7/4)/Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ∧
        Elem.dataMass (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) < 1 ∧
        (7/4)/Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ≤
          1-Elem.dataMass (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ∧
        0 < (7/4:ℝ)/Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε)) ∧ Tendsto (fun ε : ℝ =>
      ((7/4)/Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε)) /
        |uEps ε|^2) (𝓝[>] 0) (𝓝 (7*|(-L)|/(b0c n^2+2))) := by
    intro n L h
    obtain ⟨hn,hL⟩ := h
    have hf := mgAppMass_sourceFamily_of_inputs (hn := hn) (hΛ := neg_neg_of_pos hL)
      (huIn := (hParams n hn L hL).1) (hV0 := (hParams n hn L hL).2)
      (hB0Sol := hB0Sol n hn L hL) (hB0Extpos := hB0Extpos n hn L hL)
      (e0 := e0 n L) (e1 := e1 n L) (hB0In51 := hB0In51 n hn L hL)
      (hGammaBackgroundExterior := hGammaBackgroundExterior n hn L hL)
    obtain ⟨t,ht⟩ := hf.1
    exact ⟨t,ht,hf.2⟩
  let ε₁ := fun n L => if h : 4 ≤ n ∧ 0 < L then Classical.choose (hc n L h) else 1
  refine ⟨ε₁,fun n hn L hL => ?_⟩
  dsimp only [ε₁]
  rw [dite_eq_left ⟨hn,hL⟩]
  exact Classical.choose_spec (hc n L ⟨hn,hL⟩)

/-- Graph node MG-APP: for each n,L choose the
largest source threshold BEFORE epsilon, then obtain actual C3 data, the
strict endpoint mass margin and full-triangle maximal C2 developments. The
finite-cone input is the entire frozen predecessor for all its parameters. -/
theorem mgApp_family_of_inputs
    (hMassGapFiniteCone : ∀ (Λ : ℝ), Λ < 0 → ∀ (R : ℝ) (φd : ℝ → ℝ),
      ContDiffOn ℝ 3 φd (Icc 0 R) → ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ R φd D Ω r φ → ∀ v0 ∈ Ioc 0 (2*R),
      hawkingMass Λ D Ω r (0,v0) < 1 → {p ∈ domainOfDependence R | p.2 ≤ v0} ⊆ D)
    : ∃ ε₁ : ℕ → ℝ → ℝ, ∀ n, 4 ≤ n → ∀ L, 0 < L →
      0 < (ε₁ n L) ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |uEps ε| < |(uIn n L)| ∧ (CG n L)*|uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
        |radiusError (r n L) (V0 n L) ε| ≤ 1/100 ∧
        (2:ℝ)^(ε*(2-ε))*(physicalGamma (b0P n (uIn n L) (V0 n L)) (Ω2 n L) (r n L) (uEps ε,(V0 n L)))^(-ε*(2-ε)) ≤ 129/1600} (ε₁ n L) ∧
      ∀ ε ∈ Ioo 0 (ε₁ n L),
        0 < forwardRadius (r n L) (V0 n L) ε ∧
        ContDiffOn ℝ 3 (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (Icc 0 (forwardRadius (r n L) (V0 n L) ε)) ∧
        Elem.dataMass (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ≤
          1-(7/4)/Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ∧
        Elem.dataMass (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) < 1 ∧
        ∀ (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 2 (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) D Ω' r' φ' →
          D = domainOfDependence (forwardRadius (r n L) (V0 n L) ε) := by
  classical
  have hc : ∀ n L, 4 ≤ n ∧ 0 < L → ∃ t : ℝ, 0 < t ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |uEps ε| < |(uIn n L)| ∧ (CG n L)*|uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
        |radiusError (r n L) (V0 n L) ε| ≤ 1/100 ∧
        (2:ℝ)^(ε*(2-ε))*(physicalGamma (b0P n (uIn n L) (V0 n L)) (Ω2 n L) (r n L) (uEps ε,(V0 n L)))^(-ε*(2-ε)) ≤ 129/1600} t ∧
      ∀ ε ∈ Ioo 0 t,
        0 < forwardRadius (r n L) (V0 n L) ε ∧
        ContDiffOn ℝ 3 (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (Icc 0 (forwardRadius (r n L) (V0 n L) ε)) ∧
        Elem.dataMass (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ≤
          1-(7/4)/Elem.dataGamma (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) ∧
        Elem.dataMass (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) (forwardRadius (r n L) (V0 n L) ε) < 1 ∧
        ∀ (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 2 (-L) (forwardRadius (r n L) (V0 n L) ε) (forwardDatum n (r n L) (φ n L) (V0 n L) ε) D Ω' r' φ' →
          D = domainOfDependence (forwardRadius (r n L) (V0 n L) ε) := by
    intro n L h
    obtain ⟨hn,hL⟩ := h
    exact mgApp_source_of_inputs (hn := hn) (hΛ := neg_neg_of_pos hL)
      (huIn := (hParams n hn L hL).1) (hV0 := (hParams n hn L hL).2)
      (hB0Sol := hB0Sol n hn L hL) (hB0Extpos := hB0Extpos n hn L hL)
      (e0 := e0 n L) (e1 := e1 n L) (hB0In51 := hB0In51 n hn L hL)
      (hGammaBackgroundExterior := hGammaBackgroundExterior n hn L hL) (hMassGapFiniteCone := hMassGapFiniteCone)
  let ε₁ := fun n L => if h : 4 ≤ n ∧ 0 < L then Classical.choose (hc n L h) else 1
  refine ⟨ε₁,fun n hn L hL => ?_⟩
  dsimp only [ε₁]
  rw [dite_eq_left ⟨hn,hL⟩]
  exact Classical.choose_spec (hc n L ⟨hn,hL⟩)

end
end CriticalCollapse.MgEndA
