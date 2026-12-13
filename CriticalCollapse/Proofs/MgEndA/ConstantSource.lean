module

public import CriticalCollapse.Proofs.MgEndA.GammaSource
public import CriticalCollapse.Proofs.MgEndA.RadiusError
public import CriticalCollapse.Proofs.MgEndA.FactorRate
public import CriticalCollapse.Proofs.Mgapp295.Epsilon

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

include hB0In51 hGammaBackgroundExterior

omit hn hΛ hB0Sol hB0Extpos hGammaBackgroundExterior in
/-- Graph node MG-APP-MASS#constant-estimate:
project H5 INSIDE the proof from the FULL B0-IN51 conclusion, including E1,
E1-prime and every H1-H13 row, and derive the exact source radius error. -/
theorem mgAppMass_sourceRadius_of_inputs :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      forwardRadius r V0 ε = |uEps ε|/2 * (1+radiusError r V0 ε) ∧
      |radiusError r V0 ε| ≤ (2*CE) * |uEps ε|^(b0c n^2+1) := by
  have hin : ∀ᶠ ε : ℝ in 𝓝[>] 0, uEps ε ∈ Ico uIn 0 :=
    (bn01_tendsto_zero.eventually (Ioo_mem_nhdsLT huIn)).mono (fun _ h => ⟨h.1.le,h.2⟩)
  filter_upwards [hin] with ε hε
  have hrows := hB0In51.2.2 (uEps ε,V0) ⟨hε,⟨hV0.le,le_rfl⟩⟩
  have hR := hrows.2.2.2.2.2.2.1
  have hR' : |forwardRadius r V0 ε + uEps ε/2| ≤ CE * |uEps ε|^(b0c n^2+2) := by
    simpa only [forwardRadius,neg_div,sub_neg_eq_add] using hR
  exact mgAppMass_radiusRelative hε.2 hR'

/-- Graph node MG-APP-MASS#constant-estimate:
the complete physical inputs give the exact product expansion, background
bound 3.1, the full factor limit and O(epsilon) rate, the negative-power
decomposition and the final quarter bound for the ACTUAL model datum. -/
theorem mgAppMass_constantSource_of_inputs :
    let g := fun ε => physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V0)
    Tendsto (fun ε : ℝ => (2:ℝ)^(ε*(2-ε))*(g ε)^(-ε*(2-ε)))
      (𝓝[>] 0) (𝓝 (1/16:ℝ)) ∧
    ((fun ε : ℝ => 16*((2:ℝ)^(ε*(2-ε))*(g ε)^(-ε*(2-ε)))-1)
      =O[𝓝[>] 0] (fun ε : ℝ => ε)) ∧
    Tendsto (fun ε : ℝ => (2:ℝ)^(ε*(2-ε))) (𝓝[>] 0) (𝓝 1) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |Λ| * (forwardRadius r V0 ε)^2*g ε =
        (b0c n^2+2)*(1+radiusError r V0 ε)^2*(1+e1 (uEps ε,V0)) ∧
      |Λ| * (forwardRadius r V0 ε)^2*g ε ≤ 31/10 ∧
      (g ε)^(-ε*(2-ε)) = |uEps ε|^(4*ε) * |uEps ε|^(-2*ε^2) *
        (4*(b0c n^2+2)/|Λ|)^(-ε*(2-ε)) * (1+e1 (uEps ε,V0))^(-ε*(2-ε)) ∧
      |Λ| * (forwardRadius r V0 ε)^2*
        Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) =
        (|Λ| * (forwardRadius r V0 ε)^2*g ε)*((2:ℝ)^(ε*(2-ε))*(g ε)^(-ε*(2-ε))) ∧
      |Λ| * (forwardRadius r V0 ε)^2*
        Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ≤ 1/4 := by
  let g := fun ε => physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V0)
  have hR := mgAppMass_sourceRadius_of_inputs huIn hV0 hB0In51
  have hG := mgAppMass_gammaAsymptotics_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos
    e0 e1 hGammaBackgroundExterior
  have hGb : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      g ε = (4*(b0c n^2+2)/|Λ|)*|uEps ε|^(-2:ℝ)*(1+e1 (uEps ε,V0)) ∧
      |e1 (uEps ε,V0)| ≤ CG * |uEps ε|^(2-b0alpha n) := hG.2.2.2.2.mono (fun _ h => ⟨h.1,h.2.1⟩)
  have hin : ∀ᶠ ε : ℝ in 𝓝[>] 0, uEps ε ∈ Ico uIn 0 :=
    (bn01_tendsto_zero.eventually (Ioo_mem_nhdsLT huIn)).mono (fun _ h => ⟨h.1.le,h.2⟩)
  have hscale : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) =
        (2:ℝ)^(ε*(2-ε))*(g ε)^((1-ε)^2) := by
    filter_upwards [self_mem_nhdsWithin,hin] with ε hε hu
    exact hG.1 ε hε hu V0 ⟨(Mga268.mgApp_cone_endpoints hε hV0).le,le_rfl⟩
  have hprod := Mgapp295.mgAppMass_constant_eventually_of_inputs hn hΛ g
    (radiusError r V0) (fun ε => e1 (uEps ε,V0)) hR hGb hscale
  have hA : 0 < 4*(b0c n^2+2)/|Λ| := div_pos (by positivity) (abs_pos.mpr hΛ.ne)
  have hrate := mgAppMass_factor_rate hA (fun ε => e1 (uEps ε,V0)) hG.2.2.2.1
  have hrateg : (fun ε : ℝ => 16*((2:ℝ)^(ε*(2-ε))*(g ε)^(-ε*(2-ε)))-1)
      =O[𝓝[>] 0] (fun ε : ℝ => ε) := by
    apply hrate.congr' _ EventuallyEq.rfl
    filter_upwards [hGb] with ε hε
    rw [hε.1]
  have ht : Tendsto (fun ε : ℝ => ε*(2-ε)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using hi.mul (tendsto_const_nhds.sub hi)
  have htwo : Tendsto (fun ε : ℝ => (2:ℝ)^(ε*(2-ε))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2:ℝ)) (𝓝[>] 0) (𝓝 2)).rpow ht (Or.inl (by norm_num))
  refine ⟨hprod.1,hrateg,htwo,?_⟩
  filter_upwards [hprod.2,hGb,hG.2.2.2.2] with ε hp hg hsmall
  have hepos : 0 < 1+e1 (uEps ε,V0) := by
    have hh := (abs_le.mp hsmall.2.2.1).1
    linarith only [hh]
  exact ⟨hp.1,hp.2.1,Mgapp295.mgAppMass_gamma_power_decomposition hA hepos hg.1,hp.2.2.1,hp.2.2.2⟩

omit hB0Extpos in
/-- Graph node MG-APP#eps1-choice: the largest
admissible positive epsilon threshold for the fixed source background, using
complete source predecessor conclusions, not endpoint fragments. The family
scope with n and |Lambda| as its only indices is exported separately. -/
theorem mgApp_eps1_sourceChoice_of_inputs :
    let g := fun ε => physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V0)
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |uEps ε| < |uIn| ∧ CG*|uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
        |radiusError r V0 ε| ≤ 1/100 ∧
        (2:ℝ)^(ε*(2-ε))*(g ε)^(-ε*(2-ε)) ≤ 129/1600} ε₁ ∧
      ∀ ε ∈ Ioo 0 ε₁, uEps ε ∈ Ioo uIn 0 := by
  let g := fun ε => physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V0)
  have hR := mgAppMass_sourceRadius_of_inputs huIn hV0 hB0In51
  have hin : ∀ᶠ ε : ℝ in 𝓝[>] 0, uEps ε ∈ Ico uIn 0 :=
    (bn01_tendsto_zero.eventually (Ioo_mem_nhdsLT huIn)).mono (fun _ h => ⟨h.1.le,h.2⟩)
  have hGb : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      g ε = (4*(b0c n^2+2)/|Λ|)*|uEps ε|^(-2:ℝ)*(1+e1 (uEps ε,V0)) ∧
      |e1 (uEps ε,V0)| ≤ CG*|uEps ε|^(2-b0alpha n) := by
    filter_upwards [hin] with ε hε
    have hh := hGammaBackgroundExterior _ hε V0 ⟨hV0.le,le_rfl⟩
    exact ⟨hh.2.2.1,hh.2.2.2⟩
  exact Mgapp295.mgApp_eps1_choice_source_of_inputs hn hΛ huIn g
    (radiusError r V0) (fun ε => e1 (uEps ε,V0)) hR hGb

end
end CriticalCollapse.MgEndA
