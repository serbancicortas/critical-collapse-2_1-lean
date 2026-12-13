module

public import CriticalCollapse.Proofs.MgEndA.ConstantSource
public import CriticalCollapse.Proofs.Mgapp295.MassFamily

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

/-- Graph node MG-APP-MASS, numerical helper:
on any admissible epsilon the already derived gamma law and source radius
identity give the quarter bound and every mass-margin clause. The numerical
conditions are discharged by the largest-threshold owner below. -/
theorem mgAppMass_onAdmissible_of_inputs (hε : 0 < ε) (hu : uEps ε ∈ Ico uIn 0)
    (hsmall : |radiusError r V0 ε| ≤ 1/100 ∧
      CG*|uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
      (2:ℝ)^(ε*(2-ε))*(physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V0))^(-ε*(2-ε)) ≤ 129/1600) :
    0 < forwardRadius r V0 ε ∧
    ContDiffOn ℝ 3 (forwardDatum n r φ V0 ε) (Icc 0 (forwardRadius r V0 ε)) ∧
    |Λ| * (forwardRadius r V0 ε)^2 *
      Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ≤ 1/4 ∧
    Elem.dataMass Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ≤
      1-(7/4)/Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ∧
    Elem.dataMass Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) < 1 ∧
    (7/4)/Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ≤
      1-Elem.dataMass Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ∧
    0 < (7/4:ℝ)/Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) := by
  let g := physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V0)
  have hrad := mgAppData_radiusV_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos hε hu
  have hG := mgAppMass_gammaAsymptotics_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos e0 e1 hGammaBackgroundExterior
  have hbg := hGammaBackgroundExterior _ hu V0 ⟨hV0.le,le_rfl⟩
  have hR : forwardRadius r V0 ε = |uEps ε|/2*(1+radiusError r V0 ε) := by
    unfold radiusError
    have hu0 : |uEps ε| ≠ 0 := (abs_pos.mpr hu.2.ne).ne'
    field_simp [hu0]
    ring
  have heg := hbg.2.2.2.trans hsmall.2.1
  have huabs : 0 < |uEps ε| := abs_pos.mpr hu.2.ne
  have hbound := (Mgapp295.mgAppMass_background_product hΛ (b0Par_c_sq_mem n hn).1.2
    huabs hR hbg.2.2.1 hsmall.1 heg).2
  have hg : 0 < g := by
    change 0 < physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V0)
    rw [hbg.2.2.1]
    have he := (abs_le.mp heg).1
    have hepos : 0 < 1+e1 (uEps ε,V0) := by linarith only [he]
    exact mul_pos (mul_pos (div_pos (by positivity) (abs_pos.mpr hΛ.ne))
      (Real.rpow_pos_of_pos huabs _)) hepos
  have hscale := hG.1 ε hε hu V0 ⟨(Mga268.mgApp_cone_endpoints hε hV0).le,le_rfl⟩
  change Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) =
    (2:ℝ)^(ε*(2-ε))*g^((1-ε)^2) at hscale
  have hprod : |Λ| * (forwardRadius r V0 ε)^2 *
      Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) =
      (|Λ| * (forwardRadius r V0 ε)^2 * g) * ((2:ℝ)^(ε*(2-ε))*g^(-ε*(2-ε))) := by
    rw [hscale,show (1-ε)^2 = 1+(-ε*(2-ε)) by ring,Real.rpow_add hg,Real.rpow_one]
    ring
  have hquarter : |Λ| * (forwardRadius r V0 ε)^2 *
      Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ≤ 1/4 := by
    rw [hprod]
    calc
      _ ≤ (31/10:ℝ)*(129/1600) := mul_le_mul hbound hsmall.2.2 (by positivity) (by norm_num)
      _ ≤ 1/4 := by norm_num
  exact ⟨hrad.2.2.2.2.1,hrad.2.2.2.2.2.2.2.2,
    Mgapp295.mgAppMass_of_inputs hΛ hrad.2.2.2.2.1 hrad.2.2.2.2.2.2.2.2 hquarter⟩

include hB0In51

/-- Graph node MG-APP-MASS: choose the source's
largest admissible threshold, prove EVERY mass clause for every epsilon in
that range, and retain the displayed normalized lower-margin asymptotic. All
open physical predecessors appear with their COMPLETE source conclusions. -/
theorem mgAppMass_sourceFamily_of_inputs :
    (∃ ε₁ : ℝ, 0 < ε₁ ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |uEps ε| < |uIn| ∧ CG*|uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
        |radiusError r V0 ε| ≤ 1/100 ∧
        (2:ℝ)^(ε*(2-ε))*(physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V0))^(-ε*(2-ε)) ≤ 129/1600} ε₁ ∧
      ∀ ε ∈ Ioo 0 ε₁,
        0 < forwardRadius r V0 ε ∧
        ContDiffOn ℝ 3 (forwardDatum n r φ V0 ε) (Icc 0 (forwardRadius r V0 ε)) ∧
        |Λ| * (forwardRadius r V0 ε)^2 *
          Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ≤ 1/4 ∧
        Elem.dataMass Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ≤
          1-(7/4)/Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ∧
        Elem.dataMass Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) < 1 ∧
        (7/4)/Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ≤
          1-Elem.dataMass Λ (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) ∧
        0 < (7/4:ℝ)/Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε)) ∧
    Tendsto (fun ε : ℝ =>
      ((7/4)/Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε)) /
        |uEps ε|^2) (𝓝[>] 0) (𝓝 (7*|Λ|/(b0c n^2+2))) := by
  have hc := mgApp_eps1_sourceChoice_of_inputs hn hΛ huIn hV0 hB0Sol e0 e1 hB0In51 hGammaBackgroundExterior
  obtain ⟨ε₁,hε₁,hgreat,hin⟩ := hc
  refine ⟨⟨ε₁,hε₁,hgreat,?_⟩,?_⟩
  · intro ε hε
    have hnumerics := hgreat.1.2 ε hε
    exact mgAppMass_onAdmissible_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos e0 e1
      hGammaBackgroundExterior hε.1 ⟨(hin ε hε).1.le,(hin ε hε).2⟩
      ⟨hnumerics.2.2.1,hnumerics.2.1,hnumerics.2.2.2⟩
  · let g := fun ε => physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V0)
    have hG := mgAppMass_gammaAsymptotics_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos e0 e1 hGammaBackgroundExterior
    have hu : ∀ᶠ ε : ℝ in 𝓝[>] 0, uEps ε ∈ Ico uIn 0 :=
      (bn01_tendsto_zero.eventually (Ioo_mem_nhdsLT huIn)).mono (fun _ h => ⟨h.1.le,h.2⟩)
    have hinput : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        g ε = (4*(b0c n^2+2)/|Λ|)*|uEps ε|^(-2:ℝ)*(1+e1 (uEps ε,V0)) ∧
        |e1 (uEps ε,V0)| ≤ CG*|uEps ε|^(2-b0alpha n) ∧
        Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε) =
          (2:ℝ)^(ε*(2-ε))*(g ε)^((1-ε)^2) := by
      filter_upwards [self_mem_nhdsWithin,hu,hG.2.2.2.2] with ε hε huε hbg
      exact ⟨hbg.1,hbg.2.1,hG.1 ε hε huε V0 ⟨(Mga268.mgApp_cone_endpoints hε hV0).le,le_rfl⟩⟩
    have hA : 0 < 4*(b0c n^2+2)/|Λ| := div_pos (by positivity) (abs_pos.mpr hΛ.ne)
    have hh := Mgapp295.mgAppMass_margin_asymptotic_of_inputs hA (b0Par_two_sub_alpha n hn).2.1
      g (fun ε => e1 (uEps ε,V0))
      (fun ε => Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (forwardRadius r V0 ε)) hinput
    convert hh using 1
    congr 1
    field_simp
    ring

end
end CriticalCollapse.MgEndA
