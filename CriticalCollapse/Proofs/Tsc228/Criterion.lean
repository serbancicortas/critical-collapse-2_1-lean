module

public import CriticalCollapse.Proofs.Bp225.StepA
public import CriticalCollapse.Proofs.MiscSmall.TrappedIntegration
public import CriticalCollapse.Proofs.SmallA150.StepD

@[expose] public section
namespace CriticalCollapse.Tsc228
open Set Filter BpTsc MiscSmall SmallA150
open scoped Topology

/-- Graph node BP-TSC (proof L.404-472): the model trapped-surface
criterion with `δ_* = 1/10` and arbitrary base level `u_a`.  `D` is a maximal `C^3` development
(`IsMaximalDevelopment 3`) with standing `Λ < 0` (BRANCH-POSITIVE L.54, L.63-65), and
`u_a < u_b ≤ v_1 < v_2 ≤ 2 r_in`.  (H1) `[u_a,u_b) × {v_1} ⊆ D` and `(u_a,v_2) ∈ D`; (H2)
`r(u,v_1) → 0` as `u → u_b⁻`; (H3) `m(u,v_1) ≥ 1` on `[u_a,u_b)`; (H4) `∂_v r(u_a,v) > 0` on
`[v_1,v_2]`; (H5) `δ_0 := r(u_a,v_2)/r(u_a,v_1) - 1` (`relativeWidth`) and
`η_0 := (m(u_a,v_2) - m(u_a,v_1))/(L r(u_a,v_2)^2)` (`eta ... ua`, `L = |Λ|`) satisfy
`0 < δ_0 ≤ 1/10` and `η_0 > δ_0`.  Then, with `Σ = [u_a,u_b) × [v_1,v_2]`, some `x ∈ D ∩ Σ`
has `∂_v r(x) ≤ 0`, and (by BP-MARG) some `y ∈ D ∩ Σ` has `∂_v r(y) < 0`. -/
theorem bpTsc {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hD : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {ua ub v1 v2 : ℝ} (hab : ua < ub) (hbv1 : ub ≤ v1) (hv12 : v1 < v2) (hv2 : v2 ≤ 2 * rIn)
    (hH1a : ∀ u ∈ Ico ua ub, (u, v1) ∈ D) (hH1b : (ua, v2) ∈ D)
    (hH2 : Tendsto (fun u => r (u, v1)) (𝓝[<] ub) (𝓝 0))
    (hH3 : ∀ u ∈ Ico ua ub, 1 ≤ hawkingMass Λ D Ω2 r (u, v1))
    (_hH4 : ∀ v ∈ Icc v1 v2, 0 < partialV D r (ua, v))
    (hH5 : 0 < relativeWidth r ua v1 v2 ∧ relativeWidth r ua v1 v2 ≤ 1 / 10 ∧
      relativeWidth r ua v1 v2 < eta Λ D Ω2 r v1 v2 ua) :
    (∃ x ∈ D ∩ (Ico ua ub ×ˢ Icc v1 v2), partialV D r x ≤ 0) ∧
    (∃ y ∈ D ∩ (Ico ua ub ×ˢ Icc v1 v2), partialV D r y < 0) := by
  have hdev := hD.1
  have hxex : ∃ x ∈ D ∩ (Ico ua ub ×ˢ Icc v1 v2), partialV D r x ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hreg : ∀ x ∈ D ∩ (Ico ua ub ×ˢ Icc v1 v2), 0 < partialV D r x := hcon
    obtain ⟨hsub, hregS⟩ := Bp225.bpTscStepA_stripInD hD hΛ hab hbv1 hv12 hv2 hH1a hH1b hreg
    obtain ⟨hδ0, hδ1, hδ2⟩ := hH5
    have hδ : 0 < relativeWidth r ua v1 v2 ∧ relativeWidth r ua v1 v2 ≤ 1 / 10 := ⟨hδ0, hδ1⟩
    obtain ⟨-, -, u1, hu1, hthr⟩ := bpTsc_stepB_radiusThreshold hdev hΛ hab hbv1 hv12
      (fun u hu v hv => hsub ⟨hu, hv⟩) hH2 hδ
    have hstrip : ∀ u ∈ Icc ua u1, ∀ v ∈ Icc v1 v2, (u, v) ∈ D ∧ 0 < partialV D r (u, v) :=
      fun u hu v hv => ⟨hsub ⟨⟨hu.1, hu.2.trans_lt hu1.2⟩, hv⟩,
        hregS _ ⟨⟨hu.1, hu.2.trans_lt hu1.2⟩, hv⟩⟩
    have hm1 : ∀ u ∈ Icc ua u1, 1 ≤ hawkingMass Λ D Ω2 r (u, v1) :=
      fun u hu => hH3 u ⟨hu.1, hu.2.trans_lt hu1.2⟩
    have hthr' : r (u1, v2) = tscEndpoint (relativeWidth r ua v1 v2) * r (ua, v2) := hthr
    have hI : Icc ua u1 ⊆ Ico ua ub := fun u hu => ⟨hu.1, hu.2.trans_lt hu1.2⟩
    have hrpos : ∀ u ∈ Icc ua u1, 0 < r (u, v2) := by
      intro u hu
      have hz := hdev.2.2.2.2.2.2.1 (u, v2) (hstrip u hu v2 ⟨hv12.le, le_rfl⟩).1
      apply lt_of_le_of_ne hz.1
      intro hz0
      have he := hz.2.mp hz0.symm
      change u = v2 at he
      linarith [hu.2, hu1.2, hbv1, hv12]
    by_cases hall : ∀ u ∈ Icc ua u1, 0 < massDifference Λ D Ω2 r v1 v2 u
    · have hint := bpTsc_stepC_integration hdev hΛ hu1 hbv1 hv12 hstrip hm1 hall hδ hthr'
      obtain ⟨-, -, -, hE, hlt⟩ := hint
      linarith
    · push Not at hall
      obtain ⟨u0, hu0, hmd0⟩ := hall
      have hMDreg : ContinuousOn (massDifference Λ D Ω2 r v1 v2) (Icc ua u1) := by
        have hmass := (mass_regular hdev).continuousOn
        have hc2 := hmass.comp (show ContinuousOn (fun u : ℝ => (u, v2)) (Icc ua u1) by fun_prop)
          (fun u hu => (hstrip u hu v2 ⟨hv12.le, le_rfl⟩).1)
        have hc1 := hmass.comp (show ContinuousOn (fun u : ℝ => (u, v1)) (Icc ua u1) by fun_prop)
          (fun u hu => (hstrip u hu v1 ⟨le_rfl, hv12.le⟩).1)
        exact hc2.sub hc1
      have hua : ua ∈ Icc ua u1 := ⟨le_rfl, hu1.1.le⟩
      have hLpos : 0 < |Λ| := abs_pos.mpr hΛ.ne
      have hmdua : 0 < massDifference Λ D Ω2 r v1 v2 ua := by
        have hpos : 0 < eta Λ D Ω2 r v1 v2 ua := hδ0.trans hδ2
        have hden : 0 < |Λ| * r (ua, v2) ^ 2 := mul_pos hLpos (pow_pos (hrpos ua hua) 2)
        unfold eta at hpos
        exact (div_pos_iff_of_pos_right hden).mp hpos
      have hsubI : Icc ua u0 ⊆ Icc ua u1 := Icc_subset_Icc le_rfl hu0.2
      obtain ⟨us, hus, hzero⟩ := intermediate_value_Icc' hu0.1 (hMDreg.mono hsubI)
        ⟨hmd0, hmdua.le⟩
      have hex : ∃ u ∈ Icc ua u1, massDifference Λ D Ω2 r v1 v2 u = 0 :=
        ⟨us, hsubI hus, hzero⟩
      obtain ⟨-, -, hE, hF1, hF2, hlt⟩ := bpTscStepD_vanishingMassDifference hdev hΛ hu1 hbv1 hv12
        hstrip hm1 hδ hδ2 hthr' hex
      linarith
  refine ⟨hxex, ?_⟩
  obtain ⟨x, hx, hxle⟩ := hxex
  have hxu : x.1 < ub := hx.2.1.2
  have hxv : x.1 < x.2 := lt_of_lt_of_le hxu (hbv1.trans hx.2.2.1)
  obtain ⟨ε, hε, hall⟩ := BpTsc.bpMarg hdev hΛ hx.1 hxv hxle
  set σ := min (ε / 2) ((ub - x.1) / 2) with hσ
  have hσpos : 0 < σ := lt_min (by linarith) (by linarith)
  have hσε : σ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hσub : σ ≤ (ub - x.1) / 2 := min_le_right _ _
  obtain ⟨hyD, hylt⟩ := hall σ ⟨hσpos, hσε⟩
  exact ⟨(x.1 + σ, x.2), ⟨hyD, ⟨⟨by linarith [hx.2.1.1], by show x.1 + σ < ub; linarith⟩,
    hx.2.2⟩⟩, hylt⟩

end CriticalCollapse.Tsc228
