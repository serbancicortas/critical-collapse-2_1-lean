module

public import CriticalCollapse.Proofs.CovRootA.GaugeDirect
public import CriticalCollapse.Proofs.B0x287.Positivity

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 Elem DoubleNull

/-- Graph node B0-EXTPOS (DEPGRAPH corrected
absolute-error threshold): under the full B0-IN51 conclusion for the selected
exterior extension, the frozen within-domain radius derivative is positive with
lower bound `(κ/4)|u|^(c²+2)`. The constants κ and C_E are fixed before the cone
and width; no dependence on u_in, V_0 or the point is introduced. -/
theorem b0Extpos_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ}
    (κ C_E : ℝ) (hκ : 0 < κ) (hCE : 0 < C_E)
    {uIn V0 : ℝ} {Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
    (hsmall : |uIn| ≤ min (1 / 2) ((κ / (4 * C_E)) ^ (1 / (2 - b0alpha n))))
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) Ω2 r φ ∧
      EqOn Ω2 Ωminus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn φ φminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        C_E⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_E * |Real.log (-p.1)| ∧
        C_E⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C_E * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C_E * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          C_E * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C_E ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C_E * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        C_E⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C_E * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C_E * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C_E * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) :
    ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) :=
  B0x287.b0Extpos_of_inputs hn κ C_E hκ hCE hsmall hB0IN51

section

variable {n : ℕ} {Λ κ uIn V0 : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0)
    (hB0SOL :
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
    (hB0MONO :
      ∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => r (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u', p.2) * r (toUV n (u', p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p ∧
        (p.2 - p.1) / 2 ≤ r (toUV n p))
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))


include hV0 hB0SOL hB0MONO hB0EXTPOS in
/-- Graph node B0-RPOS: positivity on the
whole source domain off the centre, and all three exterior lower bounds.
Full SOL supplies the standing chart and regularity; no independent regularity
or chart-identification hypothesis is added. MONO is the entire source formula. -/
theorem b0Rpos_of_inputs (hn : 4 ≤ n) :
    (∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
    ∀ p ∈ regionExt uIn V0,
      r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2 := by
  let rpaper := fun p : ℝ × ℝ => r (toUV n p)
  have hm := hB0MONO
  have hr : ContDiffOn ℝ 1 r (b0P n uIn V0) :=
    hB0SOL.1.2.2.2.1.of_le (by norm_num)
  have hchart : ∀ p ∈ b0D uIn, r (toUV n p) = rpaper p := fun _ _ => rfl
  have hExt : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  have hboundary : ∀ u ∈ Ico uIn 0, |u| / 2 ≤ r (u,0) := by
    intro u hu
    have hVG : b0VGamma n u < 0 := b0Vchart_neg hu.2
    have hmaps : MapsTo (fun V : ℝ => (u,V)) (Icc (b0VGamma n u) V0) (b0P n uIn V0) :=
      fun V hV => ⟨hu.1, hu.2, hV.1, hV.2⟩
    have hslice := hr.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
    have hrlim : Tendsto (fun V : ℝ => r (u,V)) (𝓝[<] 0) (𝓝 (r (u,0))) :=
      (hslice.continuousAt (Icc_mem_nhds hVG hV0)).tendsto.mono_left nhdsWithin_le_nhds
    have hnR : (0 : ℝ) < 2 * (n : ℝ) := by
      have hh : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hvC : Continuous (b0vOfV n) :=
      ((continuous_abs.rpow_const (fun _ => Or.inr hnR.le))).neg
    have hvzero : b0vOfV n 0 = 0 := by simp [b0vOfV, Real.zero_rpow hnR.ne']
    have hvlim : Tendsto (fun V : ℝ => (b0vOfV n V - u) / 2)
        (𝓝[<] 0) (𝓝 (-u / 2)) := by
      simpa only [hvzero, zero_sub] using
        (((hvC.tendsto 0).mono_left nhdsWithin_le_nhds).sub_const u).div_const 2
    have hle : -u / 2 ≤ r (u,0) := le_of_tendsto_of_tendsto hvlim hrlim (by
      filter_upwards [Ioo_mem_nhdsLT hVG] with V hV
      have hpImage : (u,V) ∈ toUV n '' b0D uIn := by
        rw [toUV_image_b0D (by omega)]
        exact ⟨hu.1, hu.2, hV.1.le, hV.2⟩
      obtain ⟨q, hq, heq⟩ := hpImage
      have hq1 : q.1 = u := congrArg Prod.fst heq
      have hq2 : q.2 = b0vOfV n V := by
        have hh : b0Vchart n q.2 = V := congrArg Prod.snd heq
        rw [← hh, b0vOfV_b0Vchart hn hq.2.2]
      have hh := (hm q hq).2.2
      rw [heq, hq1, hq2] at hh
      exact hh)
    simpa only [abs_of_neg hu.2] using hle
  have hext : ∀ p ∈ regionExt uIn V0,
      r (p.1,0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1,0) ∧ 0 < |p.1| / 2 := by
    intro p hp
    have hmaps : MapsTo (fun V : ℝ => (p.1,V)) (Icc 0 V0) (regionExt uIn V0) :=
      fun V hV => ⟨hp.1, hp.2.1, hV.1, hV.2⟩
    have hrd := (hr.mono hExt).differentiableOn one_ne_zero
    have hmono : MonotoneOn (fun V : ℝ => r (p.1,V)) (Icc 0 V0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 V0)
        ((hr.mono hExt).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmaps)
        (f' := fun V => partialV (regionExt uIn V0) r (p.1,V))
      · intro V hV
        rw [interior_Icc] at hV ⊢
        exact hasDerivWithinAt_vslice (hrd _ (hmaps (Ioo_subset_Icc_self hV)))
          (hmaps.mono_left Ioo_subset_Icc_self)
      · intro V hV
        rw [interior_Icc] at hV
        have hh := hB0EXTPOS (p.1,V) (hmaps (Ioo_subset_Icc_self hV))
        exact (hh.2.trans_le hh.1).le
    exact ⟨hmono ⟨le_rfl, hV0.le⟩ ⟨hp.2.2.1, hp.2.2.2⟩ hp.2.2.1,
      hboundary _ ⟨hp.1, hp.2.1⟩, div_pos (abs_pos.mpr hp.2.1.ne) (by norm_num)⟩
  refine ⟨?_, hext⟩
  intro p hp
  by_cases hV : p.2 < 0
  · have hpImage : p ∈ toUV n '' b0D uIn := by
      rw [toUV_image_b0D (by omega)]
      exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hV⟩
    obtain ⟨q, hq, rfl⟩ := hpImage
    have hne : q.1 ≠ q.2 := by
      intro he
      apply hp.2
      exact ⟨hq.1, hq.2.1.trans_lt hq.2.2, by simp [toUV, b0VGamma, he]⟩
    have hlt : q.1 < q.2 := lt_of_le_of_ne hq.2.1 hne
    rw [hchart q hq]
    exact (div_pos (sub_pos.mpr hlt) (by norm_num)).trans_le (hm q hq).2.2
  · have he := hext p ⟨hp.1.1, hp.1.2.1, le_of_not_gt hV, hp.1.2.2.2⟩
    exact he.2.2.trans_le (he.2.1.trans he.1)


include huIn hV0 hB0SOL hB0MONO hB0EXTPOS in
/-- Graph node B0-GAUGE#F-f-diffeo: reuse the
checked concrete construction from the full SOL, MONO and EXTPOS conclusions.
In particular the derivative tends to infinity; this clause is not assumed. -/
theorem b0GaugeFfDiffeo_of_inputs (hn : 4 ≤ n) :
    let F := gaugeF uIn r
    let f := gaugef n uIn r
    let Vin := b0VGamma n uIn
    ContDiffOn ℝ 4 F (Icc Vin V0) ∧
    (∀ V ∈ Icc Vin V0,
      derivWithin F (Icc Vin V0) V = 2 * partialV (b0P n uIn V0) r (uIn, V) ∧
        0 < derivWithin F (Icc Vin V0) V) ∧
    F Vin = 0 ∧
    (∀ k : ℕ, ContDiffOn ℝ k f (Ico uIn 0)) ∧
    (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
    derivWithin f (Ico uIn 0) uIn = 1 ∧
    Tendsto f (𝓝[<] 0) (𝓝 (F 0)) ∧
    Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop :=
  CovRootA.gaugeFf_fromSolutionInputs huIn hV0 hB0SOL hB0MONO hB0EXTPOS hn

end

end CriticalCollapse.B0ChainB
