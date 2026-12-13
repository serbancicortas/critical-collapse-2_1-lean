module

public import CriticalCollapse.Proofs.NonColl.SharedRadialInterval
public import CriticalCollapse.Proofs.NonColl.BackwardRadiusParametrization

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Geom LocRi191

/-- Graph node BN-10(iii)–(iv) (BRANCH-NEGATIVE L.317–326). The radius
error at the comparison endpoint gives a positive radial margin on the
actual backward development. Backward Raychaudhuri positivity gives a
single C4 radius parametrization of the full truncated initial cone.
The induced datum has C3 regularity on the larger radial interval. -/
theorem bn10_sharedRadialInterval_of_fullBackwardDevelopment
    {Λ a t b z V₀ c c₀ E ε : ℝ}
    {centreDatum radius0 : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (dev : BackwardDevelopment 3 Λ (kM a t b) (dataM a t b) centerLine
      centreDatum Ωd rd φd)
    (hΛ : Λ ≤ 0) (ha : a < 0) (hat : a < t) (htb : t < b)
    (hz : 0 < z) (hzb : z ≤ b) (hzV : z ≤ V₀) (hc₀ : 0 < c₀)
    (hfull : dev.domain = kM a t b)
    (hcone : ∀ v ∈ Icc t b, 0 < derivWithin (fun s => rd (t,s)) (Icc t b) v)
    (hbg : DifferentiableOn ℝ radius0 (Icc 0 V₀))
    (hbgLower : ∀ V ∈ Icc 0 V₀,
      c₀ * |a| ^ (c ^ 2 + 2) ≤ derivWithin radius0 (Icc 0 V₀) V)
    (hError : |dev.radius (a,z) - radius0 z| ≤ E * ε)
    (hSmall : E * ε ≤ c₀ * |a| ^ (c ^ 2 + 2) * (z - z / 2) / 2) :
    let Vflat := z / 2
    let rIn := radius0 Vflat
    let μ := c₀ * |a| ^ (c ^ 2 + 2) * (z - Vflat) / 2
    let R := fun v => dev.radius (a,v)
    let I := Icc a z
    let J := Icc 0 (R z)
    let ξ := Function.invFunOn R I
    let d := fun ρ => dev.scalar (a,ξ ρ)
    0 < μ ∧ rIn + μ ≤ R z ∧
    (c₀ * |a| ^ (c ^ 2 + 2) * (V₀ - Vflat) ≤ radius0 V₀ - rIn ∧
      0 < c₀ * |a| ^ (c ^ 2 + 2) * (V₀ - Vflat)) ∧
    ContDiffOn ℝ 4 R I ∧ StrictMonoOn R I ∧ BijOn R I J ∧ InvOn ξ R I J ∧
    MapsTo ξ J I ∧ ContDiffOn ℝ 4 ξ J ∧
    Icc (0 : ℝ) (rIn + μ) ⊆ J ∧ ContDiffOn ℝ 3 d (Icc 0 (rIn + μ)) ∧
    ∀ ρ ∈ Icc (0 : ℝ) rIn, d ρ = dev.scalar (a,ξ ρ) := by
  obtain ⟨hμ, hmargin, hgap, hgapPos⟩ :=
    bn10_radiusMargins ha hc₀ hz hzV hbg hbgLower hError hSmall
  obtain ⟨hR, hmono, hbij, hinv, hmaps, hξ, hd⟩ :=
    bn10_radialParametrization_of_fullBackwardDevelopment dev hΛ hat htb
      (ha.trans hz) hzb hfull hcone
  have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) hmargin
  exact ⟨hμ,hmargin,⟨hgap,hgapPos⟩,hR,hmono,hbij,hinv,hmaps,hξ,hsub,
    hd.mono hsub,fun _ _ => rfl⟩

/-- Graph node BN-10(iv) (BRANCH-NEGATIVE L.323–326). The same outgoing
expansion establishes the truncated and full initial-cone radius charts on
one backward development. -/
theorem bn10_nestedCharts_of_fullBackwardDevelopment
    {Λ a t b z : ℝ} {centreDatum : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (dev : BackwardDevelopment 3 Λ (kM a t b) (dataM a t b) centerLine
      centreDatum Ωd rd φd)
    (hΛ : Λ ≤ 0) (hat : a < t) (htb : t < b) (haz : a < z) (hzb : z ≤ b)
    (hfull : dev.domain = kM a t b)
    (hcone : ∀ v ∈ Icc t b, 0 < derivWithin (fun s => rd (t,s)) (Icc t b) v) :
    let R := fun v => dev.radius (a,v)
    z ≤ b ∧ BijOn R (Icc a z) (Icc 0 (R z)) ∧ StrictMonoOn R (Icc a b) := by
  have hShort := bn10_radialParametrization_of_fullBackwardDevelopment
    dev hΛ hat htb haz hzb hfull hcone
  have hFull := bn10_radialParametrization_of_fullBackwardDevelopment
    dev hΛ hat htb (hat.trans htb) le_rfl hfull hcone
  exact ⟨hzb,hShort.2.2.1,hFull.2.1⟩

/-- Graph nodes BN-10(iv) and BN-11 (BRANCH-NEGATIVE L.323–326,
L.344–355). The same physical scalar datum is obtained from the inverse
radius on a truncated initial cone or the twice-radius inverse on the
whole initial cone. The identity includes the endpoints of the smaller
radial interval. -/
theorem bn11_radialDatum_eqOn_of_nestedCones
    {a z b : ℝ} {R φ : ℝ → ℝ} (hzb : z ≤ b)
    (hsmall : BijOn R (Icc a z) (Icc 0 (R z)))
    (hlarge : StrictMonoOn R (Icc a b)) :
    EqOn (fun ρ => φ (Function.invFunOn R (Icc a z) ρ))
      (fun ρ => φ (Function.invFunOn (fun v => 2 * R v) (Icc a b) (2 * ρ)))
      (Icc 0 (R z)) := by
  intro ρ hρ
  let v := Function.invFunOn R (Icc a z) ρ
  have hv := hsmall.surjOn.mapsTo_invFunOn hρ
  have hvlarge : v ∈ Icc a b := Icc_subset_Icc le_rfl hzb hv
  have hR : R v = ρ := hsmall.invOn_invFunOn.2 hρ
  have hInjective : InjOn (fun w => (2 : ℝ) * R w) (Icc a b) := by
    intro x hx y hy heq
    exact hlarge.injOn hx hy (by linarith)
  have heq := hInjective.leftInvOn_invFunOn hvlarge
  change Function.invFunOn (fun w => 2 * R w) (Icc a b) (2 * R v) = v at heq
  rw [hR] at heq
  change φ v = φ (Function.invFunOn (fun w => 2 * R w) (Icc a b) (2 * ρ))
  rw [heq]


/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(BNASM-CLOSE §§5–6). BN-05e on the truncated physical initial cone
implies convergence for the datum defined by the twice-radius
coordinate of the full initial cone. Both inverse charts give exactly
the same scalar datum on the common interval. -/
theorem mainNoncollapsingProposition_convergenceOnCIn_inModelGauge_of_inputs
    {c η a V₀ z c₀ εdiff : ℝ}
    {b d₀ : ℝ → ℝ} {r φ : ℝ → ℝ × ℝ → ℝ}
    {r₀ : ℝ × ℝ → ℝ} {D₀ : Set (ℝ × ℝ)}
    (ha : a < 0) (hc₀ : 0 < c₀) (hz : 0 < z) (hzV : z ≤ V₀)
    (hεdiff : 0 < εdiff)
    (hbgCone : MapsTo (fun v => (a,v)) (Icc 0 V₀) D₀)
    (hbgDiff : DifferentiableOn ℝ r₀ D₀)
    (hrIn : 0 < r₀ (a,z / 2))
    (hbgLower : ∀ V ∈ Icc 0 V₀,
      c₀ * |a| ^ (c ^ 2 + 2) ≤ partialV D₀ r₀ (a,V))
    (hphysicalCharts : ∀ ε ∈ Ioo (0 : ℝ) εdiff,
      let R := fun v => r ε (a,v)
      z ≤ b ε ∧ BijOn R (Icc a z) (Icc 0 (R z)) ∧ StrictMonoOn R (Icc a (b ε)))
    (hBN05e :
      let d := fun ε ρ => φ ε (a,Function.invFunOn (fun v => r ε (a,v)) (Icc a z) ρ)
      ∃ C > 0, ContDiffOn ℝ 2 d₀ (Icc 0 (r₀ (a,V₀))) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εdiff,
        ContDiffOn ℝ 2 (d ε) (Icc 0 (r ε (a,z))) ∧
        (∀ i ≤ 2, ∀ ρ ∈ Icc 0 (r ε (a,z)),
          |iteratedDerivWithin i (d ε) (Icc 0 (r ε (a,z))) ρ -
            iteratedDerivWithin i d₀ (Icc 0 (r₀ (a,V₀))) ρ| ≤ C * ε) ∧
        ∀ w ∈ Icc 0 z,
          |r ε (a,w) - r₀ (a,w)| ≤ C * ε * |a| ^ (c ^ 2 + 2 - 2 * η)) :
    let rIn := r₀ (a,z / 2)
    let d := fun ε ρ => φ ε (a,Function.invFunOn
      (fun v => 2 * r ε (a,v)) (Icc a (b ε)) (2 * ρ))
    ∃ εfam > 0, ∃ C > 0,
      εfam ≤ εdiff ∧ ContDiffOn ℝ 2 d₀ (Icc 0 rIn) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εfam,
        rIn ≤ r ε (a,b ε) ∧ ContDiffOn ℝ 2 (d ε) (Icc 0 rIn) ∧
        ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
          |iteratedDerivWithin i (d ε) (Icc 0 rIn) ρ -
            iteratedDerivWithin i d₀ (Icc 0 rIn) ρ| ≤ C * ε := by
  intro rIn d
  let dShort := fun ε ρ => φ ε (a,Function.invFunOn (fun v => r ε (a,v)) (Icc a z) ρ)
  obtain ⟨C,hC,hd₀,hLocal⟩ := hBN05e
  let E := C * |a| ^ (c ^ 2 + 2 - 2 * η)
  let μ := c₀ * |a| ^ (c ^ 2 + 2) * (z - z / 2) / 2
  have hAbs : 0 < |a| := abs_pos.mpr ha.ne
  have hE : 0 < E := mul_pos hC (Real.rpow_pos_of_pos hAbs _)
  have hμ : 0 < μ := div_pos
    (mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos hAbs _)) (by linarith)) (by norm_num)
  have hSlice (V) (hV : V ∈ Icc (0 : ℝ) V₀) :
      HasDerivWithinAt (fun w => r₀ (a,w)) (partialV D₀ r₀ (a,V)) (Icc 0 V₀) V :=
    Bnc181.hasDerivWithinAt_slice_v (hbgDiff _ (hbgCone hV)) hbgCone
  have hLower (V) (hV : V ∈ Icc (0 : ℝ) V₀) :
      c₀ * |a| ^ (c ^ 2 + 2) ≤ derivWithin (fun w => r₀ (a,w)) (Icc 0 V₀) V := by
    rw [(hSlice V hV).derivWithin (uniqueDiffOn_Icc (hz.trans_le hzV) V hV)]
    exact hbgLower V hV
  have hBgDiff : DifferentiableOn ℝ (fun v => r₀ (a,v)) (Icc 0 V₀) :=
    fun V hV => (hSlice V hV).differentiableWithinAt
  have hBgMargin := bn10_radiusMargins (E := 0) (ε := 0) (R := r₀ (a,z))
    ha hc₀ hz hzV hBgDiff hLower (by simp) (by simpa only [zero_mul] using hμ.le)
  have hBgCover : rIn ≤ r₀ (a,V₀) := by
    dsimp only [rIn]
    linarith [hBgMargin.2.2.1, hBgMargin.2.2.2]
  let εfam := min εdiff (μ / E)
  have hεfam : 0 < εfam := lt_min hεdiff (div_pos hμ hE)
  refine ⟨εfam,hεfam,C,hC,min_le_left _ _,hd₀.mono (Icc_subset_Icc le_rfl hBgCover),?_⟩
  intro ε hε
  have he := lt_min_iff.mp hε.2
  have heDiff : ε ∈ Ioo (0 : ℝ) εdiff := ⟨hε.1,he.1⟩
  obtain ⟨hdShort,hEstimate,hRadiusDiff⟩ := hLocal ε heDiff
  have hError : |r ε (a,z) - r₀ (a,z)| ≤ E * ε := by
    simpa only [E, mul_right_comm C] using hRadiusDiff z ⟨hz.le,le_rfl⟩
  have hSmall : E * ε ≤ μ := by
    rw [mul_comm]
    exact (le_div_iff₀ hE).mp he.2.le
  obtain ⟨_,hmargin,_,_⟩ := bn10_radiusMargins ha hc₀ hz hzV
    hBgDiff hLower hError hSmall
  have hrad : rIn ≤ r ε (a,z) := by dsimp [rIn] at *; linarith
  obtain ⟨hzb,hbij,hmono⟩ := hphysicalCharts ε heDiff
  have hEnds := hmono.monotoneOn
    (show z ∈ Icc a (b ε) from ⟨(ha.trans hz).le,hzb⟩)
    (show b ε ∈ Icc a (b ε) from ⟨(ha.trans hz).le.trans hzb,le_rfl⟩) hzb
  have hEq : EqOn (dShort ε) (d ε) (Icc 0 rIn) :=
    (bn11_radialDatum_eqOn_of_nestedCones (φ := fun v => φ ε (a,v)) hzb hbij hmono).mono
      (Icc_subset_Icc le_rfl hrad)
  have hsub : Icc (0 : ℝ) rIn ⊆ Icc 0 (r ε (a,z)) := Icc_subset_Icc le_rfl hrad
  refine ⟨hrad.trans hEnds,(hdShort.mono hsub).congr hEq.symm,?_⟩
  intro i hi ρ hρ
  rw [← iteratedDerivWithin_congr hEq hρ]
  exact mainNoncollapsing_convergenceOnCIn_restrict hrIn hrad hBgCover hdShort hd₀
    (fun j hj s hs => hEstimate j hj s (hsub hs)) i hi ρ hρ

end CriticalCollapse.NonColl
