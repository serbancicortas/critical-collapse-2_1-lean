module

public import CriticalCollapse.Proofs.MgEndB.HolderOwner
public import CriticalCollapse.Proofs.MgEndB.WeightedAverage
public import CriticalCollapse.Proofs.Mg155.Lip

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgh2292 Mgp282

/-- Graph node MG-LIP (MASS-GAP L720–733): assemble all L1–L5 and
finite compact remainder from the full Holder and centre-value predecessors.
The inherited Ψ estimate is the source context; no average estimate,
finite centre supremum, geometry bound or remainder bound is assumed. -/
theorem mgLip_of_holder_centre {k : ℕ} {Λ R ρ₀ a u₀ Kψ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (hK : 0 ≤ Kψ) (hA : 0 ≤ A)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R d ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hwr : ∀ q ∈ bondiDomain D r u₀ a, 0 < q.2 →
      |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ Kψ * q.2 ^ (-1 + (1/100 : ℝ) / 2)) :
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let σ : ℝ := 1 / 100
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let U := bondiImage D r a
    let rs := r (u₀,a)
    let X₀ := sSup ((fun y => |X (uB D r u₀,y)|) '' Icc 0 rs)
    let H : ℝ → ℝ := fun y => (6 * Kψ / σ) * y ^ (σ / 2) + (2 * |Λ| * A / δ) * y
    let Mstar := 2 * X₀ + H rs + (1002/1000 : ℝ) *
      (24 * Kψ * rs ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * rs / δ)
    let KX := Mstar + H rs
    ∀ (hMGHolder : ∀ t ∈ Ico u₀ a, ∀ b ∈ Icc 0 (r (t,a)),
      let s := uB D r t
      |w (s,b) - w (s,0)| ≤ (2 * Kψ / σ) * b ^ (σ / 2) ∧
      |w (s,b) - gb (s,b) * X (s,b)| ≤ Kψ * b ^ (σ / 2) ∧
      (0 < b → |partialV U X (s,b)| ≤ 3 * Kψ * b ^ (-1 + σ / 2) + 2 * |Λ| * A / δ) ∧
      |X (s,b) - X (s,0)| ≤ H b ∧ X (s,0) = w (s,0))
      (hMGCentreValue : ∀ t ∈ Ico u₀ a,
        sSup ((fun s => |X (uB D r s,0)|) '' Icc u₀ t) ≤ Mstar),
      (∀ p ∈ deltaP a, u₀ ≤ p.1 →
        let q := chartMap (uB D r) r p
        let gam := bondiGam D Ω r a
        |X q| ≤ KX ∧
        |w q| ≤ Mstar + (2 * Kψ / σ) * rs ^ (σ / 2) ∧
        |bondiY D r φ a q| ≤ (501 / 1000 : ℝ) * KX ∧
        (0 < q.2 → |partialV U w q| ≤ Kψ * q.2 ^ (-1 + σ / 2) ∧
          |partialV U X q| ≤ 3 * Kψ * q.2 ^ (-1 + σ / 2) + 2 * |Λ| * A / δ) ∧
        (0 ≤ hawkingMass Λ D Ω r p ∧ hawkingMass Λ D Ω r p ≤ 1 - δ) ∧
        gam q / (2 * gb q) ≤ (δ + |Λ| * q.2 ^ 2)⁻¹ ∧
        (1 ≤ gb q ∧ gb q ≤ 1 + |Λ| * q.2 ^ 2 / δ) ∧
        (2 ≤ gam q ∧ gam q ≤ 2 / δ) ∧
        (0 ≤ partialV U gb q ∧ partialV U gb q = |Λ| * q.2 * gam q ∧
          |Λ| * q.2 * gam q ≤ 2 * |Λ| * q.2 / δ) ∧
        (0 ≤ partialV U (partialV U gb) q ∧
          partialV U (partialV U gb) q = |Λ| * gam q * (1 + q.2 ^ 2 * X q ^ 2))) ∧
      BddAbove ((remainderIntegrand D Ω r φ) '' remainderRegion u₀ a) := by
  intro δ σ X w gb U rs X₀ H Mstar KX hMGHolder hMGCentreValue
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hv : ∀ p ∈ deltaP a, 0 < partialV D r p := fun p hp =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 p (hDp hp)
      ((mem_deltaP_iff.mp hp).2.2.1.trans haρ)).1
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hδ1 : δ ≤ 1 := (mgReg_regularRegion hΛ hd hρ hm).2.1
  have htime : ContinuousOn (uB D r) (Ico 0 a) := fun t ht =>
    ((mgBondiGauge hΛ hd ha hDp hv).1 t ht).1.continuousWithinAt
  have hXc := (fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hcentre : ∀ t ∈ Ico u₀ a, |X (uB D r t,0)| ≤ Mstar := by
    intro t ht
    have hmap : MapsTo (fun s => (uB D r s,(0:ℝ))) (Icc u₀ t) U := by
      intro s hs
      have hs0 : s ∈ Ico 0 a := ⟨hu.1.trans hs.1,hs.2.trans_lt ht.2⟩
      have hp := diag_mem_deltaP hs0
      have hz : r (s,s) = 0 := (hd.2.2.2.2.2.2.1 _ (hDp hp)).2.mpr rfl
      exact ⟨(s,s),hp,by simp only [chartMap,hz]⟩
    have htC : Icc u₀ t ⊆ Ico 0 a := fun s hs => ⟨hu.1.trans hs.1,hs.2.trans_lt ht.2⟩
    have hcont : ContinuousOn (fun s => |X (uB D r s,0)|) (Icc u₀ t) :=
      (hXc.comp ((htime.mono htC).prodMk continuousOn_const) hmap).abs
    have hBdd := ((isCompact_Icc : IsCompact (Icc u₀ t)).image_of_continuousOn hcont).bddAbove
    have hh : |X (uB D r t,0)| ≤ sSup ((fun s => |X (uB D r s,0)|) '' Icc u₀ t) :=
      le_csSup hBdd (mem_image_of_mem _ (show t ∈ Icc u₀ t from ⟨ht.1,le_rfl⟩))
    exact hh.trans (hMGCentreValue t ht)
  have hrad : ∀ t ∈ Ico u₀ a, r (t,a) ∈ Icc 0 rs := by
    intro t ht
    have hp : (t,a) ∈ deltaP a := mem_deltaP_iff.mpr ⟨hu.1.trans ht.1,ht.2.le,le_rfl,ht.2⟩
    exact ⟨(hd.2.2.2.2.2.2.1 _ (hDp hp)).1,
      radius_decreasing hd hΛ hDp hv hu hρ hm haρ ht ht.2.le le_rfl⟩
  have hrs : 0 ≤ rs := (hrad u₀ ⟨le_rfl,hu.2⟩).1
  have hHmono : MonotoneOn H (Ici 0) := by
    intro x hx y hy hxy
    dsimp only [H]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy (by norm_num [σ])) (by positivity)
    · exact mul_le_mul_of_nonneg_left hxy (by positivity)
  have hXbound : ∀ t ∈ Ico u₀ a, ∀ b ∈ Icc 0 (r (t,a)), |X (uB D r t,b)| ≤ KX := by
    intro t ht b hb
    have hh := (hMGHolder t ht b hb).2.2.2.1
    have hb0 := hb.1
    have hbR := hb.2.trans (hrad t ht).2
    have hH := hHmono hb0 hrs hbR
    have htri : |X (uB D r t,b)| ≤ |X (uB D r t,b) - X (uB D r t,0)| + |X (uB D r t,0)| :=
      by simpa only [sub_add_cancel] using abs_add_le (X (uB D r t,b) - X (uB D r t,0)) (X (uB D r t,0))
    dsimp only [KX]
    linarith only [hh,hH,htri,hcentre t ht]
  refine ⟨?_,?_⟩
  · intro p hp hlate
    have hp' := mem_deltaP_iff.mp hp
    have ht : p.1 ∈ Ico u₀ a := ⟨hlate,hp'.2.2.2⟩
    have hrp : r p ∈ Icc 0 (r (p.1,a)) := by
      have hloc := hDp hp
      have hmD : ∀ s ∈ Icc p.2 a, (p.1,s) ∈ deltaP a := fun s hs =>
        mem_deltaP_iff.mpr ⟨hp'.1,hp'.2.1.trans hs.1,hs.2,hp'.2.2.2⟩
      have hmono := mono_convex (convex_Icc p.2 a)
        (fun s hs => MassGap194.line_deriv (dn_dr hd.2.2.2.2.2.1 (hDp (hmD s hs)))
          (fun s hs => hDp (hmD s hs)))
        (fun s hs => (hv _ (hmD s hs)).le)
      exact ⟨(hd.2.2.2.2.2.2.1 _ hloc).1,
        hmono ⟨le_rfl,hp'.2.2.1⟩ ⟨hp'.2.2.1,le_rfl⟩ hp'.2.2.1⟩
    let q := chartMap (uB D r) r p
    have hq : q ∈ U := ⟨p,hp,rfl⟩
    have hholder := hMGHolder p.1 ht (r p) hrp
    have hL1 : |X q| ≤ KX := hXbound p.1 ht (r p) hrp
    have hL2 : |w q| ≤ Mstar + (2 * Kψ / σ) * rs ^ (σ / 2) := by
      have hb := Real.rpow_le_rpow hrp.1 (hrp.2.trans (hrad p.1 ht).2) (by norm_num [σ] : 0 ≤ σ / 2)
      have hcoef : 0 ≤ 2 * Kψ / σ := by positivity
      have hh := mul_le_mul_of_nonneg_left hb hcoef
      have hc := hcentre p.1 ht
      rw [hholder.2.2.2.2] at hc
      have htri : |w q| ≤ |w q - w (uB D r p.1,0)| + |w (uB D r p.1,0)| :=
        by simpa only [sub_add_cancel] using abs_add_le (w q - w (uB D r p.1,0)) (w (uB D r p.1,0))
      have hwvariation : |w q - w (uB D r p.1,0)| ≤ (2 * Kψ / σ) * r p ^ (σ / 2) := hholder.1
      linarith only [hwvariation,hh,hc,htri]
    have hg := mgGeom_noC3 hΛ hρ hm hd ha hDp hv p hp (hp'.2.2.1.trans haρ)
    have hL3 : |bondiY D r φ a q| ≤ (501/1000 : ℝ) * KX := by
      by_cases hpos : 0 < r p
      · rw [clause_avg hΛ hd ha hDp hv q hq hpos,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
        have havg := radial_weighted_average_bound (b := r p) (M := (1002/1000 : ℝ) * KX) hpos
          (f := fun y => gb (uB D r p.1,y) * X (uB D r p.1,y)) (by
            intro y hy
            obtain ⟨v,hvI,hvP,he⟩ := section_mem hΛ hd hDp hv hu ht ⟨hy.1.le,hy.2.trans hrp.2⟩
            have hgeom := mgGeom_noC3 hΛ hρ hm hd ha hDp hv (p.1,v) hvP (hvI.2.trans haρ)
            rw [he] at hgeom
            have hsmall := small_radius_gammabar_bound hδ hδ1 hrs
              ⟨hy.1.le,(hy.2.trans hrp.2).trans (hrad p.1 ht).2⟩ hS1 hgeom.2.1.2
            have hnonneg : 0 ≤ gb (uB D r p.1,y) := by linarith only [hgeom.2.1.1]
            rw [abs_mul,abs_of_nonneg hnonneg]
            exact mul_le_mul hsmall (hXbound p.1 ht y ⟨hy.1.le,hy.2.trans hrp.2⟩)
              (abs_nonneg _) (by norm_num))
        have hh := mul_le_mul_of_nonneg_left havg (by norm_num : (0:ℝ) ≤ 1/2)
        dsimp only [q,chartMap]
        exact hh.trans_eq (by ring)
      · have hz : r p = 0 := le_antisymm (le_of_not_gt hpos) hrp.1
        have he : q = (uB D r p.1,0) := by dsimp only [q,chartMap]; rw [hz]
        have hgb0 := (clause_gamma hΛ hd ha hDp hv _ hq hz).1
        rw [he] at hgb0
        change gb (uB D r p.1,0) = 1 at hgb0
        have hxw := hholder.2.2.2.2
        change X (uB D r p.1,0) = w (uB D r p.1,0) at hxw
        have hY : bondiY D r φ a q = X q / 2 := by
          unfold bondiY
          change w q - 1/2 * gb q * X q = X q / 2
          rw [he,hgb0,hxw]
          ring
        rw [hY,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        have hKX : 0 ≤ KX := (abs_nonneg _).trans hL1
        linarith only [hL1,hKX]
    have hdom : q ∈ bondiDomain D r u₀ a := ⟨p,⟨hlate,hp'.2⟩,rfl⟩
    have hmass := (mgReg_regularRegion hΛ hd hρ hm).2.2 p (hDp hp) (hp'.2.2.1.trans haρ)
    exact ⟨hL1,hL2,hL3,(fun hpos => ⟨hwr q hdom hpos,hholder.2.2.1 hpos⟩),
      ⟨hmass.2.2.1,hmass.2.2.2⟩,hg⟩
  · apply mgLip_remainder_finite_of_massGap hΛ hd hρ hm haρ
    have hclosed := (remainderRegion_isCompact u₀ a).isClosed
    rw [hclosed.closure_eq]
    intro p hp
    exact hDp (mem_deltaP_iff.mpr ⟨hp.1,hp.2.2.1,hp.2.2.2,hp.2.1.trans_lt hu.2⟩)

end CriticalCollapse.MgEndB
