module

public import CriticalCollapse.Proofs.Remainder.CentreGaugeExtension
public import CriticalCollapse.Proofs.Remainder.MixedCutoffAgreement
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate

@[expose] public section

namespace CriticalCollapse.Remainder
open Set DoubleNull Geom LocRi191

/-- Definition 6.2 and Proposition 6.5 (L.2747–2758). Charts defined
from the outgoing cone vertex suffice to compare two mixed developments
on a common physical interval, even when their lower cone and upper
chart cutoffs differ. The lapse is compared with its outgoing Jacobian. -/
theorem mixedDevelopment_agreement_on_outgoing_chart_overlap
    {Λ a a' b X X' l s W Y Z : ℝ} {H Hi K Ki f : ℝ → ℝ}
    {Ωd rd φd Ωe re φe : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : max a a' < b) (hls : l < s) (hsW : s ≤ W)
    (hYX : Y ≤ X) (hZX : Z ≤ X')
    (hH : IsIncrDiffeoOn 4 H Hi (Icc l W) (Icc b Y))
    (hK : IsIncrDiffeoOn 4 K Ki (Icc l W) (Icc b Z))
    (hVertex : H l = b) (hPrefix : EqOn H K (Icc l s))
    (d : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X) centerLine f Ωd rd φd)
    (e : BackwardDevelopment 3 Λ (kM a' b X') (dataM a' b X') centerLine f Ωe re φe)
    (hData : ∀ v ∈ Icc l W,
      d.radius (b,H v) = e.radius (b,K v) ∧ d.scalar (b,H v) = e.scalar (b,K v))
    (hSlope : ∀ x ∈ Icc b Y, 0 < partialV d.domain d.radius (b,x)) :
    ∀ u ∈ Icc (max a a') b, ∀ v ∈ Icc l W,
      (u,H v) ∈ d.domain → (u,K v) ∈ e.domain →
      d.lapse (u,H v)*derivWithin H (Icc l W) v =
        e.lapse (u,K v)*derivWithin K (Icc l W) v ∧
      d.radius (u,H v) = e.radius (u,K v) ∧
      d.scalar (u,H v) = e.scalar (u,K v) := by
  let g := K ∘ Hi
  let gi := H ∘ Ki
  let G := fun x => if x ≤ b then x else g x
  let Gi := fun x => if x ≤ b then x else gi x
  have hl : l ∈ Icc l W := ⟨le_rfl,hls.le.trans hsW⟩
  have hs : s ∈ Icc l W := ⟨hls.le,hsW⟩
  have hbs : b < H s := hVertex ▸ hH.strictMonoOn hl hs hls
  have hsZ : H s ≤ Z := (hPrefix ⟨hls.le,le_rfl⟩).trans_le (hK.mapsTo hs).2
  have hg : IsIncrDiffeoOn 4 g gi (Icc b Y) (Icc b Z) :=
    BnChainA.bnc01_diffeomorphism_comp hH.symm hK
  have hFix : EqOn g id (Icc b (H s)) := by
    intro x hx
    have hx' : x ∈ Icc b Y := ⟨hx.1,hx.2.trans (hH.mapsTo hs).2⟩
    have hv := hH.mapsTo_inv hx'
    have hvs : Hi x ≤ s := (hH.strictMonoOn.le_iff_le hv hs).mp
      (by rw [hH.rightInvOn hx']; exact hx.2)
    exact (hPrefix ⟨hv.1,hvs⟩).symm.trans (hH.rightInvOn hx')
  have ha' : a' < b := (le_max_right a a').trans_lt ha
  obtain ⟨hG,hEq,hCentre⟩ :=
    mixedGauge_extendBelowVertex ha'.le hbs (hH.mapsTo hs).2 hsZ hg hFix
  have hY : b < Y := hbs.trans_le (hH.mapsTo hs).2
  let E := mixedDevelopment_restrictCutoffs e le_rfl ha' (hbs.trans_le hsZ) hZX
  have hMin : min X Y = Y := min_eq_right hYX
  have hOn (v : ℝ) (hv : v ∈ Icc l W) : G (H v) = K v :=
    (hEq (hH.mapsTo hv)).trans (congrArg K (hH.leftInvOn hv))
  have hOut (x : ℝ) (hx : x ∈ Icc b (min X Y)) :
      rd (b,x) = re (b,G x) ∧ φd (b,x) = φe (b,G x) := by
    rw [hMin] at hx
    have hv := hH.mapsTo_inv hx
    have h1 := hData (Hi x) hv
    have h2 := hOn (Hi x) hv
    rw [← h2,hH.rightInvOn hx] at h1
    have hd : (b,x) ∈ dataM a b X :=
      Or.inr ⟨rfl,hx.1,hx.2.trans hYX⟩
    have hEqx : G x = g x := hEq hx
    have hGx : G x ∈ Icc b Z := by rw [hEqx]; exact hg.mapsTo hx
    have he : (b,G x) ∈ dataM a' b X' :=
      Or.inr ⟨rfl,hGx.1,hGx.2.trans hZX⟩
    exact ⟨(d.data.2.1 hd).symm.trans (h1.1.trans (e.data.2.1 he)),
      (d.data.2.2 hd).symm.trans (h1.2.trans (e.data.2.2 he))⟩
  have hSlope' (x : ℝ) (hx : x ∈ Icc b (min X Y)) := hSlope x (hMin ▸ hx)
  have hMinLt : b < min X Y := by rw [hMin]; exact hY
  obtain ⟨hΩ,hr,hφ⟩ := mixedDevelopment_agreement_after_gauge_change
    (Y := Y) (g := G) (gi := Gi) hΛ ha hMinLt hG hCentre d E hOut hSlope'
  intro u hu v hv hd he
  have heK := e.sub he
  have he' : (u,K v) ∈ E.domain :=
    ⟨he,⟨heK.1,heK.2.1,heK.2.2.1,(hK.mapsTo hv).2⟩⟩
  have hp : (u,H v) ∈ d.domain ∩
      ((fun p : ℝ × ℝ => (p.1,G p.2)) ⁻¹' E.domain ∩ kM a' b Y) :=
    ⟨hd, by change (u,G (H v)) ∈ E.domain; rwa [hOn v hv],
      (le_max_right a a').trans hu.1, hu.2, hu.2.trans (hH.mapsTo hv).1, (hH.mapsTo hv).2⟩
  have hMap : MapsTo H (Icc l W) (Icc a' Y) :=
    fun _ hx => Icc_subset_Icc_left ha'.le (hH.mapsTo hx)
  have hJac : derivWithin G (Icc a' Y) (H v)*derivWithin H (Icc l W) v =
      derivWithin K (Icc l W) v := by
    have h := (hG.hasDerivWithinAt (by norm_num) (hMap hv)).comp v
      (hH.hasDerivWithinAt (by norm_num) hv) hMap
    exact ((h.congr (fun x hx => (hOn x hx).symm) (hOn v hv).symm).derivWithin
      (hH.uniqueDiffOn _ hv)).symm
  have hΩp := hΩ hp
  change d.lapse (u,H v) = e.lapse (u,G (H v))*derivWithin G (Icc a' Y) (H v) at hΩp
  refine ⟨by rw [hΩp,hOn v hv,mul_assoc,hJac],?_,?_⟩
  · have h := hr hp
    change d.radius (u,H v) = e.radius (u,G (H v)) at h
    rwa [hOn v hv] at h
  · have h := hφ hp
    change d.scalar (u,H v) = e.scalar (u,G (H v)) at h
    rwa [hOn v hv] at h

/-- Definition 6.2, BNC-01 chart choices. The common cone profile
identifies the mixed fields in physical labels when the constructions
choose different transition points and different positive upper labels.
The interval of agreement extends to the smaller upper physical label. -/
theorem mixedDevelopment_agreement_bnc01_charts
    {n : ℕ} (hn : 1 ≤ n) {Λ a a' b s₁ s₂ V₁ V₂ : ℝ}
    {f R P : ℝ → ℝ} {Ωd rd φd Ωe re φe : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : max a a' < b)
    (hbs₁ : b < s₁) (hbs₂ : b < s₂) (hs₁ : s₁ < 0) (hs₂ : s₂ < 0)
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) :
    let H := BnChainA.bnc01CommonCoordinate n s₁
    let K := BnChainA.bnc01CommonCoordinate n s₂
    let l := B0.b0VGamma n b
    let W := min V₁ V₂
    ∀ (d : BackwardDevelopment 3 Λ (kM a b (H V₁)) (dataM a b (H V₁)) centerLine f Ωd rd φd)
      (e : BackwardDevelopment 3 Λ (kM a' b (K V₂)) (dataM a' b (K V₂)) centerLine f Ωe re φe),
    (∀ v ∈ Icc l V₁, d.radius (b,H v) = R v ∧ d.scalar (b,H v) = P v) →
    (∀ v ∈ Icc l V₂, e.radius (b,K v) = R v ∧ e.scalar (b,K v) = P v) →
    (∀ x ∈ Icc b (H W), 0 < partialV d.domain d.radius (b,x)) →
    ∀ u ∈ Icc (max a a') b, ∀ v ∈ Icc l W,
      (u,H v) ∈ d.domain → (u,K v) ∈ e.domain →
      d.lapse (u,H v)*derivWithin H (Icc l W) v =
        e.lapse (u,K v)*derivWithin K (Icc l W) v ∧
      d.radius (u,H v) = e.radius (u,K v) ∧
      d.scalar (u,H v) = e.scalar (u,K v) := by
  intro H K l W d e hDataD hDataE hSlope
  let s := min s₁ s₂
  let w := B0.b0Vchart n s
  have hs : s < 0 := (min_le_left _ _).trans_lt hs₁
  have hb : b < 0 := hbs₁.trans hs₁
  have hbs : b < s := lt_min hbs₁ hbs₂
  have hlw : l < w := (B0.b0Vchart_lt_iff hn hb hs).2 hbs
  have hwW : w < W := (B0.b0Vchart_neg hs).trans (lt_min hV₁ hV₂)
  have hVertexH : H l = b := BnChainA.bnc01_common_centre hn hs₁ hbs₁.le
  have hVertexK : K l = b := BnChainA.bnc01_common_centre hn hs₂ hbs₂.le
  have hH := (BnChainA.bnc01_common_compact_charts hn hs₁ (hlw.trans hwW)).1
  have hK := (BnChainA.bnc01_common_compact_charts hn hs₂ (hlw.trans hwW)).1
  change IsIncrDiffeoOn 4 H (Function.invFunOn H (Icc l W)) (Icc l W) (Icc (H l) (H W)) at hH
  change IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc l W)) (Icc l W) (Icc (K l) (K W)) at hK
  rw [hVertexH] at hH
  rw [hVertexK] at hK
  have hPrefix : EqOn H K (Icc l w) := by
    intro x hx
    have hx0 : x < 0 := hx.2.trans_lt (B0.b0Vchart_neg hs)
    let z := B0.b0vOfV n x
    have hz : z < 0 := B0.b0vOfV_neg hx0
    have hzV : B0.b0Vchart n z = x := B0.b0Vchart_b0vOfV hn hx0
    have hzs : z ≤ s := (B0.b0Vchart_le_iff hn hz hs).1 (hzV.symm ▸ hx.2)
    rw [← hzV]
    exact (BnChainA.bnc01_common_centre hn hs₁ (hzs.trans (min_le_left _ _))).trans
      (BnChainA.bnc01_common_centre hn hs₂ (hzs.trans (min_le_right _ _))).symm
  have hUpperH : H W ≤ H V₁ :=
    (BnChainA.bnc01_common_smooth hn hs₁).2.1.monotone (min_le_left _ _)
  have hUpperK : K W ≤ K V₂ :=
    (BnChainA.bnc01_common_smooth hn hs₂).2.1.monotone (min_le_right _ _)
  apply mixedDevelopment_agreement_on_outgoing_chart_overlap hΛ ha hlw hwW.le
    hUpperH hUpperK hH hK hVertexH hPrefix d e _ hSlope
  intro v hv
  obtain ⟨hrD,hφD⟩ := hDataD v (Icc_subset_Icc_right (min_le_left _ _) hv)
  obtain ⟨hrE,hφE⟩ := hDataE v (Icc_subset_Icc_right (min_le_right _ _) hv)
  exact ⟨hrD.trans hrE.symm,hφD.trans hφE.symm⟩

end CriticalCollapse.Remainder
