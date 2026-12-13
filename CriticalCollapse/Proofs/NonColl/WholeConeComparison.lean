module

public import CriticalCollapse.Proofs.NonColl.RetainedRadiusChart
public import CriticalCollapse.Proofs.NonColl.PrescribedMatchingCone
public import CriticalCollapse.Proofs.BnChainA.JacobianChart
public import CriticalCollapse.Proofs.NonColl.FullWidthConeConvergence
public import CriticalCollapse.Proofs.NonColl.MovingConeConvergence
public import CriticalCollapse.Proofs.NonColl.SharedPhysicalCone

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 B0x287 B0ChainB BnChainA DoubleNull Elem Geom LocRi191
open scoped ContDiff

/-- Graph node BN-10 (BRANCH-NEGATIVE L.307–326). The retained comparison
endpoint in the exterior integral chart lies strictly inside the
actual Definition 6.1 whole-cone chart. The old exterior cutoff and
the integrated coordinate keep their respective domains. -/
theorem bn10_cutInWholeConeChart
    {n : ℕ} {a V₀ ε Vsharp : ℝ} {Ω r : ℝ × ℝ → ℝ} {K : ℝ → ℝ}
    (ht : uEps ε ∈ Ico a 0) (hV₀ : 0 < V₀)
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt a V₀))
    (hr : ContDiffOn ℝ 4 r (regionExt a V₀))
    (hΩpos : ∀ V ∈ Icc 0 V₀, 0 < Ω (uEps ε,V))
    (hrpos : ∀ V ∈ Icc 0 V₀, 0 < partialV (regionExt a V₀) r (uEps ε,V))
    (hK : StrictMonoOn K (Icc (b0VGamma n (uEps ε)) V₀))
    (hKt : K (b0VGamma n (uEps ε)) = uEps ε)
    (hsharp : 0 < Vsharp) (hwidth : Vsharp < bnTildeV n a V₀ Ω r ε V₀) :
    let T := bnTildeV n a V₀ Ω r ε
    let V := Function.invFunOn T (Icc 0 V₀) Vsharp
    V ∈ Ioo 0 V₀ ∧ T V = Vsharp ∧ uEps ε < K 0 ∧ K 0 < K V ∧ K V < K V₀ := by
  intro T V
  have hD := bn10i_coordinate_derivative (n := n) hV₀ ht hΩ hr hΩpos hrpos
  have hT0 : T 0 = 0 := by simp [T,bnTildeV]
  have hTc : ContinuousOn T (Icc 0 V₀) :=
    fun s hs => (hD s hs).1.continuousWithinAt
  have hTm : StrictMonoOn T (Icc 0 V₀) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hTc
    · exact fun s hs => (hD s (interior_subset hs)).1.mono interior_subset
    · intro s hs
      unfold bnTildeJacobian
      exact Real.rpow_pos_of_pos
        (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr ht.2.ne) _))
          (div_pos (hΩpos s (interior_subset hs)) (hrpos s (interior_subset hs)))) _
  have hImage := hTc.image_Icc_of_monotoneOn hV₀.le hTm.monotoneOn
  rw [hT0] at hImage
  have hBij : BijOn T (Icc 0 V₀) (Icc 0 (T V₀)) := by
    rw [← hImage]
    exact ⟨mapsTo_image _ _,hTm.injOn,surjOn_image _ _⟩
  have hMem : Vsharp ∈ Icc 0 (T V₀) := ⟨hsharp.le,hwidth.le⟩
  have hV : V ∈ Icc 0 V₀ := hBij.surjOn.mapsTo_invFunOn hMem
  have hTV : T V = Vsharp := hBij.invOn_invFunOn.2 hMem
  have hV' : V ∈ Ioo 0 V₀ := by
    refine ⟨hV.1.lt_of_ne ?_,hV.2.lt_of_ne ?_⟩
    · intro h
      rw [← h,hT0] at hTV
      exact hsharp.ne' hTV.symm
    · intro h
      rw [h] at hTV
      exact hwidth.ne hTV.symm
  have hL : b0VGamma n (uEps ε) < 0 := b0Vchart_neg ht.2
  have hsub : Icc (0 : ℝ) V₀ ⊆ Icc (b0VGamma n (uEps ε)) V₀ :=
    Icc_subset_Icc hL.le le_rfl
  have h0 := hsub ⟨le_rfl,hV₀.le⟩
  exact ⟨hV',hTV,hKt ▸ hK ⟨le_rfl,hL.le.trans hV₀.le⟩ h0 hL,
    hK h0 (hsub hV) hV'.1,hK (hsub hV) (hsub ⟨hV₀.le,le_rfl⟩) hV'.2⟩

/-- Graph node BN-10(iv) (BRANCH-NEGATIVE L.323–326). The physical
comparison and full-width area-radius charts are obtained in the
whole-cone gauge of Definition 6.1 from its prescribed cone expansion. -/
theorem bn10_radiusCharts_inWholeConeChart
    {n : ℕ} {Λ a V₀ ε Vsharp : ℝ}
    {Ωbg rbg Ωd rd φd : ℝ × ℝ → ℝ} {K centreDatum : ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a (uEps ε) (K V₀))
      (dataM a (uEps ε) (K V₀)) centerLine centreDatum Ωd rd φd)
    (hΛ : Λ < 0) (ha : a < uEps ε) (ht : uEps ε < 0) (hV₀ : 0 < V₀)
    (hΩ : ContDiffOn ℝ 3 Ωbg (regionExt a V₀))
    (hr : ContDiffOn ℝ 4 rbg (regionExt a V₀))
    (hΩpos : ∀ V ∈ Icc 0 V₀, 0 < Ωbg (uEps ε,V))
    (hrpos : ∀ V ∈ Icc 0 V₀, 0 < partialV (regionExt a V₀) rbg (uEps ε,V))
    (hK : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n (uEps ε)) V₀))
      (Icc (b0VGamma n (uEps ε)) V₀) (Icc (uEps ε) (K V₀)))
    (hsharp : 0 < Vsharp) (hwidth : Vsharp < bnTildeV n a V₀ Ωbg rbg ε V₀)
    (hEnd : (a,K V₀) ∈ d.domain)
    (hCone : ∀ v ∈ Icc (uEps ε) (K V₀),
      0 < derivWithin (fun s => rd (uEps ε,s)) (Icc (uEps ε) (K V₀)) v) :
    let T := bnTildeV n a V₀ Ωbg rbg ε
    let z := K (Function.invFunOn T (Icc 0 V₀) Vsharp)
    let R := fun v => d.radius (a,v)
    uEps ε < z ∧ z < K V₀ ∧
      ∀ b ∈ Icc z (K V₀),
        let I := Icc a b
        let J := Icc 0 (R b)
        let ξ := Function.invFunOn R I
        ContDiffOn ℝ 4 R I ∧ StrictMonoOn R I ∧ BijOn R I J ∧
          InvOn ξ R I J ∧ MapsTo ξ J I ∧ ContDiffOn ℝ 4 ξ J ∧
          ContDiffOn ℝ 3 (fun ρ => d.scalar (a,ξ ρ)) J := by
  intro T z R
  have hLI : b0VGamma n (uEps ε) ∈ Icc (b0VGamma n (uEps ε)) V₀ :=
    ⟨le_rfl,((b0Vchart_neg ht).trans hV₀).le⟩
  have hImg := hK.mapsTo hLI
  have htMem : uEps ε ∈ Icc (uEps ε) (K V₀) := ⟨le_rfl,hImg.1.trans hImg.2⟩
  have hPre := hK.mapsTo_inv htMem
  have hKt : K (b0VGamma n (uEps ε)) = uEps ε :=
    le_antisymm ((hK.strictMonoOn.monotoneOn hLI hPre hPre.1).trans_eq (hK.rightInvOn htMem))
      hImg.1
  obtain ⟨_,_,ht₀,h₀z,hzX⟩ :=
    bn10_cutInWholeConeChart ⟨ha.le,ht⟩ hV₀ hΩ hr hΩpos hrpos hK.strictMonoOn hKt hsharp hwidth
  have htz : uEps ε < z := ht₀.trans h₀z
  have htX := htz.trans hzX
  have hFull : d.domain = kM a (uEps ε) (K V₀) :=
    Subset.antisymm d.sub (fun p hp => d.past.2 _ hEnd p hp ⟨hp.1,hp.2.2.2⟩)
  exact ⟨htz,hzX,fun b hb => bn10_radialParametrization_of_fullBackwardDevelopment
    d hΛ.le ha htX ((ha.trans htz).trans_le hb.1) hb.2 hFull hCone⟩

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(BNASM-CLOSE §§5–6). Use the complete BN-05e comparison in the
Definition 6.1 whole-cone chart of each maximal backward solution.
Once those developments reach old V₀, both radius charts and the
identification of the model-gauge datum follow in the same fields. -/
theorem mainNoncollapsingProposition_convergenceOnCIn_of_wholeConeFamily
    {n : ℕ} (hn : 4 ≤ n) {Λ η a V₀ Vsharp κ Cbg εdiff : ℝ}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    {r φ Ωd rd φd : ℝ → ℝ × ℝ → ℝ} {K centreDatum : ℝ → ℝ → ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hsharp : 0 < Vsharp) (hV : Vsharp ≤ V₀)
    (hκ : 0 < κ) (hCbg : 0 < Cbg) (hεdiff : 0 < εdiff) (hεcap : εdiff ≤ 1)
    (hCutoff : Vsharp ≤ min 1 (κ / (2 * Cbg)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) * V₀ / 2)
    (hBackground :
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωbg rbg φbg ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ωbg) (b0D a) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0, rbg (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a V₀) Ωbg rbg (u,b0VGamma n u) = 0 ∧
        φbg (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n a V₀) rbg (u,b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hΩupper : ∀ p ∈ regionExt a V₀, Ωbg p ≤ Cbg * |p.1| ^ (b0c n ^ 2))
    (hExteriorExpansion : ∀ p ∈ regionExt a V₀,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt a V₀) rbg p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))
    (hBackward : ∀ ε ∈ Ioo (0 : ℝ) εdiff,
      let t := uEps ε
      let I := Icc (b0VGamma n t) V₀
      let X := K ε V₀
      a < t ∧ t < 0 ∧
      IsIncrDiffeoOn 4 (K ε) (Function.invFunOn (K ε) I) I (Icc t X) ∧
      (∀ V ∈ I, rd ε (t,K ε V) = rbg (t,V) ∧
        φd ε (t,K ε V) = (1-ε) * φbg (t,V)) ∧
      ∃ d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine
          (centreDatum ε) (Ωd ε) (rd ε) (φd ε),
        (a,X) ∈ d.domain ∧ d.radius = r ε ∧ d.scalar = φ ε)
    (hBN05e :
      let comparison := fun ε w => K ε
        (Function.invFunOn (bnTildeV n a V₀ Ωbg rbg ε) (Icc 0 V₀) w)
      let R := fun ε v => r ε (a,v)
      let d := fun ε ρ => φ ε (a,Function.invFunOn (R ε) (Icc a (comparison ε Vsharp)) ρ)
      let d₀ := initialScalar n a V₀ rbg φbg
      ∃ C > 0, ∀ ε ∈ Ioo (0 : ℝ) εdiff,
        (∀ i ≤ 2, ∀ ρ ∈ Icc 0 (R ε (comparison ε Vsharp)),
          |iteratedDerivWithin i (d ε) (Icc 0 (R ε (comparison ε Vsharp))) ρ -
            iteratedDerivWithin i d₀ (Icc 0 (rbg (a,V₀))) ρ| ≤ C * ε) ∧
        ∀ w ∈ Icc 0 Vsharp,
          |R ε (comparison ε w) - rbg (a,w)| ≤ C * ε * |a| ^ (b0c n ^ 2 + 2 - 2 * η)) :
    let d₀ := initialScalar n a V₀ rbg φbg
    let X := fun ε => K ε V₀
    let R := fun ε v => r ε (a,v)
    let rIn := rbg (a,Vsharp / 2)
    let datum := fun ε ρ => φ ε (a,Function.invFunOn (fun v => 2 * R ε v) (Icc a (X ε)) (2 * ρ))
    ∃ εfam > 0, ∃ C > 0,
      εfam ≤ εdiff ∧ ContDiffOn ℝ 2 d₀ (Icc 0 rIn) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εfam,
        rIn < R ε (X ε) ∧ ContDiffOn ℝ 3 (datum ε) (Icc 0 rIn) ∧
        (∀ ρ ∈ Icc 0 rIn, ∀ v ∈ Icc a (X ε), R ε v = ρ → datum ε ρ = φ ε (a,v)) ∧
        ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
          |iteratedDerivWithin i (datum ε) (Icc 0 rIn) ρ -
            iteratedDerivWithin i d₀ (Icc 0 rIn) ρ| ≤ C * ε := by
  intro d₀ X R rIn datum
  let comparison := fun ε w => K ε
    (Function.invFunOn (bnTildeV n a V₀ Ωbg rbg ε) (Icc 0 V₀) w)
  have hV₀ := hsharp.trans_le hV
  have hSub : regionExt a V₀ ⊆ b0P n a V₀ := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hΩ := hBackground.1.2.2.1.mono hSub
  have hr := hBackground.1.2.2.2.1.mono hSub
  have hΩpos (p : ℝ × ℝ) (hp : p ∈ regionExt a V₀) :=
    hBackground.1.2.2.2.2.2.1 p (hSub hp)
  have hrpos (p : ℝ × ℝ) (hp : p ∈ regionExt a V₀) :
      0 < partialV (regionExt a V₀) rbg p :=
    (hExteriorExpansion p hp).2.trans_le (hExteriorExpansion p hp).1
  have hMap : MapsTo (fun V : ℝ => (a,V)) (Icc 0 V₀) (regionExt a V₀) :=
    fun V hV => ⟨le_rfl,ha,hV.1,hV.2⟩
  have hs (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      HasDerivWithinAt (fun V => rbg (a,V)) (partialV (regionExt a V₀) rbg (a,V)) (Icc 0 V₀) V :=
    Bnc181.hasDerivWithinAt_slice_v (hr.differentiableOn (by norm_num) _ (hMap hV)) hMap
  have hBgDiff : DifferentiableOn ℝ (fun V => rbg (a,V)) (Icc 0 V₀) :=
    fun V hV => (hs V hV).differentiableWithinAt
  have hBgLower (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      κ / 4 * |a| ^ (b0c n ^ 2 + 2) ≤ derivWithin (fun V => rbg (a,V)) (Icc 0 V₀) V := by
    rw [(hs V hV).derivWithin (uniqueDiffOn_Icc hV₀ V hV)]
    exact (hExteriorExpansion _ (hMap hV)).1
  have hRadius := (b0Rpos_fromSolution_of_inputs hn hΛ ha hBackground hExteriorExpansion hV₀).2
    (a,Vsharp / 2) (hMap ⟨by positivity,by linarith⟩)
  have hrIn : 0 < rIn := hRadius.2.2.trans_le (hRadius.2.1.trans hRadius.1)
  have hDatum₀ : ContDiffOn ℝ 2 d₀ (Icc 0 (rbg (a,V₀))) := by
    have hMap₀ : MapsTo (fun V => (a,V)) (Icc (b0VGamma n a) V₀) (b0P n a V₀) :=
      fun V hV => ⟨le_rfl,ha,hV.1,hV.2⟩
    have hGauge := b0GaugeFf_fromSolution_of_inputs hn hΛ ha hBackground hExteriorExpansion hV₀
    let F := gaugeF a rbg
    let I := Icc (b0VGamma n a) V₀
    have hL : b0VGamma n a < V₀ := (b0Vchart_neg ha).trans hV₀
    have hDiffeo := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
      ordConnected_Icc ⟨_,⟨le_rfl,hL.le⟩,_,⟨hL.le,le_rfl⟩,hL.ne⟩ hGauge.1
      (by norm_num) (fun V hV => (hGauge.2.1 V hV).2)
    have hImage : F '' I = Icc 0 (2 * rbg (a,V₀)) := by
      rw [hGauge.1.continuousOn.image_Icc_of_monotoneOn hL.le hDiffeo.strictMonoOn.monotoneOn,
        hGauge.2.2.1]
      rfl
    have hScale : MapsTo (fun ρ : ℝ => 2 * ρ) (Icc 0 (rbg (a,V₀))) (F '' I) := by
      rw [hImage]
      exact fun ρ hρ => ⟨mul_nonneg (by norm_num) hρ.1,mul_le_mul_of_nonneg_left hρ.2 (by norm_num)⟩
    have hφ := hBackground.1.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hMap₀
    have hInv : ContDiffOn ℝ 2 (Function.invFunOn F I) (F '' I) :=
      hDiffeo.contDiffOn_inv.of_le (by norm_num)
    exact ((hφ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp hInv
      hDiffeo.mapsTo_inv).comp (by fun_prop) hScale
  have hCharts (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) εdiff) :
      let z := comparison ε Vsharp
      z < X ε ∧ ∀ b ∈ Icc z (X ε),
        let I := Icc a b
        let J := Icc 0 (R ε b)
        let ξ := Function.invFunOn (R ε) I
        ContDiffOn ℝ 4 (R ε) I ∧ StrictMonoOn (R ε) I ∧ BijOn (R ε) I J ∧
          InvOn ξ (R ε) I J ∧ MapsTo ξ J I ∧ ContDiffOn ℝ 4 ξ J ∧
          ContDiffOn ℝ 3 (fun ρ => φ ε (a,ξ ρ)) J := by
    obtain ⟨hat,ht,hK,hTrace,d,hEnd,hrEq,hφEq⟩ := hBackward ε hε
    have hPoint (V : ℝ) (hV : V ∈ Icc 0 V₀) :
        (uEps ε,V) ∈ regionExt a V₀ := ⟨hat.le,ht,hV.1,hV.2⟩
    obtain ⟨_,_,_,_,hCone,_,_⟩ := bn11_prescribedMatchingCone hn hΛ ha hV₀ ⟨hat.le,ht⟩
      hBackground hrpos (show V₀ ∈ Icc 0 V₀ from ⟨hV₀.le,le_rfl⟩) hK hTrace
    have hWidth := bn10_physicalCutWidth (n := n) ⟨hat.le,ht⟩ hε.1
      (hε.2.le.trans hεcap) hV₀ hsharp (by positivity : 0 < κ / 4) hCbg
      (by rwa [show 2 * (κ / 4) / Cbg = κ / (2 * Cbg) by
        field_simp [hCbg.ne']
        ring])
      hΩ hr (fun V hV => hΩpos _ (hPoint V hV)) (fun V hV => hΩupper _ (hPoint V hV))
      (fun V hV => (hExteriorExpansion _ (hPoint V hV)).1)
    obtain ⟨_,hzX,hChart⟩ := bn10_radiusCharts_inWholeConeChart d hΛ hat ht hV₀
      hΩ hr (fun V hV => hΩpos _ (hPoint V hV)) (fun V hV => hrpos _ (hPoint V hV))
      hK hsharp hWidth hEnd hCone
    exact ⟨hzX,by simpa only [R,hrEq,hφEq] using hChart⟩
  have hNested (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) εdiff) :
      let z := comparison ε Vsharp
      z ≤ X ε ∧ BijOn (R ε) (Icc a z) (Icc 0 (R ε z)) ∧
      StrictMonoOn (R ε) (Icc a (X ε)) := by
    intro z
    obtain ⟨hzX,hChartsε⟩ := hCharts ε hε
    exact ⟨hzX.le,(hChartsε z ⟨le_rfl,hzX.le⟩).2.2.1,
      (hChartsε (X ε) ⟨hzX.le,le_rfl⟩).2.1⟩
  obtain ⟨C,hC,hEst⟩ := hBN05e
  have hComparison := fun ε hε =>
    (hCharts ε hε).2 _ ⟨le_rfl,(hCharts ε hε).1.le⟩
  obtain ⟨εfam,hεfam,C',hC',hcap,hd₀,hConv⟩ :=
    mainNoncollapsingProposition_convergenceOnCIn_atMovingEndpoint_of_inputs
      (η := η) (d₀ := d₀) (φ := fun ε v => φ ε (a,v)) (comparison := comparison) (b := X)
      ha hsharp hV (by positivity : 0 < κ / 4) hεdiff hBgDiff hBgLower hrIn hNested
      ⟨C,hC,hDatum₀,fun ε hε => ⟨((hComparison ε hε).2.2.2.2.2.2.of_le (by norm_num)),
        hEst ε hε⟩⟩
  refine ⟨εfam,hεfam,C',hC',hcap,hd₀,?_⟩
  intro ε hε
  obtain ⟨_,hFull,_,hEstimate⟩ := hConv ε hε
  obtain ⟨hzX,hChartsε⟩ := hCharts ε ⟨hε.1,hε.2.trans_le hcap⟩
  obtain ⟨_,hMono,hBij,_,_,_,hReg⟩ := hChartsε (X ε) ⟨hzX.le,le_rfl⟩
  have hEq := bn11_radialDatum_eqOn_of_nestedCones (φ := fun v => φ ε (a,v)) le_rfl hBij hMono
  refine ⟨hFull,(hReg.congr hEq.symm).mono (Icc_subset_Icc le_rfl hFull.le),?_,hEstimate⟩
  intro ρ hρ v hv hR
  calc
    datum ε ρ = φ ε (a,Function.invFunOn (R ε) (Icc a (X ε)) ρ) :=
      (hEq (Icc_subset_Icc le_rfl hFull.le hρ)).symm
    _ = φ ε (a,v) := by rw [← hR, hBij.invOn_invFunOn.1 hv]

end CriticalCollapse.NonColl
