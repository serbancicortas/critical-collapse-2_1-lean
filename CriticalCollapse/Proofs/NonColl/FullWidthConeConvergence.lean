module

public import CriticalCollapse.Proofs.NonColl.ComparisonCutGeometry
public import CriticalCollapse.Proofs.NonColl.LandedExteriorCutoff
public import CriticalCollapse.Proofs.NonColl.MovingConeConvergence
public import CriticalCollapse.Proofs.NonColl.SharedPhysicalCone

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 BnChainA DoubleNull Elem Geom LocRi191

/-- Graph nodes BN-10(i) and D6-CUTOFFS (COVERING L.254–277).
For the same background and its standing constants, the fixed
comparison cutoff lies strictly inside the full exterior image. -/
theorem bn10_physicalCutWidth
    {n : ℕ} {a V₀ Vsharp c₀ C ε : ℝ} {Ω r : ℝ × ℝ → ℝ}
    (ht : uEps ε ∈ Ico a 0) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hV₀ : 0 < V₀) (hsharp : 0 < Vsharp) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hCutoff : Vsharp ≤ min 1 (2 * c₀ / C) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) * V₀ / 2)
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt a V₀))
    (hr : ContDiffOn ℝ 4 r (regionExt a V₀))
    (hΩpos : ∀ V ∈ Icc 0 V₀, 0 < Ω (uEps ε,V))
    (hΩupper : ∀ V ∈ Icc 0 V₀, Ω (uEps ε,V) ≤ C * |uEps ε| ^ (b0c n ^ 2))
    (hLower : ∀ V ∈ Icc 0 V₀,
      c₀ * |uEps ε| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt a V₀) r (uEps ε,V)) :
    Vsharp < bnTildeV n a V₀ Ω r ε V₀ := by
  let T := bnTildeV n a V₀ Ω r ε
  let κ := min 1 (2 * c₀ / C) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
  have hrpos (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      0 < partialV (regionExt a V₀) r (uEps ε,V) :=
    (mul_pos hc₀ (Real.rpow_pos_of_pos (abs_pos.mpr ht.2.ne) _)).trans_le (hLower V hV)
  have hDer := bn10i_coordinate_derivative (n := n) hV₀ ht hΩ hr hΩpos hrpos
  have hDiff : DifferentiableOn ℝ T (Icc 0 V₀) :=
    fun V hV => (hDer V hV).1.differentiableWithinAt
  have hκ (V : ℝ) (hV : V ∈ interior (Icc (0 : ℝ) V₀)) : κ ≤ deriv T V := by
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hV),
      (hDer V (interior_subset hV)).1.derivWithin (uniqueDiffOn_Icc hV₀ V (interior_subset hV))]
    have h := bn10_coveringJacobianLower (n := n) (κ := 4 * c₀)
      (by positivity) hC hε hε₁ (hΩpos V (interior_subset hV))
      (hΩupper V (interior_subset hV))
      (show 4 * c₀ / 4 * |uEps ε| ^ (b0c n ^ 2 + 2) ≤
          partialV (regionExt a V₀) r (uEps ε,V) from by
        rw [show 4 * c₀ / 4 = c₀ by ring]
        exact hLower V (interior_subset hV))
    simpa only [κ, show 4 * c₀ / (2 * C) = 2 * c₀ / C by ring] using h
  have hWidth := (convex_Icc 0 V₀).mul_sub_le_image_sub_of_le_deriv
    hDiff.continuousOn (hDiff.mono interior_subset) hκ
    0 ⟨le_rfl,hV₀.le⟩ V₀ ⟨hV₀.le,le_rfl⟩ hV₀.le
  have hZero : T 0 = 0 := by simp [T,bnTildeV]
  rw [sub_zero,hZero,sub_zero] at hWidth
  change Vsharp ≤ κ * V₀ / 2 at hCutoff
  change Vsharp < T V₀
  linarith

/-- Graph node BN-10(iv) (BRANCH-NEGATIVE L.323–326). On a backward
development reaching old V₀, the inverse exterior integral locates the
retained radius chart. Both radius charts come from the same fields,
with C4 inverses and C3 scalar data through their endpoints. -/
theorem bn10_radiusCharts_atPhysicalCut
    {n : ℕ} (hn : 1 ≤ n) {Λ a vCut V₀ Vsharp ε : ℝ}
    {Ωbg rbg Ωd rd φd : ℝ × ℝ → ℝ} {centreDatum : ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a (uEps ε) (bnc01CommonCoordinate n vCut V₀))
      (dataM a (uEps ε) (bnc01CommonCoordinate n vCut V₀)) centerLine centreDatum Ωd rd φd)
    (hΛ : Λ ≤ 0) (ha : a < uEps ε) (ht : uEps ε < vCut) (hcut : vCut < 0)
    (hV₀ : 0 < V₀) (hsharp : 0 < Vsharp)
    (hΩ : ContDiffOn ℝ 3 Ωbg (regionExt a V₀))
    (hr : ContDiffOn ℝ 4 rbg (regionExt a V₀))
    (hΩpos : ∀ V ∈ Icc 0 V₀, 0 < Ωbg (uEps ε,V))
    (hrpos : ∀ V ∈ Icc 0 V₀, 0 < partialV (regionExt a V₀) rbg (uEps ε,V))
    (hwidth : Vsharp < bnTildeV n a V₀ Ωbg rbg ε V₀)
    (hEnd : (a,bnc01CommonCoordinate n vCut V₀) ∈ d.domain)
    (hCone : ∀ v ∈ Icc (uEps ε) (bnc01CommonCoordinate n vCut V₀),
      0 < derivWithin (fun s => rd (uEps ε,s))
        (Icc (uEps ε) (bnc01CommonCoordinate n vCut V₀)) v) :
    let H := bnc01CommonCoordinate n vCut
    let T := bnTildeV n a V₀ Ωbg rbg ε
    let z := H (Function.invFunOn T (Icc 0 V₀) Vsharp)
    let R := fun v => d.radius (a,v)
    uEps ε < z ∧ z < H V₀ ∧
      ∀ b ∈ Icc z (H V₀),
        let I := Icc a b
        let J := Icc 0 (R b)
        let ξ := Function.invFunOn R I
        ContDiffOn ℝ 4 R I ∧ StrictMonoOn R I ∧ BijOn R I J ∧
          InvOn ξ R I J ∧ MapsTo ξ J I ∧ ContDiffOn ℝ 4 ξ J ∧
          ContDiffOn ℝ 3 (fun ρ => d.scalar (a,ξ ρ)) J := by
  intro H T z R
  obtain ⟨_,_,htH,hHz,hzX,_,_,_⟩ :=
    mainNoncollapsing_comparisonCutGeometry hn ha ht hcut hV₀ hΩ hr hΩpos hrpos hsharp hwidth
  have htz : uEps ε < z := htH.trans hHz
  have hfull : d.domain = kM a (uEps ε) (H V₀) := by
    refine Subset.antisymm d.sub ?_
    intro p hp
    exact d.past.2 _ hEnd p hp ⟨hp.1,hp.2.2.2⟩
  refine ⟨htz,hzX,?_⟩
  intro b hb
  exact bn10_radialParametrization_of_fullBackwardDevelopment d hΛ ha (htz.trans hzX)
    ((ha.trans htz).trans_le hb.1) hb.2 hfull hCone

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(BNASM-CLOSE §§5–6). Given the complete BN-05e conclusion on the
initial cone of a full-width backward family, derive the common radial
interval and convergence of the realized datum in the model gauge.
The actual retained cutoff is pulled back from the renormalized
exterior coordinate to the common BNC-01 coordinate. -/
theorem mainNoncollapsingProposition_convergenceOnCIn_of_fullWidthFamily
    {n : ℕ} (hn : 1 ≤ n) {Λ η a vCut V₀ Vsharp c₀ Cbg εdiff : ℝ}
    {Ωbg rbg : ℝ × ℝ → ℝ} {d₀ : ℝ → ℝ}
    {r φ Ωd rd φd : ℝ → ℝ × ℝ → ℝ} {centreDatum : ℝ → ℝ → ℝ}
    (hΛ : Λ ≤ 0) (ha : a < 0) (hcut : vCut < 0)
    (hsharp : 0 < Vsharp) (hV : Vsharp ≤ V₀) (hc₀ : 0 < c₀) (hCbg : 0 < Cbg)
    (hεdiff : 0 < εdiff) (hεcap : εdiff ≤ 1)
    (hCutoff : Vsharp ≤ min 1 (2 * c₀ / Cbg) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) * V₀ / 2)
    (hΩ : ContDiffOn ℝ 3 Ωbg (regionExt a V₀))
    (hr : ContDiffOn ℝ 4 rbg (regionExt a V₀))
    (hΩpos : ∀ p ∈ regionExt a V₀, 0 < Ωbg p)
    (hΩupper : ∀ p ∈ regionExt a V₀, Ωbg p ≤ Cbg * |p.1| ^ (b0c n ^ 2))
    (hrpos : ∀ p ∈ regionExt a V₀, 0 < rbg p)
    (hLower : ∀ p ∈ regionExt a V₀,
      c₀ * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt a V₀) rbg p)
    (hBackward : ∀ ε ∈ Ioo (0 : ℝ) εdiff,
      let t := uEps ε
      let X := bnc01CommonCoordinate n vCut V₀
      a < t ∧ t < vCut ∧
      ∃ d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine
          (centreDatum ε) (Ωd ε) (rd ε) (φd ε),
        (a,X) ∈ d.domain ∧ d.radius = r ε ∧ d.scalar = φ ε ∧
        ∀ v ∈ Icc t X, 0 < derivWithin (fun s => rd ε (t,s)) (Icc t X) v)
    (hBN05e :
      let H := bnc01CommonCoordinate n vCut
      let comparison := fun ε w => H (Function.invFunOn (bnTildeV n a V₀ Ωbg rbg ε)
        (Icc 0 V₀) w)
      let R := fun ε v => r ε (a,v)
      let d := fun ε ρ => φ ε (a,Function.invFunOn (R ε) (Icc a (comparison ε Vsharp)) ρ)
      ∃ C > 0, ContDiffOn ℝ 2 d₀ (Icc 0 (rbg (a,V₀))) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εdiff,
        ContDiffOn ℝ 2 (d ε) (Icc 0 (R ε (comparison ε Vsharp))) ∧
        (∀ i ≤ 2, ∀ ρ ∈ Icc 0 (R ε (comparison ε Vsharp)),
          |iteratedDerivWithin i (d ε) (Icc 0 (R ε (comparison ε Vsharp))) ρ -
            iteratedDerivWithin i d₀ (Icc 0 (rbg (a,V₀))) ρ| ≤ C * ε) ∧
        ∀ w ∈ Icc 0 Vsharp,
          |R ε (comparison ε w) - rbg (a,w)| ≤ C * ε * |a| ^ (b0c n ^ 2 + 2 - 2 * η)) :
    let X := bnc01CommonCoordinate n vCut V₀
    let R := fun ε v => r ε (a,v)
    let rIn := rbg (a,Vsharp / 2)
    let datum := fun ε ρ => φ ε (a,Function.invFunOn (fun v => 2 * R ε v) (Icc a X) (2 * ρ))
    ∃ εfam > 0, ∃ C > 0,
      εfam ≤ εdiff ∧ ContDiffOn ℝ 2 d₀ (Icc 0 rIn) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εfam,
        rIn < R ε X ∧ ContDiffOn ℝ 3 (datum ε) (Icc 0 rIn) ∧
        (∀ ρ ∈ Icc 0 rIn, ∀ v ∈ Icc a X, R ε v = ρ → datum ε ρ = φ ε (a,v)) ∧
        ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
          |iteratedDerivWithin i (datum ε) (Icc 0 rIn) ρ -
            iteratedDerivWithin i d₀ (Icc 0 rIn) ρ| ≤ C * ε := by
  intro X R rIn datum
  let comparison := fun ε w => bnc01CommonCoordinate n vCut
    (Function.invFunOn (bnTildeV n a V₀ Ωbg rbg ε) (Icc 0 V₀) w)
  have hV₀ := hsharp.trans_le hV
  have hMap : MapsTo (fun V : ℝ => (a,V)) (Icc 0 V₀) (regionExt a V₀) :=
    fun V hV => ⟨le_rfl,ha,hV.1,hV.2⟩
  have hs (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      HasDerivWithinAt (fun V => rbg (a,V)) (partialV (regionExt a V₀) rbg (a,V)) (Icc 0 V₀) V :=
    Bnc181.hasDerivWithinAt_slice_v (hr.differentiableOn (by norm_num) _ (hMap hV)) hMap
  have hBgDiff : DifferentiableOn ℝ (fun V => rbg (a,V)) (Icc 0 V₀) :=
    fun V hV => (hs V hV).differentiableWithinAt
  have hBgLower (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      c₀ * |a| ^ (b0c n ^ 2 + 2) ≤ derivWithin (fun V => rbg (a,V)) (Icc 0 V₀) V := by
    rw [(hs V hV).derivWithin (uniqueDiffOn_Icc hV₀ V hV)]
    exact hLower _ (hMap hV)
  have hrIn : 0 < rIn := hrpos _ (hMap ⟨by positivity,by linarith⟩)
  have hCharts (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) εdiff) :
      let z := comparison ε Vsharp
      z < X ∧ ∀ b ∈ Icc z X,
        let I := Icc a b
        let J := Icc 0 (R ε b)
        let ξ := Function.invFunOn (R ε) I
        ContDiffOn ℝ 4 (R ε) I ∧ StrictMonoOn (R ε) I ∧ BijOn (R ε) I J ∧
          InvOn ξ (R ε) I J ∧ MapsTo ξ J I ∧ ContDiffOn ℝ 4 ξ J ∧
          ContDiffOn ℝ 3 (fun ρ => φ ε (a,ξ ρ)) J := by
    obtain ⟨hat,ht,d,hEnd,hrEq,hφEq,hCone⟩ := hBackward ε hε
    have hPoint (V : ℝ) (hV : V ∈ Icc 0 V₀) :
        (uEps ε,V) ∈ regionExt a V₀ := ⟨hat.le,ht.trans hcut,hV.1,hV.2⟩
    have hwidth := bn10_physicalCutWidth (n := n) ⟨hat.le,ht.trans hcut⟩ hε.1
      (hε.2.le.trans hεcap) hV₀ hsharp hc₀ hCbg hCutoff hΩ hr
      (fun V hV => hΩpos _ (hPoint V hV)) (fun V hV => hΩupper _ (hPoint V hV))
      (fun V hV => hLower _ (hPoint V hV))
    obtain ⟨_,hzX,hChart⟩ := bn10_radiusCharts_atPhysicalCut hn d hΛ hat ht hcut hV₀
      hsharp hΩ hr (fun V hV => hΩpos _ (hPoint V hV))
      (fun V hV => (mul_pos hc₀ (Real.rpow_pos_of_pos (abs_pos.mpr (ht.trans hcut).ne) _))
        |>.trans_le (hLower _ (hPoint V hV))) hwidth hEnd hCone
    exact ⟨hzX,by simpa only [R,hrEq,hφEq] using hChart⟩
  have hNested : ∀ ε ∈ Ioo (0 : ℝ) εdiff,
      let z := comparison ε Vsharp
      z ≤ X ∧ BijOn (R ε) (Icc a z) (Icc 0 (R ε z)) ∧
      StrictMonoOn (R ε) (Icc a X) := by
    intro ε hε z
    obtain ⟨hzX,hChartsε⟩ := hCharts ε hε
    exact ⟨hzX.le,(hChartsε z ⟨le_rfl,hzX.le⟩).2.2.1,
      (hChartsε X ⟨hzX.le,le_rfl⟩).2.1⟩
  obtain ⟨εfam,hεfam,C,hC,hcap,hd₀,hConv⟩ :=
    mainNoncollapsingProposition_convergenceOnCIn_atMovingEndpoint_of_inputs
      (η := η) (d₀ := d₀) (φ := fun ε v => φ ε (a,v))
      (comparison := comparison) (b := fun _ => X)
      ha hsharp hV hc₀ hεdiff hBgDiff hBgLower hrIn hNested hBN05e
  refine ⟨εfam,hεfam,C,hC,hcap,hd₀,?_⟩
  intro ε hε
  obtain ⟨_,hFull,_,hEstimate⟩ := hConv ε hε
  obtain ⟨hzX,hChartsε⟩ := hCharts ε ⟨hε.1,hε.2.trans_le hcap⟩
  obtain ⟨_,hMono,hBij,_,_,_,hReg⟩ := hChartsε X ⟨hzX.le,le_rfl⟩
  have hEq := bn11_radialDatum_eqOn_of_nestedCones (φ := fun v => φ ε (a,v)) le_rfl hBij hMono
  refine ⟨hFull,(hReg.congr hEq.symm).mono (Icc_subset_Icc le_rfl hFull.le),?_,hEstimate⟩
  intro ρ hρ v hv hR
  calc
    datum ε ρ = φ ε (a,Function.invFunOn (R ε) (Icc a X) ρ) :=
      (hEq (Icc_subset_Icc le_rfl hFull.le hρ)).symm
    _ = φ ε (a,v) := by rw [← hR, hBij.invOn_invFunOn.1 hv]

end CriticalCollapse.NonColl
