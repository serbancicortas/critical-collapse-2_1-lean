module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.Developments
public import CriticalCollapse.Proofs.BnChainB.PrescribedRadialOverlap
public import CriticalCollapse.Proofs.BnChainB.CommonConeDatum
public import CriticalCollapse.Proofs.BnChainA.TruncatedMixedDevelopment

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function B0 BnChainA BnChainB DoubleNull Elem FrontierBP GammaCe Geom LocRi191

/-- A full prescribed backward member in the common outgoing coordinate.
The radial datum and both endpoint radii agree on its retained physical cut. -/
theorem COV_NEGFAM_common_chart {n : ℕ} (hn : 4 ≤ n)
    {Λ κ CE CI a u t b V₀ W : ℝ} (hΛ : Λ < 0) (hau : a ≤ u)
    (hu : u < t) (htb : t < b) (hb : b < 0) (hW : W ∈ Ioo 0 V₀)
    {Ωb rb φb : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI a V₀ Ωb rb φb)
    {K J A Φ : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K (invFunOn K (Icc (b0VGamma n t) V₀))
      (Icc (b0VGamma n t) V₀) (Icc t (K V₀)))
    (hInner : EqOn K (inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VGamma n b)))
    (hJ : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    (dev : BackwardDevelopment 3 Λ (kM u t (K V₀)) (dataM u t (K V₀)) centerLine A Ωd rd φd)
    (hFull : dev.domain = kM u t (K V₀))
    (hTop : ∀ y ∈ Icc (b0VGamma n t) V₀, dev.radius (t,K y) = rb (t,y) ∧ dev.scalar (t,K y) = Φ y) :
    let H := bnc01CommonCoordinate n t
    let D := kM u t (H W)
    ∃ Ω r φ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ D Ω r φ ∧
      (∀ p ∈ D, p ∉ centerLine → 0 < r p) ∧
      (∀ p ∈ D ∩ centerLine, r p = 0 ∧ partialV D r p = 1/2 ∧ Ω p = 1 ∧ φ p = A p.1) ∧
      (∀ p ∈ D, 0 < partialV D r p) ∧
      (∀ y ∈ Icc (b0VGamma n t) W, r (t,H y) = rb (t,y) ∧ φ (t,H y) = Φ y) ∧
      r (u,u) = 0 ∧
      (∀ y ∈ Icc (b0VGamma n t) W, r (u,H y) = dev.radius (u,K y)) ∧
      EqOn (coneDatum u u (K W) dev.radius dev.scalar) (coneDatum u u (H W) r φ)
        (Icc 0 (dev.radius (u,K W))) := by
  intro H D
  let L := b0VGamma n t
  let L₀ := b0VGamma n u
  let Hi := invFunOn H (Icc L₀ V₀)
  have hn₁ : 1 ≤ n := by omega
  have ht := htb.trans hb
  have hV := hW.1.trans hW.2
  have hAL : L₀ < L := (b0Vchart_lt_iff hn₁ (hu.trans ht) ht).2 hu
  have hL : L < 0 := b0Vchart_neg ht
  have hHL : H L = t := bnc01_common_centre hn₁ ht le_rfl
  have hHA : H L₀ = u := bnc01_common_centre hn₁ ht hu.le
  have hH : IsIncrDiffeoOn 4 H Hi (Icc L₀ V₀) (Icc u (H V₀)) := by
    rw [← hHA]
    exact (bnc01_common_compact_charts hn₁ ht (hAL.trans (hL.trans hV))).1
  have hm : StrictMono H := (bnc01_common_smooth hn₁ ht).2.1
  obtain ⟨Γ,hΓ,hΓcentre,hΓchart,_,_⟩ :=
    bndO1_extended_prescribed_chart hn₁ hu htb hb hV hK hInner
  let χ := Γ ∘ Hi
  have hχFull := bnc01_diffeomorphism_comp hH.symm hΓchart
  have hEnd : t < H V₀ := hHL ▸ hm (hL.trans hV)
  have hAt (V : ℝ) (h : V ∈ Icc L V₀) : χ (H V) = K V := by
    change Γ (Hi (H V)) = K V
    rw [hH.leftInvOn ⟨hAL.le.trans h.1,h.2⟩,hΓ h]
  have hFixed : EqOn χ id (Icc u t) := by
    intro y hy
    have hM : b0VGamma n y ∈ Icc L₀ V₀ :=
      ⟨(b0Vchart_le_iff hn₁ (hu.trans ht) (hy.2.trans_lt ht)).2 hy.1,
        (b0Vchart_neg (hy.2.trans_lt ht)).le.trans hV.le⟩
    have hyH : H (b0VGamma n y) = y := bnc01_common_centre hn₁ ht hy.2
    change Γ (Hi y) = y
    rw [(congrArg Hi hyH.symm).trans (hH.leftInvOn hM)]
    exact hΓcentre y hy
  have huχ : χ u = u := hFixed ⟨le_rfl,hu.le⟩
  have hCap := hAt V₀ ⟨(hL.trans hV).le,le_rfl⟩
  have htV : t < K V₀ := by
    have := hK.strictMonoOn ⟨le_rfl,(hL.trans hV).le⟩ ⟨(hL.trans hV).le,le_rfl⟩ (hL.trans hV)
    exact (hK.mapsTo ⟨le_rfl,(hL.trans hV).le⟩).1.trans_lt this
  let d := bnasm_truncateMixedDevelopment hu (hCap.symm ▸ htV) hCap.le dev
  let χi := invFunOn Γ (Icc L₀ V₀)
  have hχ : IsIncrDiffeoOn 4 χ (H ∘ χi) (Icc u (H V₀)) (Icc (χ u) (χ (H V₀))) := by
    rw [huχ,hCap]
    exact hχFull
  let e := bnasm_pullbackMixedDevelopment hu hEnd hχ hFixed d
  have hDom : e.domain = kM u t (H V₀) := by
    apply Subset.antisymm e.sub
    intro q hq
    apply e.past.2 (u,H V₀) _ q hq ⟨hq.1,hq.2.2.2⟩
    change (u,H V₀) ∈ kM u t (H V₀) ∧ (u,χ (H V₀)) ∈ dev.domain ∩ kM u t (χ (H V₀))
    rw [hFull,hCap]
    exact ⟨⟨le_rfl,hu.le,(hu.trans hEnd).le,le_rfl⟩,
      ⟨le_rfl,hu.le,(hu.trans htV).le,le_rfl⟩,⟨le_rfl,hu.le,(hu.trans htV).le,le_rfl⟩⟩
  have hK' : IsIncrDiffeoOn 4 H (invFunOn H (Icc L V₀)) (Icc L V₀) (Icc t (H V₀)) := by
    rw [← hHL]
    exact (bnc01_common_compact_charts hn₁ ht (hL.trans hV)).1
  have hJ' (V : ℝ) : HasDerivAt H (deriv H V) V ∧ 0 < deriv H V :=
    ⟨((bnc01_common_smooth hn₁ ht).1.differentiable (by norm_num) V).hasDerivAt,
      (bnc01_common_smooth hn₁ ht).2.2 V⟩
  have hTrace (y : ℝ) (hy : y ∈ Icc L V₀) : e.radius (t,H y) = rb (t,y) ∧ e.scalar (t,H y) = Φ y := by
    change dev.radius (t,χ (H y)) = _ ∧ dev.scalar (t,χ (H y)) = _
    rw [hAt y hy]
    exact hTop y hy
  obtain ⟨hStart,hWidth,hSol,hZero,hPos⟩ := NegativeCut.retained_cut_on_domain hn hΛ hau
    hu ht hW hBg hK' hJ' e hDom (fun y hy => (hTrace y hy).1)
  have hSub : D ⊆ e.domain := by
    rw [hDom]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hm.monotone hW.2.le)⟩
  have hRaise : Icc L W ⊆ Icc L V₀ := Icc_subset_Icc_right hW.2.le
  have hR (y : ℝ) (hy : y ∈ Icc L W) : e.radius (u,H y) = dev.radius (u,K y) := by
    change dev.radius (u,χ (H y)) = _
    rw [hAt y (hRaise hy)]
  have hWmem : W ∈ Icc L W := ⟨(hL.trans hW.1).le,le_rfl⟩
  have hEq := hR W hWmem
  obtain ⟨hS,hB,hNat,hNZero,hNSlope⟩ := NegativeCut.retained_cut_on_domain hn hΛ hau
    hu ht hW hBg hK hJ dev hFull (fun y hy => (hTop y hy).1)
  have hRad := (COV_NEGFAM_radial_datum hu (hStart.trans hWidth) hSol hZero
    (fun y hy => hPos (u,y) ⟨le_rfl,hu.le,hy⟩)).1
  have hNative := (COV_NEGFAM_radial_datum hu (hS.trans hB) hNat hNZero
    (fun y hy => hNSlope (u,y) ⟨le_rfl,hu.le,hy⟩)).1
  refine ⟨e.lapse,e.radius,e.scalar,hSol,fun p hp => e.positive p (hSub hp),?_,hPos,
    fun y hy => hTrace y (hRaise hy),hZero,hR,?_⟩
  · intro p hp
    obtain ⟨hr,hv,hΩ,hφ⟩ := e.centre p ⟨hSub hp.1,hp.2⟩
    rw [Model2.partialV_subset hSub hSol.2.1 hp.1
      (e.solution.2.2.2.1.differentiableOn (by norm_num) _ (hSub hp.1))]
    exact ⟨hr,hv,hΩ,hφ⟩
  · have hMap : MapsTo χ (Icc u (H W)) (Icc u (K W)) := by
      have hχW := hAt W (hRaise hWmem)
      have huW := hu.trans (hStart.trans hWidth)
      intro y hy
      have hyFull : y ∈ Icc u (H V₀) := ⟨hy.1,hy.2.trans (hm.monotone hW.2.le)⟩
      exact ⟨huχ ▸ hχ.strictMonoOn.monotoneOn ⟨le_rfl,(hu.trans hEnd).le⟩ hyFull hy.1,
        hχW ▸ hχ.strictMonoOn.monotoneOn hyFull ⟨huW.le,hm.monotone hW.2.le⟩ hy.2⟩
    have hSurj : SurjOn (fun y => e.radius (u,y)) (Icc u (H W)) (Icc (e.radius (u,u)) (e.radius (u,H W))) := by
      rw [hZero]
      exact fun y hy => ⟨_,hRad.mapsTo_inv hy,hRad.rightInvOn hy⟩
    have h := (bn05_coneDatum_reparametrize (φ := e.scalar) (φ' := dev.scalar)
      hRad.strictMonoOn hNative.strictMonoOn hMap (fun _ _ => ⟨rfl,rfl⟩) hSurj).1
    rwa [hZero,hEq] at h

end CriticalCollapse.Cond
