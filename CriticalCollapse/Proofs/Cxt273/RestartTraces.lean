module

public import CriticalCollapse.Proofs.Cxt273.ThirdDatumGlue
public import CriticalCollapse.Proofs.Cxt273.WeightedTrace
public import CriticalCollapse.Proofs.CextO3.C3Cover
public import CriticalCollapse.Proofs.Pers270.TraceBounds
public import CriticalCollapse.Proofs.Inv.INVp

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4 Loc4b YClass CextO3 ZClass
open scoped ENNReal

/-- Graph node C3-UPG#restart-datum, physical trace assembly
: on the actual scheduled cone,
the old weighted scalar bound gives Y3 at the vertex, the far rectangle
gives the Holder continuation, and the overlapping traces glue to one
Y3 datum and one C4 radius map on the full segment. -/
theorem c3Upg_restartTraces {α a τ eta l0 : ℝ} {r φ : ℝ × ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hτa : τ < a)
    (hη : 0 < eta) (hητ : eta ≤ τ) (hstep : eta = l0/4)
    (hOldφ : ContDiffOn ℝ 3 φ (centreTriangle 0 τ))
    (hOldr : ContDiffOn ℝ 4 r (centreTriangle 0 τ))
    (hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) < ⊤)
    (hFarφ : ContDiffOn ℝ 3 φ (c3RestartFar a τ eta l0))
    (hFarr : ContDiffOn ℝ 4 r (c3RestartFar a τ eta l0))
    (hFarH : c3xHolderDerivativeSize 3 α (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT φ) < ⊤) :
    let u := τ-eta
    let ell := min a (u+2*l0)-u
    MemY3 α ell (fun x => φ (u,u+x)) ∧
      ContDiffOn ℝ 4 (fun x => r (u,u+x)) (Icc 0 ell) := by
  dsimp only
  let u := τ-eta
  let t := min a (u+2*l0)
  let ell := t-u
  let uB := u+eta/4
  let vB := τ-eta/2
  let Q := c3RestartFar a τ eta l0
  let A := rhoTDomain (centreTriangle 0 τ)
  let f := fun x => φ (u,u+x)
  let χ := fun x => r (u,u+x)
  have hτ : 0 < τ := hη.trans_le hητ
  have hl0 : 0 < l0 := by linarith only [hη,hstep]
  have hut : τ < t := by dsimp [t,u]; apply lt_min hτa; linarith only [hη,hstep]
  have hell : eta < ell := by dsimp [ell,u]; linarith only [hut]
  have huB : 0 < uB := by dsimp [uB,u]; linarith only [hη,hητ]
  have hvBt : vB < t := by dsimp [vB]; linarith only [hut,hη]
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ)
  have hcpt : IsCompact A := GC3.rhoTDomain_compact (LocPos.isCompact_centreTriangle 0 τ)
  have hφA := contDiffOn_pullbackRhoT hOldφ
  have he : A = _root_.CriticalCollapse.Inv.triangle 0 τ := by
    simpa only [zero_add,Mt2Fix201.triangle_eq_deltaJ] using C3Gauge.loc4Gauge_deltaJ 0 τ
  have hsemis := Znorm186.fieldSemis_le_zTop hA hφA ENNReal.toReal_nonneg
    (show ReadyD179.zTop 3 α A (pullbackRhoT φ) ≤ ENNReal.ofReal
      (c3xWeightedDerivativeSize 3 α A (pullbackRhoT φ)).toReal from by
        rw [← Znorm186.weightedSize_eq_zTop,ENNReal.ofReal_toReal hp.ne])
  have hX : _root_.CriticalCollapse.Inv.MemX3Alpha α 0 τ (pullbackRhoT φ) := by
    unfold _root_.CriticalCollapse.Inv.MemX3Alpha
    dsimp only
    rw [← he]
    exact ⟨hα.1,hα.2,hτ,hφA,Loc4Tame157.bddAbove_fieldCkSet hcpt hA hφA,hsemis.1,hsemis.2.1⟩
  have hold := (_root_.CriticalCollapse.Inv.c3Invp_trace hX u
    ⟨by dsimp [u]; linarith only [hητ],by dsimp [u]; linarith only [hη]⟩).1
  have htrace : _root_.CriticalCollapse.Inv.outgoingTraceData (pullbackRhoT φ) u = f := by
    funext x
    change φ (((u+(u+x))/2)-((u+x-u)/2),((u+(u+x))/2)+((u+x-u)/2)) = φ (u,u+x)
    congr 1
    ext <;> dsimp <;> ring
  have hOldY : MemY3 α eta f := by
    simpa only [zero_add,htrace,show τ-u=eta by dsimp [u]; ring] using hold
  have hOldMap : MapsTo (fun x : ℝ => ((u,u+x) : ℝ × ℝ)) (Icc 0 eta) (centreTriangle 0 τ) := by
    intro x hx
    exact ⟨by dsimp [u]; linarith only [hητ],by linarith only [hx.1],by dsimp [u]; linarith only [hx.2]⟩
  have hOldχ : ContDiffOn ℝ 4 χ (Icc 0 eta) := hOldr.comp (by fun_prop) hOldMap
  have hFarMap : MapsTo (fun x : ℝ => ((u,u+x) : ℝ × ℝ)) (Icc (eta/2) ell) Q := by
    intro x hx
    refine ⟨⟨by dsimp [u]; linarith only [hητ],by dsimp [uB]; linarith only [hη]⟩,?_,?_⟩
    · dsimp [vB,u]; linarith only [hx.1]
    · change u+x ≤ t
      dsimp [ell] at hx
      linarith only [hx.2]
  have hFarF : ContDiffOn ℝ 3 f (Icc (eta/2) ell) := hFarφ.comp (by fun_prop) hFarMap
  have hFarχ : ContDiffOn ℝ 4 χ (Icc (eta/2) ell) := hFarr.comp (by fun_prop) hFarMap
  let γ : ℝ → ℝ × ℝ := fun x => (x/2,u+x/2)
  have hγ : ∀ x, HasDerivAt γ (1/2,1/2) x := by
    intro x
    convert ((hasDerivAt_id x).div_const 2).prodMk
      ((hasDerivAt_const x u).add ((hasDerivAt_id x).div_const 2)) using 1 <;> norm_num [γ]
  have hγeq (x : ℝ) : rhoTInv (γ x) = (u,u+x) := by
    dsimp [rhoTInv,γ]
    ext <;> dsimp <;> ring
  have hγmap : MapsTo γ (Icc (eta/2) ell) (rhoTDomain Q) := by
    intro x hx
    change rhoTInv (γ x) ∈ Q
    rw [hγeq]
    exact hFarMap hx
  have hγlip : ∀ x ∈ Icc (eta/2) ell, ∀ y ∈ Icc (eta/2) ell, zDist (γ x) (γ y) ≤ |x-y| := by
    intro x _ y _
    dsimp only [zDist,γ]
    apply Real.sqrt_le_iff.mpr
    refine ⟨abs_nonneg _,?_⟩
    nlinarith [sq_abs (x-y)]
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc huB).prod (uniqueDiffOn_Icc hvBt)
  have hH := affine_trace_holder_of_holder (by linarith only [hell,hη] : eta/2 < ell)
    (uniqueDiffOn_rhoTDomain hQ) (contDiffOn_pullbackRhoT hFarφ) hγ hγmap
    (by norm_num) (by norm_num) (by linarith only [hα.1]) hγlip hFarH
  have hfun : pullbackRhoT φ ∘ γ = f := by
    funext x
    change φ (rhoTInv (γ x)) = φ (u,u+x)
    rw [hγeq]
  rw [hfun] at hH
  exact ⟨(c3Upg_restartDatum_glue hα (by positivity : 0 < eta/2) (by linarith only [hη]) hell.le hOldY hFarF hH).1,
    MiscSmall.sw2Yglue_regular (by linarith only [hη] : eta/2 < eta) (by positivity : 0 < eta/2) hell.le hOldχ hFarχ⟩

end CriticalCollapse.Cxt273
