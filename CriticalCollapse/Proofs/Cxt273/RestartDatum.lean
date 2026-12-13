module

public import CriticalCollapse.Proofs.Cxt273.RestartTraces
public import CriticalCollapse.Proofs.Cxt273.ThirdDatumInverse
public import CriticalCollapse.Proofs.Pers270.Closed
public import CriticalCollapse.Proofs.Rho260.C3Constants

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b YClass CextO3 ZClass Rs264 Rho260
open scoped ENNReal

/-- Graph node C3-UPG#restart-datum: persistence fixes one second-order cap before the
induction time. On each scheduled old/far pair, the actual induced
area-radius datum is in Y3 and has Y norm at most M2. The finite Y3
norm is allowed to depend on the previous step; the Y cap is uniform. -/
theorem c3Upg_restartDatum {Λ α R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (ha : 0 < a) (haR : a ≤ 2*R)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hD : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    ∃ C_P : ℝ, 0 ≤ C_P ∧
      let M2 := max (yNorm α R d) C_P
      let l0 := rhoC3V0 Λ α M2
      let eta := l0/4
      ∀ τ : ℝ, eta ≤ τ → τ < a →
        ContDiffOn ℝ 3 φ (centreTriangle 0 τ) →
        ContDiffOn ℝ 4 r (centreTriangle 0 τ) →
        c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) < ⊤ →
        ContDiffOn ℝ 3 φ (c3RestartFar a τ eta l0) →
        ContDiffOn ℝ 4 r (c3RestartFar a τ eta l0) →
        c3xHolderDerivativeSize 3 α (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT φ) < ⊤ →
        let u := τ-eta
        let ell := min a (u+2*l0)-u
        MemY3 α (r (u,u+ell)) (coneDatum r φ u ell) ∧
          yNorm α (r (u,u+ell)) (coneDatum r φ u ell) ≤ M2 := by
  have hd2 := gtCtY1_c3_mem hd.1 α hα.2
  obtain ⟨C,hC,_,hdata,_⟩ := Pers270.ctxPersCt hΛ hα ha haR hdev hd2 hD hv
  refine ⟨C,hC,?_⟩
  dsimp only
  let M2 := max (yNorm α R d) C
  let l0 := rhoC3V0 Λ α M2
  let eta := l0/4
  have hM2 : 0 ≤ M2 := hC.trans (le_max_right _ _)
  have hc := rhoC3_constants_pos (Λ := Λ) hα hM2 hdev.1
  have hl0 : 0 < l0 := hc.2.2.2.1
  have hl01 : l0 ≤ 15/16 := hc.2.2.2.2.1
  have hη : 0 < eta := by dsimp [eta]; positivity
  intro τ hητ hτa hOldφ hOldr hp hFarφ hFarr hFarH
  change eta ≤ τ at hητ
  let u := τ-eta
  let t := min a (u+2*l0)
  let ell := t-u
  have hut : τ < t := by dsimp [t,u]; apply lt_min hτa; dsimp [eta] at *; linarith
  have hul : u < t := by dsimp [u]; linarith only [hut,hη]
  have hell : 0 < ell := sub_pos.mpr hul
  have hta : t ≤ a := min_le_left _ _
  have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hητ]
  have hua : u < a := by dsimp [u]; linarith only [hτa,hη]
  have htraces := c3Upg_restartTraces hα hτa hη hητ (show eta=l0/4 from rfl)
    hOldφ hOldr hp hFarφ hFarr hFarH
  have hend : u+ell=t := by dsimp [ell]; ring
  have hS : ∀ v ∈ Icc u (u+ell), (u,v) ∈ D := by
    intro v hv'
    apply hD
    exact ⟨hu0,hv'.1,by rw [hend] at hv'; exact hv'.2.trans hta⟩
  have hpos : ∀ v ∈ Icc u (u+ell), 0 < partialV D r (u,v) := by
    intro v hv'
    exact hv _ ⟨hu0,hv'.1,by rw [hend] at hv'; exact hv'.2.trans hta⟩
  have hchart := gtCtRs_coneChart hdev hell hS hpos
  have hρ : 0 < r (u,u+ell) := hchart.2.2.1
  have hρ1 : r (u,u+ell) ≤ 1 := by
    have hflat := (BpMon4.gt08_radiusFlatBound hdev hΛ (hS (u+ell) ⟨by linarith,le_rfl⟩)).2
    have hlen : ell ≤ 2*l0 := by dsimp [ell,t]; linarith [min_le_right a (u+2*l0)]
    linarith
  obtain ⟨_,_,F,hF,hFN,hrep⟩ := hdata u ⟨hu0,hua⟩
  have hSA : ∀ v ∈ Icc u (u+(a-u)), (u,v) ∈ D := by
    intro v hv'
    exact hD ⟨hu0,hv'.1,by linarith only [hv'.2]⟩
  have hposA : ∀ v ∈ Icc u (u+(a-u)), 0 < partialV D r (u,v) := by
    intro v hv'
    exact hv _ ⟨hu0,hv'.1,by linarith only [hv'.2]⟩
  have hchartA := gtCtRs_coneChart hdev (sub_pos.mpr hua) hSA hposA
  have hleA : r (u,u+ell) ≤ r (u,a) := by
    have hh := hchartA.1.strictMonoOn.monotoneOn
      (show u+ell ∈ Icc u (u+(a-u)) from ⟨by linarith,by rw [hend]; linarith only [hta]⟩)
      (show a ∈ Icc u (u+(a-u)) from ⟨hua.le,by linarith⟩)
      (by rw [hend]; exact hta)
    change 2*r (u,u+ell) ≤ 2*r (u,a) at hh
    linarith
  have hres := memY_restrict hF hρ hleA
  have hArea : ∃ F : ℝ → ℝ, MemY α (r (u,u+ell)) F ∧ yNorm α (r (u,u+ell)) F ≤ M2 ∧
      ∀ v ∈ Icc u (u+ell), φ (u,v) = F (r (u,v)) := by
    refine ⟨F,hres.1,(hres.2.trans hFN).trans (le_max_right _ _),?_⟩
    intro v hv'
    exact hrep v ⟨hv'.1,by rw [hend] at hv'; exact hv'.2.trans hta⟩
  exact c3Upg_restartDatum_inverse hdev hα hell hS hpos htraces.1 htraces.2 hρ1 hArea

end CriticalCollapse.Cxt273
