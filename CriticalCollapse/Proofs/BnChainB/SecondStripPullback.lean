module

public import CriticalCollapse.Proofs.BnChainB.SecondStripCoordinateIdentity
public import CriticalCollapse.Proofs.BnChainA.NativeRegionalRestriction
public import CriticalCollapse.Proofs.RrChainD.GSourceChart

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 BnChainA DoubleNull Elem GammaCe Rrx294 RrChainC RrChainD

/-- BNCD-H5 (LAST6-CLOSE §3.2), in the coordinates used by BNCD-Z.
The iterated pullback through the normalized strip integral is the
direct pullback from the mixed chart. Both lapse expressions use
within-interval derivatives, including at the two strip edges. -/
theorem bncdH5_common_fields_eq_direct_pullback
    {n : ℕ} (hn : 1 ≤ n) {Λ uIn ε v VC V₀ vStar A : ℝ}
    {Ω₀ r₀ Ω r φ : ℝ × ℝ → ℝ}
    {D : NonCollapsingInteriorData (uEps ε) ε Λ}
    (E : NonCollapsingExteriorData D v VC V₀)
    (hDom : E.domain = b0P n uIn V₀)
    (hΩ : E.OmegaSq = Ω₀) (hr : E.radius = r₀)
    (hStar : vStar < 0) (hAV : A ≤ VC) (hVC : VC < 0) (hV₀ : 0 ≤ V₀)
    {χ χi : ℝ → ℝ}
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc A V₀) (Icc (χ A) (χ V₀))) :
    let t := uEps ε
    let a := b0c n ^ (2 : ℕ)
    let H := bnc01CommonCoordinate n vStar
    let W := Icc (H VC) (H 0)
    let J := Icc A V₀
    let F := fun V => ∫ z in (0 : ℝ)..V,
      (2*|t|^a/(Ω₀ (t,z)/partialV (b0P n uIn V₀) r₀ (t,z)))^(ε*(2-ε))
    let fi := Function.invFunOn F (Icc VC 0)
    let Hi := Function.invFunOn H J
    let x := F ∘ Hi
    let Ωw := fun p : ℝ × ℝ => Ω (p.1,χ (fi p.2)) *
      derivWithin χ (Icc VC 0) (fi p.2) * Real.exp (-coneLogJacobian E a (fi p.2))
    let rw := fun p : ℝ × ℝ => r (p.1,χ (fi p.2))
    let φw := fun p : ℝ × ℝ => φ (p.1,χ (fi p.2))
    ∀ {Γ : ℝ → ℝ}, EqOn Γ χ (Icc VC 0) →
    ∀ {S : Set ℝ}, W ⊆ S → ∀ y ∈ W,
      DifferentiableWithinAt ℝ (Γ ∘ Hi) S y →
      ∀ u : ℝ,
      paperChartLapse W x Ωw (u,y) = paperChartLapse S (Γ ∘ Hi) Ω (u,y) ∧
      paperChartField x rw (u,y) = paperChartField (Γ ∘ Hi) r (u,y) ∧
      paperChartField x φw (u,y) = paperChartField (Γ ∘ Hi) φ (u,y) := by
  intro t a H W J F fi Hi x Ωw rw φw Γ hΓ S hWS y hy hDiff u
  let I := Icc VC 0
  have hIJ : I ⊆ J := Icc_subset_Icc hAV hV₀
  have hAJ : A < V₀ := hAV.trans_lt (hVC.trans_le hV₀)
  have hH := (bnc01_common_compact_charts hn hStar hAJ).1
  have hm : StrictMono H := (bnc01_common_smooth hn hStar).2.1
  have hWJ : W ⊆ Icc (H A) (H V₀) :=
    Icc_subset_Icc (hm.monotone hAV) (hm.monotone hV₀)
  have hHi : MapsTo Hi W I := by
    intro q hq
    have hqJ := hWJ hq
    have hEq : H (Hi q) = q := hH.rightInvOn hqJ
    exact ⟨hm.le_iff_le.mp (by rw [hEq]; exact hq.1),
      hm.le_iff_le.mp (by rw [hEq]; exact hq.2)⟩
  obtain ⟨hCoord,hFactor⟩ := bncdH5_prescribed_second_strip_coordinate E hDom hΩ hr hVC hV₀
  have hF := strip2G_actualChartC4 (a := a) E hVC hV₀
  rw [hCoord] at hF
  have hInverse : fi (x y) = Hi y := hF.leftInvOn (hHi hy)
  have hUnique := uniqueDiffOn_Icc (hm hVC) y hy
  have hHiDer := (hH.symm.hasDerivWithinAt (by norm_num) (hWJ hy)).mono hWJ
  have hDerX := (hF.hasDerivWithinAt (by norm_num) (hHi hy)).comp y hHiDer hHi
  have hχDer := (hχ.hasDerivWithinAt (by norm_num) (hIJ (hHi hy))).mono hIJ
  have hΓDer : HasDerivWithinAt Γ (derivWithin χ I (Hi y)) I (Hi y) := by
    rw [hχDer.derivWithin (uniqueDiffOn_Icc hVC _ (hHi hy))]
    exact hχDer.congr hΓ (hΓ (hHi hy))
  have hDerΓ := (hΓDer.comp y hHiDer hHi).derivWithin hUnique
  have hEq := hΓ (hHi hy)
  simp only [paperChartLapse,paperChartField,Ωw,rw,φw,Function.comp_apply,hInverse,hEq]
  rw [← derivWithin_subset hWS hUnique hDiff, hDerΓ, hDerX.derivWithin hUnique,
    (hFactor _ (hHi hy)).2]
  refine ⟨?_,trivial,trivial⟩
  let j := derivWithin F I (Hi y)
  let k := derivWithin χ I (Hi y)
  let l := derivWithin Hi (Icc (H A) (H V₀)) y
  have hj : j ≠ 0 := (hFactor _ (hHi hy)).1.ne'
  change Ω (u,χ (Hi y)) * k * j⁻¹ * (j*l) = Ω (u,χ (Hi y)) * (k*l)
  calc
    _ = Ω (u,χ (Hi y)) * (k*l) * (j⁻¹*j) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hj,mul_one]

end CriticalCollapse.BnChainB
