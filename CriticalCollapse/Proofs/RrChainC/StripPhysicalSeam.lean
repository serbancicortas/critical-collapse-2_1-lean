module

public import CriticalCollapse.Proofs.RrChainC.StripMixedChart
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Filter B0 BnChainA DoubleNull Geom LocRi191 Rrx294

/-- STRIP2-CLOSE §2.10. The common coordinate agrees with the original
negative chart on an interval around the seam. Its derivative on the
closed second-strip interval is the original power-chart Jacobian at
the seam. -/
theorem strip2B_commonSeamJacobian {n : ℕ} (hn : 1 ≤ n)
    {v vStar : ℝ} (hv : v < vStar) (hStar : vStar < 0) :
    let V := b0Vchart n v
    let H := bnc01CommonCoordinate n vStar
    H V = v ∧ derivWithin H (Icc V 0) V = GammaCe.outgoingJacobian n V := by
  intro V H
  have hv0 := hv.trans hStar
  have hV0 : V < 0 := b0Vchart_neg hv0
  have hVS : V < b0Vchart n vStar := (b0Vchart_lt_iff hn hv0 hStar).2 hv
  have heq : EqOn H (GammaCe.inverseOutgoingChart n) (Iio (b0Vchart n vStar)) := by
    intro x hx
    have hx0 : x < 0 := hx.trans (b0Vchart_neg hStar)
    let y := GammaCe.inverseOutgoingChart n x
    have hy0 : y < 0 := by
      rw [show y = b0vOfV n x from GammaCe.inverseOutgoingChart_eq_b0vOfV n x]
      exact b0vOfV_neg hx0
    have hyx : b0Vchart n y = x := by
      rw [show y = b0vOfV n x from GammaCe.inverseOutgoingChart_eq_b0vOfV n x]
      exact b0Vchart_b0vOfV hn hx0
    have hyStar : y ≤ vStar :=
      (b0Vchart_le_iff hn hy0 hStar).1 (hyx.symm ▸ hx.le)
    change H x = y
    rw [← hyx]
    exact bnc01_common_centre hn hStar hyStar
  have hEq : H =ᶠ[nhds V] GammaCe.inverseOutgoingChart n := by
    filter_upwards [Iio_mem_nhds hVS] with x hx
    exact heq hx
  have hD := (GammaCe.inverseOutgoingChart_hasDerivAt n V).congr_of_eventuallyEq hEq
  exact ⟨bnc01_common_centre hn hStar hv.le,
    hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hV0 V ⟨le_rfl,hV0.le⟩)⟩

/-- STRIP2-CLOSE §2.10. Once the closed original-coordinate first
strip is identified inside the maximal mixed development, its radius
and incoming radius and scalar derivatives are the physical seam data.
The lapse and outgoing radius derivative carry the same positive
Jacobian, so their ratio transfers exactly at the seam. -/
theorem strip2B_physicalSeamIdentification {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn uEnd X2 v vStar : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd Ω₁ r₁ φ₁ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn uEnd X2) (dataM uIn uEnd X2)
      centerLine a Ωd rd φd)
    (hu : uIn < uEnd) (huv : uEnd < v) (hv : v < vStar) (hStar : vStar < 0)
    (htop : bnc01CommonCoordinate n vStar 0 ≤ X2)
    (hSol : IsDoubleNullSolution 3 Λ (kM uIn uEnd v) Ω₁ r₁ φ₁)
    (hCov : kM uIn uEnd v ⊆ d.domain)
    (hΩ : EqOn d.lapse Ω₁ (kM uIn uEnd v))
    (hr : EqOn d.radius r₁ (kM uIn uEnd v))
    (hφ : EqOn d.scalar φ₁ (kM uIn uEnd v)) :
    let V := b0Vchart n v
    let H := bnc01CommonCoordinate n vStar
    let F := fun p : ℝ × ℝ => (p.1,H p.2)
    let S := strip2 uIn uEnd V ∩ F ⁻¹' d.domain
    let Ω := fun p => d.lapse (F p) * derivWithin H (Icc V 0) p.2
    let r := d.radius ∘ F
    let φ := d.scalar ∘ F
    ∀ u ∈ Icc uIn uEnd, (u,V) ∈ S ∧
      r (u,V) = r₁ (u,v) ∧
      partialU S r (u,V) = partialU (kM uIn uEnd v) r₁ (u,v) ∧
      partialU S φ (u,V) = partialU (kM uIn uEnd v) φ₁ (u,v) ∧
      partialV S r (u,V) =
        GammaCe.outgoingJacobian n V * partialV (kM uIn uEnd v) r₁ (u,v) ∧
      Ω (u,V) / partialV S r (u,V) =
        Ω₁ (u,v) / partialV (kM uIn uEnd v) r₁ (u,v) := by
  intro V H F S Ω r φ
  have hV : V < 0 := b0Vchart_neg (hv.trans hStar)
  obtain ⟨hHV,hJ⟩ := strip2B_commonSeamJacobian hn hv hStar
  change H V = v at hHV
  change derivWithin H (Icc V 0) V = GammaCe.outgoingJacobian n V at hJ
  have hChart := (bnc01_common_compact_charts hn hStar hV).1
  have hseam : uEnd < H V := by rwa [hHV]
  have hderiv (f : ℝ × ℝ → ℝ) (hf : DifferentiableOn ℝ f d.domain)
      (p : ℝ × ℝ) (hp : p ∈ S) :
      partialU S (f ∘ F) p = partialU d.domain f (F p) ∧
      partialV S (f ∘ F) p = derivWithin H (Icc V 0) p.2 * partialV d.domain f (F p) :=
    (strip2B_mixedChart d hu hV hseam htop hChart).2.2.2.2.2 f hf p hp
  intro u hU
  let Q := kM uIn uEnd v
  have hp : (u,v) ∈ Q := ⟨hU.1,hU.2,hU.2.trans huv.le,le_rfl⟩
  have hF : F (u,V) = (u,v) := Prod.ext rfl hHV
  have hFd : F (u,V) ∈ d.domain := by rw [hF]; exact hCov hp
  have hs : (u,V) ∈ S := ⟨⟨hU.1,hU.2,le_rfl,hV.le⟩,hFd⟩
  have hR := hderiv d.radius (d.solution.2.2.2.1.differentiableOn (by norm_num)) (u,V) hs
  have hP := hderiv d.scalar (d.solution.2.2.2.2.1.differentiableOn (by norm_num)) (u,V) hs
  dsimp only at hR hP
  change _ = partialU d.domain d.radius (F (u,V)) ∧
    _ = derivWithin H (Icc V 0) V * partialV d.domain d.radius (F (u,V)) at hR
  change _ = partialU d.domain d.scalar (F (u,V)) ∧ _ at hP
  rw [hF,hJ] at hR
  rw [hF] at hP
  have hUR {f g : ℝ × ℝ → ℝ} (he : EqOn f g Q)
      (hf : DifferentiableOn ℝ f d.domain) :
      partialU d.domain f (u,v) = partialU Q g (u,v) :=
    (Model2.partialU_subset hCov hSol.2.1 hp (hf _ (hCov hp))).symm.trans
      (partialU_congr he hp)
  have hVR : partialV d.domain d.radius (u,v) = partialV Q r₁ (u,v) :=
    (Model2.partialV_subset hCov hSol.2.1 hp
      (d.solution.2.2.2.1.differentiableOn (by norm_num) _ (hCov hp))).symm.trans
      (partialV_congr hr hp)
  have huR := hR.1.trans (hUR hr (d.solution.2.2.2.1.differentiableOn (by norm_num)))
  have huP := hP.1.trans (hUR hφ (d.solution.2.2.2.2.1.differentiableOn (by norm_num)))
  have hvR := hR.2.trans (congrArg (GammaCe.outgoingJacobian n V * ·) hVR)
  have hJpos : 0 < GammaCe.outgoingJacobian n V := by
    rw [← hJ]
    exact hChart.derivWithin_pos (by decide) (left_mem_Icc.mpr hV.le)
  refine ⟨hs,?_,huR,huP,hvR,?_⟩
  · exact (congrArg d.radius hF).trans (hr hp)
  · change d.lapse (F (u,V)) * derivWithin H (Icc V 0) V / partialV S r (u,V) = _
    rw [hF,hJ,hΩ hp,hvR,mul_comm (GammaCe.outgoingJacobian n V),
      mul_div_mul_right _ _ hJpos.ne']

end CriticalCollapse.RrChainC
