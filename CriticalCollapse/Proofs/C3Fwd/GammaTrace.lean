module

public import CriticalCollapse.Proofs.RiiOwnerC.OwnerGammaTransport
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.MgEndA.GammaSource

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set B0 B0x287 Elem

/-- Graph node MG-APP, cone trace used in the exterior gamma asymptotic
(MASS-GAP L846; manuscript L2358). With the standing curve-data constant,
identify the landed Region II limit with the physical gamma of the same
solution at V=0. The within derivative is transported through the closed
Region II carrier. -/
theorem mgApp_gammaTrace_on_background (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
      (∀ u ∈ Ico uIn 0, u < b0vC n Λ u) →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let P := b0P n uIn V0
      let Ωuv := paperLapse n Ω
      let ruv := fun p => r (toUV n p)
      let φuv := fun p => φ (toUV n p)
      IsDoubleNullSolution 3 Λ P Ω r φ →
      (∀ p ∈ P, 0 < partialV P r p) →
      IsDoubleNullSolution 2 Λ (b0D uIn) Ωuv ruv φuv →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ωuv ruv φuv →
      HasCurveCData (b0c n) Λ uIn (CriticalCollapse.regionI (b0c n) Λ uIn)
        A Ωuv ruv φuv →
      ∀ u ∈ Ico uIn 0,
        |MgEndA.physicalGamma P Ω r (u,0) - 4*(b0c n^2+2)*|Λ|⁻¹*|u|^(-2:ℝ)| ≤
          C*(|4*(b0c n^2+2)*|Λ|⁻¹*|u|^(-2:ℝ)| * |u|^(2-b0alpha n)) := by
  obtain ⟨U,hU,C,hC,H⟩ :=
    RiiOwnerC.OwnerTransport.owner_gamma_boundary n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn V0 hV0 hP1 Ω r φ P Ωuv ruv φuv hs hpos hsuv hcenter hcurve
  have hc := b0c_sq_eq n hn
  let S := regionIIV n (b0c n) Λ uIn ∪ coneC0Minus uIn
  have eR := RiiOwnerC.b0Region_eq_regionIIV hn hc Λ uIn
  have eC := RiiOwnerC.b0Cone_eq_coneC0Minus (uIn := uIn)
  have hS : UniqueDiffOn ℝ S := by
    change UniqueDiffOn ℝ (regionIIV n (b0c n) Λ uIn ∪ coneC0Minus uIn)
    rw [← eR,← eC]
    apply RiiOwnerC.reg41_uniqueDiffOn_union hn hΛ
    rw [eR]
    exact (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hSP : S ⊆ P := by
    intro q hq
    rcases hq with hq | hq
    · rw [← eR] at hq
      have hRD : B0.regionII n Λ uIn ⊆ b0D uIn := by
        rw [← regionI_union_regionII hΛ hP1]
        exact subset_union_right
      have h := (toUV_image_b0D (show 1 ≤ n by omega) uIn).subset
        (image_mono hRD hq)
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.le.trans hV0.le⟩
    · exact ⟨hq.1,hq.2.1,by rw [hq.2.2]; exact (b0Vchart_neg (n := n) hq.2.1).le,
        by rw [hq.2.2]; exact hV0.le⟩
  have hsS := Model2.isDoubleNullSolution_mono hs hSP hS
  have hvEq : ∀ q ∈ S, partialV S r q = partialV P r q := by
    intro q hq
    exact Model2.partialV_subset hSP hS hq
      (hs.2.2.2.1.differentiableOn (by norm_num) q (hSP hq))
  have heq : ∀ p ∈ CriticalCollapse.regionII (b0c n) Λ uIn,
      r (p.1,coordV n p.2) = ruv p ∧ φ (p.1,coordV n p.2) = φuv p ∧
      Ω (p.1,coordV n p.2) =
        2*(n:ℝ)*|coordV n p.2|^(2*(n:ℝ)-1)*Ωuv p := by
    intro p hp
    refine ⟨rfl,rfl,?_⟩
    have hv : p.2 < 0 := hp.2.2.2
    let J := 2*(n:ℝ)*|b0Vchart n p.2|^(2*(n:ℝ)-1)
    have hJ : 0 < J := (MgEndA.centreChartJacobian hn hv).1
    change Ω (toUV n p) = J * (Ω (toUV n p) / J)
    rw [mul_comm,div_mul_cancel₀ _ hJ.ne']
  have he := H (b0c n) hc uIn huIn Ωuv ruv φuv hsuv hcenter hcurve Ω r φ hsS heq
    (fun q hq => hvEq q hq ▸ hpos q (hSP hq))
  intro u hu
  have h := he u hu
  rw [hvEq (u,0) (show (u,0) ∈ S from Or.inr ⟨hu.1,hu.2,rfl⟩)] at h
  exact h

end CriticalCollapse.C3Fwd
