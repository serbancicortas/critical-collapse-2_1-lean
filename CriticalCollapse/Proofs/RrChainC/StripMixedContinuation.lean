module

public import CriticalCollapse.Proofs.RrChainC.StripMixedPast
public import CriticalCollapse.Proofs.RrChainC.StripMixedInitial
public import CriticalCollapse.Proofs.Boot271.Root

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Geom LocRi191 Gcc258

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.10): apply the landed
mixed bootstrap with P₂ and P₃. The theorem obtains BS0 from the
known domain, reduces BS1 to the seam, and converts the positive
radius bound in BS3 to the required centre-distance form. Once
the strip functionals improve on every compact test set, the
closed strip inherits the order-three solution and improved bounds. -/
theorem strip2B_mixedContinuation {Λ uIn uEnd X2 eta seam top : ℝ}
    {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hseam : uEnd < seam) (hwidth : seam < top) (htop : top ≤ X2)
    (hdata : MixedData 3 Λ uIn uEnd X2 eta a XL Ω r φ)
    (d : BackwardDevelopment 3 Λ (kM uIn uEnd X2) (dataM uIn uEnd X2)
      centerLine a (fun p => Real.exp (mixedDatum uEnd a XL p).2.1)
        (fun p => (mixedDatum uEnd a XL p).1) (fun p => (mixedDatum uEnd a XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d) (q : Fin 4 → (ℝ × ℝ) → ℝ)
    {r0 M : ℝ} (hr0 : 0 < r0) :
    let K := kM uIn uEnd X2
    let P0 := K ∩ {p : ℝ × ℝ | p.2 ≤ seam}
    let P := K ∩ {p : ℝ × ℝ | p.2 ≤ top}
    let R := Icc uIn uEnd ×ˢ Icc seam top
    P0 ⊆ d.domain →
    (∀ i, ContinuousOn (q i) (d.domain ∩ R)) →
    (∀ i, ∀ p ∈ R, p.2 = seam → q i p ≤ 1) →
    (∀ G, IsCompact G → IsBPast K G → P0 ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ R, q i p ≤ 1) →
      (∀ i, ∀ p ∈ G ∩ R, q i p ≤ 1/2) ∧
      (∀ p ∈ G ∩ R, r0 ≤ d.radius p ∧ d.lapse p ≤ M)) →
    R ⊆ d.domain ∧ IsDoubleNullSolution 3 Λ R d.lapse d.radius d.scalar ∧
      ∀ i, ∀ p ∈ R, q i p ≤ 1/2 := by
  intro K P0 P R hP0D hq hEdge hImprove
  obtain ⟨hP0c,hP0,hPc,hP,hP0P,hcl⟩ := strip2B_mixedPastGeometry
    (uIn := uIn) (X2 := X2) hseam.le hwidth htop
  have hne : P0.Nonempty :=
    ⟨(uEnd,uEnd), ⟨hdata.u_lt.le,le_rfl,le_rfl, hseam.le.trans (hwidth.le.trans htop)⟩,hseam.le⟩
  obtain ⟨c0,hc0,M0,hBS0⟩ := strip2B_mixedKnownBounds d hP0c hne hP0 hP0D
  let c1 := r0 / max 1 (X2-uIn)
  have hc1 : 0 < c1 := div_pos hr0 (zero_lt_one.trans_le (le_max_left _ _))
  have hclosure : closure (P \ P0) = R := hcl
  have hq' : ∀ i, ContinuousOn (q i) (d.domain ∩ closure (P \ P0)) := by
    rw [hclosure]
    exact hq
  have hBS1 (i : Fin 4) (p : ℝ × ℝ) (hp : p ∈ d.domain ∩ closure (P \ P0))
      (hs : tauM p = 0 ∨ p ∈ P0) : q i p ≤ 1 := by
    have hpR : p ∈ R := hclosure ▸ hp.2
    have hpV : seam ≤ p.2 := hpR.2.1
    rcases hs with hs | hs
    · change p.2 - p.1 = 0 at hs
      have ht : p.1 ≤ uEnd := hpR.1.2
      linarith
    · exact hEdge i p hpR (le_antisymm hs.2 hpV)
  have h := Boot271.gtContBoot_typeM (P₀ := P0) (P := P) (M₁ := M) hΛ hdata d hmax hc0 hc1
    hP0c hP0 hPc hP hP0P hP0D q hq' hBS0 hBS1
    (by
      simp only [hclosure]
      intro G hGc hG h0 hsub hboot
      exact (hImprove G hGc hG h0 hsub hboot).1)
    (by
      simp only [hclosure]
      intro G hGc hG h0 hsub hboot p hp
      obtain ⟨hr,hM⟩ := (hImprove G hGc hG h0 hsub hboot).2 p hp
      exact ⟨(strip2B_mixedRadiusLower hr0 (hG.1 hp.1) hr).2,hM⟩)
  have hRD : R ⊆ d.domain := by
    intro p hp
    have hpK : p ∈ K :=
      ⟨hp.1.1,hp.1.2,hp.1.2.trans (hseam.le.trans hp.2.1),hp.2.2.trans htop⟩
    exact h.1 ⟨hpK,hp.2.2⟩
  refine ⟨hRD, Model2.isDoubleNullSolution_mono d.solution hRD
    ((uniqueDiffOn_Icc hdata.u_lt).prod (uniqueDiffOn_Icc hwidth)),?_⟩
  rw [hclosure] at h
  exact h.2

end CriticalCollapse.RrChainC
