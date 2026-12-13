module

public import CriticalCollapse.Proofs.RrChainA.FirstLapseMajorant

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Rij276 Rrx294

/-- K2a on a horizontal segment ending on the centre. The centre jet
vanishes, so there is no cone contribution on this segment. -/
theorem r63b4_firstOutgoingLapseFromCentre {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {c K uIn Λ A C : ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hd : HasCenterData G (phiCenterLog c) Ω r φ)
    (hG : G ⊆ regionK (c^2) K uIn) (hK : 0 < K)
    (hc : 1/2 ≤ c^2) (hc1 : c^2 < 1) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    let δ := (1-c^2)*(3+2*c^2)/2
    let f := fun q => φ q-phi c q
    let L := logLapseError Ω c
    (∀ q ∈ G, |q.1| ≤ 1 ∧ Ω q ≤ C*(|q.1|/|q.2|)^(c^2) ∧
      |partialU G f q| ≤ A*|q.1|^δ ∧
      |partialV G f q| ≤ A*(|q.1| *(|q.1|/|q.2|)^(c^2)+|q.1|^δ)) →
    ∀ p ∈ G, (∀ s ∈ Icc p.1 p.2, (s,p.2) ∈ G) →
      |partialV G L p| ≤
        (((1+A)*A+|Λ|/2*C)*K^(1/2-c^2)+((1+A)*A)/δ+2*A)*
          (|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) := by
  intro δ f L hRows p hp hSeg
  have hG0 := hG.trans (regionK_subset_D0 hK)
  have huv := (hG0 hp).1
  have hCentre := hSeg p.2 ⟨huv,le_rfl⟩
  have hg0 := garfExact_solution c 2 le_rfl
  have hg := Model2.isDoubleNullSolution_mono hg0 hG0 hs.2.1
  have hlogO : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) G :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) G :=
    hg.2.2.1.log (fun q hq => (hg.2.2.2.2.2.1 q hq).ne')
  have hL : ContDiffOn ℝ 2 L G := hlogO.sub hlogG
  have hZero : partialV G L (p.2,p.2) = 0 := by
    have hdV := (hd.2 _ hCentre rfl).2.2.2.2.2.2
    have hgV := ((GarfProv.explicit_center c).2 _ (hG0 hCentre) rfl).2.2.2.2.2.2
    have eG := Model2.partialV_subset hG0 hs.2.1 hCentre
      (hg0.2.2.1.differentiableOn (by norm_num) _ (hG0 hCentre))
    change partialV G (fun q => Real.log (Ω q)-Real.log (lapse c q)) (p.2,p.2) = 0
    rw [partialV_sub (hs.2.1 _ hCentre) (hlogO.differentiableOn (by norm_num) _ hCentre)
      (hlogG.differentiableOn (by norm_num) _ hCentre),
      GT03.partialV_log (hs.2.1 _ hCentre) (hs.2.2.1.differentiableOn (by norm_num) _ hCentre)
        (hs.2.2.2.2.2.1 _ hCentre).ne',
      GT03.partialV_log (hs.2.1 _ hCentre) (hg.2.2.1.differentiableOn (by norm_num) _ hCentre)
        (hg.2.2.2.2.2.1 _ hCentre).ne',hdV,eG,hgV]
    simp
  have hjet : ContDiffOn ℝ 1 (partialV G L) G := contDiffOn_partialV hL hs.2.1
  let F := fun t => partialU G (partialV G L) (t,p.2)
  have hDeriv : ∀ t ∈ Icc p.1 p.2,
      HasDerivWithinAt (fun s => partialV G L (s,p.2)) (F t) (Icc p.1 p.2) t := by
    intro t ht
    have hpath : HasDerivWithinAt (fun s : ℝ => ((s,p.2) : ℝ × ℝ)) (1,0) (Icc p.1 p.2) t := by
      simpa using (hasDerivWithinAt_id t (Icc p.1 p.2)).prodMk (hasDerivWithinAt_const t (Icc p.1 p.2) p.2)
    exact (hjet.differentiableOn one_ne_zero _ (hSeg t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hpath hSeg
  have hInt : IntervalIntegrable F volume p.1 p.2 :=
    ((contDiffOn_partialU (n := 0) hjet hs.2.1).continuousOn.comp
      (by fun_prop) hSeg).intervalIntegrable_of_Icc huv
  have hEq := rrF1L1_signedTransport (coeff := 0) (bg := 0) (anomaly := 0) huv hDeriv hInt
    (show partialV G L (p.2,p.2) = 0*0+0 by simpa using hZero)
  simp only [sub_zero, zero_mul, zero_sub] at hEq
  rw [hEq,abs_neg]
  exact rrF1L1_firstForcingOnSegment hs hG hK hc hc1 hA hC hRows p hp p.2 huv le_rfl hSeg

end CriticalCollapse.RrChainA
