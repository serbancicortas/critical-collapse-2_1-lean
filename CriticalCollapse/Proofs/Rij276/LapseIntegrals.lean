module

public import CriticalCollapse.Proofs.Rij276.LapseIdentity
public import CriticalCollapse.Proofs.Rij276.NullMajorants

@[expose] public section
namespace CriticalCollapse.Rij276
open Set MeasureTheory Ri211 Riabc272 GarfExact DoubleNull CentreExt

/-- Graph node RR-63A-C1, clause 6.6 integral majorants
(RR-63A-CLOSE L229–246; arXiv v1 L.1203–1204): the actual logarithmic
lapse derivative errors are bounded by the exact nonnegative null-segment
source majorants. Centre derivative values and Schwarz at the boundary
are derived on the source domain, with no added derivative premise. -/
theorem rr63aC1_lapseIntegrals {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    let M := fun q => |partialU D φ q*partialV D f q| +
      |partialV D (phi c) q*partialU D f q| + (|Λ|/2)*Ω q
    ∀ p ∈ D, p.1 < p.2 →
      |partialV D (logLapseError Ω c) p| ≤ ∫ s in p.1..p.2, M (s,p.2) ∧
      |partialU D (logLapseError Ω c) p| ≤ ∫ t in p.1..p.2, M (p.1,t) := by
  intro D f M
  have hD0 := regionK_subset_D0 (d := c^2) (uIn := uIn) hK
  have hG0 := garfExact_solution c 2 le_rfl
  have hG := Model2.isDoubleNullSolution_mono hG0 hD0 hs.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  have hL : ContDiffOn ℝ 2 (logLapseError Ω c) D := hlog.sub hlogG
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub hG.2.2.2.2.1
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hzero (t : ℝ) (ht : (t,t) ∈ D) :
      partialU D (logLapseError Ω c) (t,t) = 0 ∧ partialV D (logLapseError Ω c) (t,t) = 0 := by
    have hcD := hdata.2 (t,t) ht rfl
    obtain ⟨_,_,_,_,_,_,hg0,_,hgu,hgv⟩ := garfExact_centre c t ht.2.1
    have eU := Model2.partialU_subset hD0 hs.2.1 ht
      (hG0.2.2.1.differentiableOn (by norm_num) (t,t) (hD0 ht))
    have eV := Model2.partialV_subset hD0 hs.2.1 ht
      (hG0.2.2.1.differentiableOn (by norm_num) (t,t) (hD0 ht))
    have du := hs.2.2.1.differentiableOn (by norm_num) (t,t) ht
    have dg := hG.2.2.1.differentiableOn (by norm_num) (t,t) ht
    constructor
    · rw [show partialU D (logLapseError Ω c) (t,t) = _ from
        partialU_sub (hs.2.1 _ ht) (hlog.differentiableOn (by norm_num) _ ht)
          (hlogG.differentiableOn (by norm_num) _ ht),
        GT03.partialU_log (hs.2.1 _ ht) du (hs.2.2.2.2.2.1 _ ht).ne',
        GT03.partialU_log (hs.2.1 _ ht) dg (hG.2.2.2.2.2.1 _ ht).ne',
        hcD.2.2.2.2.1,hcD.2.2.2.2.2.1,eU,hg0,hgu]
      norm_num
    · rw [show partialV D (logLapseError Ω c) (t,t) = _ from
        partialV_sub (hs.2.1 _ ht) (hlog.differentiableOn (by norm_num) _ ht)
          (hlogG.differentiableOn (by norm_num) _ ht),
        GT03.partialV_log (hs.2.1 _ ht) du (hs.2.2.2.2.2.1 _ ht).ne',
        GT03.partialV_log (hs.2.1 _ ht) dg (hG.2.2.2.2.2.1 _ ht).ne',
        hcD.2.2.2.2.1,hcD.2.2.2.2.2.2,eV,hg0,hgv]
      norm_num
  have hMc : ContinuousOn M D :=
    (((contDiffOn_partialU (n := 1) hs.2.2.2.2.1 hs.2.1).continuousOn.mul
      (contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn).abs.add
      (((contDiffOn_partialV (n := 1) hG.2.2.2.2.1 hs.2.1).continuousOn.mul
        (contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn).abs)).add
      (hs.2.2.1.continuousOn.const_mul (|Λ|/2))
  have hbound (q : ℝ × ℝ) (hq : q ∈ D) :
      |partialU D (partialV D (logLapseError Ω c)) q| ≤ M q := by
    rw [rr63aC1_lapseWave hs hD0 hq]
    have hh := abs_add_le
      (-(partialU D φ q*partialV D f q+partialU D f q*partialV D (phi c) q)) ((Λ/2)*Ω q)
    rw [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (hs.2.2.2.2.2.1 q hq)] at hh
    have ha := abs_add_le (partialU D φ q*partialV D f q) (partialU D f q*partialV D (phi c) q)
    dsimp only [M]
    rw [mul_comm (partialV D (phi c) q)]
    linarith only [hh,ha]
  intro p hp hlt
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hsegU (s : ℝ) (ht : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := htri ⟨ht.1,ht.2,le_rfl⟩
  have hsegV (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := htri ⟨le_rfl,ht.1,ht.2⟩
  have hcv := (contDiffOn_partialV (n := 1) hL hs.2.1).continuousOn.comp (by fun_prop) hsegU
  have hcu := (contDiffOn_partialU (n := 1) hL hs.2.1).continuousOn.comp (by fun_prop) hsegV
  have hvb := incoming_null_majorant hlt.le hcv hsegU
    (fun s ht => differentiableWithinAt_partialV hL hs.2.1 (hsegU s ⟨ht.1.le,ht.2.le⟩))
    (fun s ht => hbound _ (hsegU s ⟨ht.1.le,ht.2.le⟩))
    ((hMc.comp (by fun_prop) hsegU).intervalIntegrable_of_Icc hlt.le)
  have hub := outgoing_null_majorant hlt.le hcu hsegV
    (fun t ht => differentiableWithinAt_partialU hL hs.2.1 (hsegV t ⟨ht.1.le,ht.2.le⟩))
    (fun t ht => by
      rw [← partialU_partialV_comm hL hs.2.1 (hsegV t ⟨ht.1.le,ht.2.le⟩)
        ((closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hlt ⟨le_rfl,ht.1.le,ht.2.le⟩))]
      exact hbound _ (hsegV t ⟨ht.1.le,ht.2.le⟩))
    ((hMc.comp (by fun_prop) hsegV).intervalIntegrable_of_Icc hlt.le)
  rw [(hzero p.2 (hsegU p.2 ⟨hlt.le,le_rfl⟩)).2,sub_zero] at hvb
  rw [(hzero p.1 (hsegV p.1 ⟨le_rfl,hlt.le⟩)).1,sub_zero] at hub
  exact ⟨hvb,hub⟩

end CriticalCollapse.Rij276
