module

public import CriticalCollapse.Proofs.Rij276.LapseIntegrals
public import CriticalCollapse.Proofs.Rij276.LapsePointwise
public import CriticalCollapse.Proofs.Rij276.LapseKernels
public import CriticalCollapse.Proofs.Rij276.LapseWeights

@[expose] public section
namespace CriticalCollapse.Rij276
open Set MeasureTheory Ri211 Riabc272 GarfExact DoubleNull

/-- Graph node RR-63A-C1, both C1 lapse weights in clause 6.6
(RR-63A-CLOSE L229–246; arXiv v1 L.1203–1204): evaluate the actual
nonnegative null majorants with explicit parameter-only constants.
The reciprocal factors (1-c²)^(-1) and delta^(-1) are retained until
the compact-parameter uniformity step. -/
theorem rr63aC1_lapseFirst {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    let δ := (1-c^2)*(3+2*c^2)/2
    let Cw := Real.sqrt (energyConstant Λ (c^2) K)*(|Λ|+1)
    let Cu := 2*radiusConstant Λ (c^2)/(1-c^2)+8*Cw+Real.sqrt (energyConstant Λ (c^2) K)
    let Cv := 8*Cw+Real.sqrt (energyConstant Λ (c^2) K)
    let a := 2*radiusConstant Λ (c^2)*(1+Cu)+(3/2)*|Λ|
    let b := (1+Cu)*Cv
    let Lv := a*K^(1/2-c^2)+b/δ+2*Cu
    let Lu := a/(1-c^2)+b+2*Cu
    ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 →
      |partialV (regionK (c^2) K uIn) (logLapseError Ω c) p| ≤ Lv*|p.1|^δ*Real.sqrt (|p.1|/|p.2|) ∧
      |partialU (regionK (c^2) K uIn) (logLapseError Ω c) p| ≤ Lu*|p.1|^δ := by
  intro δ Cw Cu Cv a b Lv Lu
  let D := regionK (c^2) K uIn
  let f := fun q => φ q-phi c q
  let M := fun q => |partialU D φ q*partialV D f q|+|partialV D (phi c) q*partialU D f q|+(|Λ|/2)*Ω q
  let N := fun q : ℝ × ℝ => a*(|q.1|/|q.2|)^(c^2)+b*|q.1|^(δ-1)+Cu*(|q.1|^δ*|q.1*q.2|^(-(1:ℝ)/2))
  have hD0 := regionK_subset_D0 (d := c^2) (uIn := uIn) hK
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub hG.2.2.2.2.1
  have hC : 0 ≤ radiusConstant Λ (c^2) := by unfold radiusConstant; positivity
  have hCu : 0 ≤ Cu := by dsimp [Cu,Cw]; positivity
  have hCv : 0 ≤ Cv := by dsimp [Cv,Cw]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg (c^2-3/4)]
  have hMc : ContinuousOn M D :=
    (((contDiffOn_partialU (n := 1) hs.2.2.2.2.1 hs.2.1).continuousOn.mul
      (contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn).abs.add
      (((contDiffOn_partialV (n := 1) hG.2.2.2.2.1 hs.2.1).continuousOn.mul
        (contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn).abs)).add
      (hs.2.2.1.continuousOn.const_mul (|Λ|/2))
  have hNc : ContinuousOn N D0 := by
    have hu : ContinuousOn (fun q : ℝ × ℝ => |q.1|) D0 := continuous_fst.abs.continuousOn
    have hv : ContinuousOn (fun q : ℝ × ℝ => |q.2|) D0 := continuous_snd.abs.continuousOn
    have hratio := (hu.div hv (fun q hq => (abs_pos.mpr hq.2.ne).ne')).rpow_const
      (p := c^2) (fun q hq => Or.inl (div_pos
        (abs_pos.mpr (hq.1.trans_lt hq.2).ne) (abs_pos.mpr hq.2.ne)).ne')
    have hpow := hu.rpow_const (p := δ-1)
      (fun q hq => Or.inl (abs_pos.mpr (hq.1.trans_lt hq.2).ne).ne')
    have hpowδ := hu.rpow_const (p := δ)
      (fun q hq => Or.inl (abs_pos.mpr (hq.1.trans_lt hq.2).ne).ne')
    have hprod : ContinuousOn (fun q : ℝ × ℝ => |q.1*q.2|) D0 :=
      (continuous_fst.mul continuous_snd).abs.continuousOn
    have hk := hprod.rpow_const (p := -(1:ℝ)/2)
      (fun q hq => Or.inl (abs_ne_zero.mpr (mul_ne_zero (hq.1.trans_lt hq.2).ne hq.2.ne)))
    exact ((hratio.const_mul a).add (hpow.const_mul b)).add ((hpowδ.mul hk).const_mul Cu)
  have hpoint := rr63aC1_lapseForcingBound hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hIntegral := rr63aC1_lapseIntegrals hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hgeo := rr63aC1_source_geometry hΛ hc hc1 hK huIn hcut hs hpos hcentre
  intro p hp hlt
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hv := (hD0 hp).2
  have hsegU (s : ℝ) (ht : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := htri ⟨ht.1,ht.2,le_rfl⟩
  have hsegV (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := htri ⟨le_rfl,ht.1,ht.2⟩
  have hIV := intervalIntegral.integral_mono_on hlt.le
    ((hMc.comp (by fun_prop) hsegU).intervalIntegrable_of_Icc (μ := volume) hlt.le)
    ((hNc.comp (by fun_prop) (fun s ht => hD0 (hsegU s ht))).intervalIntegrable_of_Icc (μ := volume) hlt.le)
    (fun s ht => hpoint (s,p.2) (hsegU s ht))
  have hIU := intervalIntegral.integral_mono_on hlt.le
    ((hMc.comp (by fun_prop) hsegV).intervalIntegrable_of_Icc (μ := volume) hlt.le)
    ((hNc.comp (by fun_prop) (fun t ht => hD0 (hsegV t ht))).intervalIntegrable_of_Icc (μ := volume) hlt.le)
    (fun t ht => hpoint (p.1,t) (hsegV t ht))
  simp only [Function.comp_def] at hIV hIU
  have hKv := incoming_lapse_kernel_integral hlt.le hv (sq_nonneg c) hδ ha hb hCu
  have hKu := outgoing_lapse_kernel_integral (δ := δ) hlt.le hv hc1 ha hb hCu
  have hW := rr63aC1_lapse_weight (by linarith : 1/2 ≤ c^2) hK hp
  have hWU := mul_le_mul_of_nonneg_left hW ha
  have hXone : 1 ≤ Real.sqrt (|p.1|/|p.2|) := by
    apply Real.one_le_sqrt.mpr
    apply (one_le_div (abs_pos.mpr hv.ne)).2
    rw [abs_of_neg hp.2.1,abs_of_neg hv]
    linarith only [hlt]
  have hP := mul_le_mul_of_nonneg_left hXone (show 0 ≤ (b/δ)*|p.1|^δ by positivity)
  have hupow : |p.1| ≤ |p.1|^δ := Real.self_le_rpow_of_le_one (abs_nonneg _) (hgeo p hp).2.2.1 hδ1
  have hUP := mul_le_mul_of_nonneg_left hupow (show 0 ≤ a/(1-c^2) by positivity)
  obtain ⟨hLv,hLu⟩ := hIntegral p hp hlt
  have hLv' := hLv.trans hIV
  have hLu' := hLu.trans hIU
  change |partialV D (logLapseError Ω c) p| ≤ ∫ s in p.1..p.2, N (s,p.2) at hLv'
  change |partialU D (logLapseError Ω c) p| ≤ ∫ t in p.1..p.2, N (p.1,t) at hLu'
  constructor
  · have hh := hLv'.trans hKv
    dsimp only [Lv]
    nlinarith only [hh,hWU,hP]
  · have hh := hLu'.trans hKu
    dsimp only [Lu]
    nlinarith only [hh,hUP]

end CriticalCollapse.Rij276
