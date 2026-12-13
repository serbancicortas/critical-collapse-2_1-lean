module

public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.B0ChainA.CurveSolution
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.Glim313.Main
public import CriticalCollapse.Proofs.RiiOwnerC.ActualCurveData

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 B0x287 Elem DoubleNull B0ChainA

/-- BN-03, exterior background gamma at the interface (TeX L.2358–2359).
Transport the landed Region II limit into the physical barred chart.
The data-on-C constant is fixed before the cone cutoff and error bound. -/
theorem bn03_physical_gamma_trace_of_curveData
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ω)
        (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
      HasCurveCData (b0c n) Λ uIn (CriticalCollapse.regionI (b0c n) Λ uIn)
        A (paperLapse n Ω) (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
      ∀ u ∈ Ico uIn 0, 0 < partialV (b0P n uIn V0) r (u,0) →
        Tendsto (fun V => Ω (u,V) / partialV (b0P n uIn V0) r (u,V))
          (𝓝[<] 0) (𝓝 (Ω (u,0) / partialV (b0P n uIn V0) r (u,0))) ∧
        ∃ e : ℝ, |e| ≤ C * |u| ^ (2 - b0alpha n) ∧
          Ω (u,0) / partialV (b0P n uIn V0) r (u,0) =
            (4 * (b0c n ^ 2 + 2) / |Λ|) * |u| ^ (-2 : ℝ) * (1 + e) := by
  obtain ⟨U,hU,C,hC,limit⟩ := Glim313.c0MinusLimits n hn Λ hΛ A hA
  let w := b0c n ^ 2 + 1
  let U₁ := (1 / (2 * b0K n Λ)) ^ (1 / w)
  have hK := b0K_pos n hΛ
  have hw : 0 < w := by dsimp [w]; positivity
  have hhalf : 0 < 1 / (2 * b0K n Λ) := by positivity
  have hU₁ : 0 < U₁ := Real.rpow_pos_of_pos hhalf _
  have hpow : U₁ ^ w = 1 / (2 * b0K n Λ) := by
    simpa only [U₁, one_div] using Real.rpow_inv_rpow hhalf.le hw.ne'
  refine ⟨min U U₁, lt_min hU hU₁, C, hC, ?_⟩
  intro uIn huIn V0 hV0 Ω r φ hsol hcentre hcurve u hu hrv
  let D := b0P n uIn V0
  let P := regionIIV n (b0c n) Λ uIn
  let T := fun p => toUV n (Eiib299.chartW n p)
  let J := fun p : ℝ × ℝ => 2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)
  let γ := fun p => Ω p / partialV D r p
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hpaper,_⟩ := B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV0 hsol
  have hUin : uIn ∈ Ico (-U) 0 := ⟨by linarith [huIn.1, min_le_left U U₁], huIn.2⟩
  have hUin₁ : |uIn| ≤ U₁ := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1, min_le_right U U₁]
  have hP1 : b0K n Λ * |uIn| ^ w < 1 := by
    have hle := Real.rpow_le_rpow (abs_nonneg uIn) hUin₁ hw.le
    rw [hpow] at hle
    have hle' := mul_le_mul_of_nonneg_left hle hK.le
    have hh : b0K n Λ * (1 / (2 * b0K n Λ)) = 1 / 2 := by field_simp
    rw [hh] at hle'
    exact hle'.trans_lt (by norm_num)
  have hpaper₂ : IsDoubleNullSolution 2 Λ (b0D uIn) (paperLapse n Ω)
      (fun p => r (toUV n p)) (fun p => φ (toUV n p)) :=
    ⟨le_rfl, hpaper.2.1, hpaper.2.2.1.of_le (by norm_num),
      hpaper.2.2.2.1.of_le (by norm_num), hpaper.2.2.2.2.1.of_le (by norm_num),
      hpaper.2.2.2.2.2⟩
  obtain ⟨_,γ0,e,_,_,hl⟩ := limit (b0c n) (b0c_sq_eq n hn) uIn hUin
    (paperLapse n Ω) (fun p => r (toUV n p)) (fun p => φ (toUV n p))
    hpaper₂ hcentre hcurve
  obtain ⟨he,_,ht⟩ := hl u hu
  have hneg : ∀ p ∈ P, p.2 < 0 :=
    fun p hp => ((SmallB151.regionIIV_iff hn1 (b0c n) Λ uIn p).mp hp).2.2.2
  have hsub : P ⊆ D := by
    intro p hp
    have hp' := (SmallB151.regionIIV_iff hn1 (b0c n) Λ uIn p).mp hp
    obtain ⟨hu₁,hu₀,hVC,hp₀⟩ := hp'
    have hv := (B0ChainA.hyp51_frozen_chart hn Λ uIn).2 p.1
    have hl := glue_curve_gap hΛ huIn.2 hP1 p.1 ⟨hu₁,hu₀⟩
    have hVCneg := b0vC_neg n hΛ hu₀
    have hgap := (b0Vchart_le_iff hn1 hu₀ hVCneg).mpr hl.le
    exact ⟨hu₁,hu₀,hgap.trans (hv.trans_le hVC),hp₀.le.trans hV0.le⟩
  have hT : EqOn T id P := by
    change EqOn T id (regionIIV n (b0c n) Λ uIn)
    rw [← (B0ChainA.hyp51_frozen_chart hn Λ uIn).1]
    rintro p ⟨q,hq,rfl⟩
    simp [T,Eiib299.chartW,toUV,show b0Vchart n q.2 = coordV n q.2 from rfl,
      SmallB151.negPow_coordV hn1 hq.2.2.2.le]
  have hEq : ∀ p ∈ P,
      J p * paperLapse n Ω (Eiib299.chartW n p) /
        partialV P (fun q => r (T q)) p = γ p := by
    intro p hp
    have hd := (RiiOwnerB.regionIIV_calculus hn (b0c_sq_eq n hn) hΛ (uIn := uIn)).1
    have er : EqOn (fun q => r (T q)) r P := fun q hq => congrArg r (hT hq)
    rw [DoubleNull.partialV_congr er hp,
      Model2.partialV_subset hsub hd hp
        (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hsub hp))]
    have hJ : J p ≠ 0 := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hpR : 0 < |p.2| := abs_pos.mpr (hneg p hp).ne
      dsimp [J]
      positivity
    have h₂ : b0Vchart n ((Eiib299.chartW n p).2) = p.2 := congrArg Prod.snd (hT hp)
    rw [paperLapse,h₂,show toUV n (Eiib299.chartW n p) = p from hT hp]
    change J p * (Ω p / J p) / _ = _
    rw [mul_div_cancel₀ _ hJ]

  have hVC0 : coordV n (vCurve (b0c n) Λ u) < 0 := by
    rw [← (B0ChainA.hyp51_frozen_chart hn Λ uIn).2 u]
    exact b0Vchart_neg (b0vC_neg n hΛ hu.2)
  have hnearP : ∀ᶠ V in 𝓝[<] (0 : ℝ), (u,V) ∈ P := by
    filter_upwards [Ioo_mem_nhdsLT hVC0] with V hV
    exact (SmallB151.regionIIV_iff hn1 (b0c n) Λ uIn (u,V)).mpr
      ⟨hu.1,hu.2,hV.1.le,hV.2⟩
  have hp : (u,0) ∈ D := ⟨hu.1,hu.2,(b0Vchart_neg hu.2).le,hV0.le⟩
  have hc := (hsol.2.2.1.continuousOn _ hp).div
    (DoubleNull.differentiableWithinAt_partialV
      (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1 hp).continuousWithinAt hrv.ne'
  have hmap : Tendsto (fun V : ℝ => (u,V)) (𝓝[<] 0) (𝓝[D] (u,0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT (b0Vchart_neg (n := n) hu.2)] with V hV
    exact ⟨hu.1,hu.2,hV.1.le,hV.2.le.trans hV0.le⟩
  have ht' := ht.congr' (hnearP.mono (fun V hV => hEq (u,V) hV))
  refine ⟨hc.tendsto.comp hmap, e u, he, ?_⟩
  have hh := tendsto_nhds_unique (hc.tendsto.comp hmap) ht'
  change γ (u,0) = _ at hh
  change γ (u,0) = _
  simpa only [div_eq_mul_inv (4 * (b0c n ^ 2 + 2))] using hh

end CriticalCollapse.BnChainA
