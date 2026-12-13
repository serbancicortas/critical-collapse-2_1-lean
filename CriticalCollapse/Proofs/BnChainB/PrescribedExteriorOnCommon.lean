module

public import CriticalCollapse.Proofs.BnChainB.ExteriorRowsOnRetained
public import CriticalCollapse.Proofs.BnChainB.PrescribedMixedOverlap
public import CriticalCollapse.Proofs.BnChainA.PrescribedOldChart
public import CriticalCollapse.Proofs.BnChainD.SolutionCongruence

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 BnChainA DoubleNull Elem GammaCe Geom LocRi191

/-- Graph node BNCD-Z (BNCD-CLOSE §3.3, Z₆). The attached exterior of
the attained prescribed development supplies the H6 rows on any retained
member realizing the same outgoing radius and scalar data and centre.
Mixed uniqueness uses the vertex-normalized lapse, so no separate
lapse matching input is needed. -/
theorem bncdZ_prescribed_H6_on_retained
    {a C P B εa : ℝ} (ha : 0 ≤ a) (hC : 0 < C) (hP : 0 < P)
    (hB : 1 ≤ B) (hεa : 0 < εa) :
    ∃ M ≥ (1 : ℝ), ∀ {n : ℕ}, 1 ≤ n →
    ∀ {Λ εb ε uIn vStar b Vneg V₀ cut lo hi : ℝ},
      Λ < 0 → ε ∈ Icc εa εb → -1 < uIn → uIn < uEps ε →
      uEps ε ≤ vStar → vStar < 0 → uEps ε < b → b < 0 →
      Vneg < 0 → 0 < cut → cut ≤ V₀ → lo < 0 → 0 < hi →
      ∀ {F Fi K Ki : ℝ → ℝ},
      IsIncrDiffeoOn 4 F Fi (Icc Vneg V₀) (Icc lo hi) → F 0 = 0 →
      let t := uEps ε
      let L := b0VGamma n t
      let A := b0VGamma n uIn
      let H := bnc01CommonCoordinate n vStar
      let Hi := invFunOn H (Icc A V₀)
      let J := Icc (H 0) (H cut)
      let x := F ∘ Hi
      let D := kM uIn t (H cut)
      let Q := Icc uIn t ×ˢ Icc (0 : ℝ) hi
      IsIncrDiffeoOn 4 K Ki (Icc L V₀) (Icc t (K V₀)) →
      EqOn K (inverseOutgoingChart n) (Icc L (b0VGamma n b)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ J, |iteratedDerivWithin j x J z| ≤ B) →
      (∀ z ∈ J, B⁻¹ ≤ derivWithin x J z) →
      ∀ {c R Φ : ℝ → ℝ} {Ωd rd φd Ω r φ Ωw rw φw : ℝ × ℝ → ℝ},
      ∀ d : BackwardDevelopment 3 Λ (kM uIn t (K V₀)) (dataM uIn t (K V₀))
        centerLine c Ωd rd φd,
      d.domain = kM uIn t (K V₀) →
      (∀ V ∈ Icc L V₀, d.radius (t,K V) = R V ∧ d.scalar (t,K V) = Φ V) →
      IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ p ∈ D, p ∉ centerLine → 0 < r p) →
      (∀ p ∈ D ∩ centerLine, r p = 0 ∧ partialV D r p = 1/2 ∧ Ω p = 1 ∧ φ p = c p.1) →
      (∀ y ∈ Icc t (H cut), 0 < partialV D r (t,y)) →
      (∀ V ∈ Icc L cut, r (t,H V) = R V ∧ φ (t,H V) = Φ V) →
      IsDoubleNullSolution 3 Λ Q Ωw rw φw →
      (∀ p ∈ Q,
        Ωw p = paperChartLapse (Icc 0 hi) (K ∘ Fi) d.lapse p ∧
        rw p = paperChartField (K ∘ Fi) d.radius p ∧
        φw p = paperChartField (K ∘ Fi) d.scalar p) →
      (∀ p ∈ Q, 0 < rw p ∧ C⁻¹*|p.1|^(a+2) ≤ partialV Q rw p ∧
        partialV Q rw p ≤ C*|p.1|^(a+2) ∧ rw p ≤ C*|p.1| ∧
        C⁻¹*|p.1|^a ≤ Ωw p ∧ Ωw p ≤ C*|p.1|^a ∧
        |partialV Q φw p| ≤ P*|p.1|^(a+1) ∧
        |partialV Q (fun z => Real.log (Ωw z)) p| ≤ P*|p.1|^(a+1)) →
      ∀ p ∈ Icc uIn t ×ˢ J, M⁻¹ ≤ Ω p ∧ Ω p ≤ M ∧ 0 ≤ r p ∧ r p ≤ M ∧
        |partialV D r p|+|partialV D φ p|+|partialV D (fun z => Real.log (Ω z)) p| ≤ M := by
  obtain ⟨M,hM,transfer⟩ := bncdZ_exterior_rows_on_retained ha hC hP hB hεa
  refine ⟨M,hM,?_⟩
  intro n hn Λ εb ε uIn vStar b Vneg V₀ cut lo hi hΛ hε huIn hut
    htStar hvStar htb hb hNeg hCut hCut₀ hlo hhi F Fi K Ki hF hF0
    t L A H Hi J x D Q hK hKc hJets hLo c R Φ Ωd rd φd Ω r φ Ωw rw φw d
    hDom hOut hSol hPos hCentre hSlope hTrace hSolW hFields hRows
  have ht : t < 0 := htb.trans hb
  have hV₀ := hCut.trans_le hCut₀
  have hAL : A < L := (b0Vchart_lt_iff hn (hut.trans ht) ht).2 hut
  have hL : L < 0 := b0Vchart_neg ht
  have hA : A < 0 := hAL.trans hL
  have hHA : H A = uIn := bnc01_common_centre hn hvStar (hut.le.trans htStar)
  have hHL : H L = t := bnc01_common_centre hn hvStar htStar
  have hH : IsIncrDiffeoOn 4 H Hi (Icc A V₀) (Icc (H A) (H V₀)) :=
    (bnc01_common_compact_charts hn hvStar (hA.trans hV₀)).1
  have hm : StrictMono H := (bnc01_common_smooth hn hvStar).2.1
  obtain ⟨Γ,hΓ,hΓcentre,hΓchart,_,_⟩ :=
    bndO1_extended_prescribed_chart hn hut htb hb hV₀ hK hKc
  let S := Icc uIn (H cut)
  let χ := Γ ∘ Hi
  have hχFull : IsIncrDiffeoOn 4 χ (H ∘ invFunOn Γ (Icc A V₀))
      (Icc uIn (H V₀)) (Icc uIn (K V₀)) := by
    rw [← hHA]
    exact bnc01_diffeomorphism_comp hH.symm (hHA.symm ▸ hΓchart)
  have ht0 : t < H 0 := hHL ▸ hm hL
  have hHB : t < H cut := ht0.trans (hm hCut)
  have hXB : H cut ≤ H V₀ := hm.monotone hCut₀
  have hχ := (bnasm_native_chart_restrict hχFull
    ⟨le_rfl,hut.le.trans (hHB.le.trans hXB)⟩ ⟨hut.le.trans hHB.le,hXB⟩ (hut.trans hHB)).1
  have hFixed : EqOn χ id (Icc uIn t) := by
    intro y hy
    have hyV : b0VGamma n y ∈ Icc A V₀ :=
      ⟨(b0Vchart_le_iff hn (hut.trans ht) (hy.2.trans_lt ht)).2 hy.1,
        (b0Vchart_neg (hy.2.trans_lt ht)).le.trans hV₀.le⟩
    have hyH : H (b0VGamma n y) = y := bnc01_common_centre hn hvStar (hy.2.trans htStar)
    change Γ (Hi y) = y
    rw [(congrArg Hi hyH.symm).trans (hH.leftInvOn hyV)]
    exact hΓcentre y hy
  have hTop : χ (H cut) ≤ K V₀ := hχFull.mapsTo ⟨hut.le.trans hHB.le,hXB⟩ |>.2
  have hMatch (y : ℝ) (hy : y ∈ Icc t (H cut)) :
      r (t,y) = d.radius (t,χ y) ∧ φ (t,y) = d.scalar (t,χ y) := by
    have hyJ : y ∈ Icc (H A) (H V₀) := ⟨hHA ▸ hut.le.trans hy.1,hy.2.trans hXB⟩
    have hyH := hH.rightInvOn hyJ
    have hyV : Hi y ∈ Icc L cut := by
      exact ⟨hm.le_iff_le.mp (by rw [hyH,hHL]; exact hy.1),
        hm.le_iff_le.mp (by rw [hyH]; exact hy.2)⟩
    have hyV₀ : Hi y ∈ Icc L V₀ := Icc_subset_Icc_right hCut₀ hyV
    have h := hTrace _ hyV
    rw [hyH] at h
    change r (t,y) = d.radius (t,Γ (Hi y)) ∧ φ (t,y) = d.scalar (t,Γ (Hi y))
    rw [hΓ hyV₀]
    exact ⟨h.1.trans (hOut _ hyV₀).1.symm,h.2.trans (hOut _ hyV₀).2.symm⟩
  let Ωξ := paperChartLapse S χ d.lapse
  let rξ := paperChartField χ d.radius
  let φξ := paperChartField χ d.scalar
  have hAgree (p : ℝ × ℝ) (hp : p ∈ D) :
      Ω p = Ωξ p ∧ r p = rξ p ∧ φ p = φξ p := by
    have hp₁ : p.1 ∈ Icc uIn t := ⟨hp.1,hp.2.1⟩
    have hp₂ : p.2 ∈ S := ⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩
    have hle := hχ.strictMonoOn.monotoneOn ⟨hp.1,hp.2.1.trans hHB.le⟩ hp₂ hp.2.2.1
    have hpχ : (p.1,χ p.2) ∈ d.domain := by
      rw [hDom]
      have he : χ p.1 = p.1 := hFixed hp₁
      have hle' : p.1 ≤ χ p.2 := by simpa only [he] using hle
      exact ⟨hp.1,hp.2.1,hle',(hχ.mapsTo hp₂).2.trans hTop⟩
    exact bncdZ_retained_eq_prescribed_on_overlap hΛ hut hHB hχ hFixed hTop d
      hSol hPos hCentre hSlope hMatch p hp hpχ
  have hSolξ := BnChainD.bnc05_solution_congr hSol
    (fun p hp => (hAgree p hp).1.symm)
    (fun p hp => (hAgree p hp).2.1.symm)
    (fun p hp => (hAgree p hp).2.2.symm)
  have hΓ' : IsIncrDiffeoOn 4 Γ (invFunOn Γ (Icc A V₀)) (Icc A V₀) (Icc (Γ A) (Γ V₀)) := by
    rw [hΓcentre uIn ⟨le_rfl,hut.le⟩,hΓ ⟨hL.le.trans hV₀.le,le_rfl⟩]
    exact hΓchart
  have hSub : J ⊆ S := Icc_subset_Icc_left (hut.le.trans ht0.le)
  have hOutEq : EqOn (Γ ∘ Fi) (K ∘ Fi) (Icc 0 hi) := by
    intro w hw
    have hw' : w ∈ Icc lo hi := ⟨hlo.le.trans hw.1,hw.2⟩
    have hz := hF.mapsTo_inv hw'
    have hFz := hF.rightInvOn hw'
    have hz₀ := (hF.strictMonoOn.le_iff_le ⟨hNeg.le,hV₀.le⟩ hz).1
      (by rw [hF0,hFz]; exact hw.1)
    exact hΓ ⟨hL.le.trans hz₀,hz.2⟩
  have hFields' (p : ℝ × ℝ) (hp : p ∈ Q) :
      Ωw p = paperChartLapse (Icc 0 hi) (Γ ∘ Fi) d.lapse p ∧
      rw p = paperChartField (Γ ∘ Fi) d.radius p ∧
      φw p = paperChartField (Γ ∘ Fi) d.scalar p := by
    obtain ⟨hΩ,hr,hφ⟩ := hFields p hp
    have hφi := hOutEq hp.2
    have hDer := derivWithin_congr hOutEq hφi
    simpa only [paperChartLapse,paperChartField,hφi,hDer] using ⟨hΩ,hr,hφ⟩
  have hZ := transfer hε huIn hut hA hNeg hCut hCut₀ hlo hhi
    hH hHA ht0.le hF hF0 hΓ' (fun _ _ => rfl)
    (fun z hz => hχ.contDiffOn.differentiableOn (by norm_num) z (hSub hz))
    hJets hLo hSolξ hSolW hFields' hRows
  intro p hp
  have hpD : p ∈ D := ⟨hp.1.1,hp.1.2,hp.1.2.trans (ht0.le.trans hp.2.1),hp.2.2⟩
  obtain ⟨hO,hr,hφ⟩ := hAgree p hpD
  rw [hO,hr,DoubleNull.partialV_congr (fun q hq => (hAgree q hq).2.1) hpD,
    DoubleNull.partialV_congr (fun q hq => (hAgree q hq).2.2) hpD,
    DoubleNull.partialV_congr (fun q hq => congrArg Real.log (hAgree q hq).1) hpD]
  exact hZ p hp

end CriticalCollapse.BnChainB
