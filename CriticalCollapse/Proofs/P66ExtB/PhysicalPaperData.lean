module

public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete
public import CriticalCollapse.Proofs.ExtOwnerD.ClosedChain
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.P66ExtB.PhysicalLimit

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set P51x289 B0 Elem B0ChainA

private theorem physicalSlope_for_paper_data
    {n : ℕ} (hn : 1 ≤ n) {Λ a C : ℝ} (hΛ : Λ < 0) (hC : 0 < C)
    {Ω r φ ΩV rV φV : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ
      (toUV n '' B0.regionII n Λ a ∪ coneC0minus a) Ω r φ)
    (hII : IsDoubleNullSolution 3 Λ (toUV n '' B0.regionII n Λ a) ΩV rV φV)
    (hr : EqOn r rV (toUV n '' B0.regionII n Λ a))
    (hlower : ∀ p ∈ toUV n '' B0.regionII n Λ a,
      C⁻¹ * |p.1|^(b0c n^2+2) ≤ partialV (toUV n '' B0.regionII n Λ a) rV p) :
    ∀ p ∈ toUV n '' B0.regionII n Λ a ∪ coneC0minus a,
      0 < partialV (toUV n '' B0.regionII n Λ a ∪ coneC0minus a) r p := by
  let R := toUV n '' B0.regionII n Λ a
  let D := R ∪ coneC0minus a
  let lower : ℝ × ℝ → ℝ := fun p => C⁻¹ * |p.1|^(b0c n^2+2)
  have hR : R ⊆ D := subset_union_left
  have hc := hSol.2.2.2.1
  have hcont : ContinuousOn (partialV D r) D :=
    (Calc.contDiffOn_partialV (n := 1) hSol.2.1 (hc.of_le (by norm_num))).continuousOn
  have hl : ContinuousOn lower D :=
    (continuous_const.mul (continuous_abs.comp continuous_fst |>.rpow_const
      (fun _ => Or.inr (by positivity)))).continuousOn
  have hm : EqOn (fun p => max (lower p) (partialV D r p)) (partialV D r) R := by
    intro p hp
    apply max_eq_right
    rw [← Model2.partialV_subset hR hII.2.1 hp
        (hc.differentiableOn (by norm_num) p (hR hp)), Calc.partialV_congr hr hp]
    exact hlower p hp
  have he := reg41_extension_unique hn hΛ (continuous_max.comp_continuousOn (hl.prodMk hcont)) hcont hm
  intro p hp
  have hp1 : p.1 < 0 := by
    rcases hp with hp | hp
    · exact ((reg41_region_iff hn hΛ).1 hp).2.1
    · exact hp.2.1
  have hpos : 0 < lower p := mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos (abs_pos.mpr hp1.ne) _)
  exact hpos.trans_le ((le_max_left (lower p) (partialV D r p)).trans_eq (he hp))

/-- Graph node P66-TRANS (P66-BOOTSTRAP L406–420, TeX L2302–2328).
Keep the complete paper-chart smoothness and center data of the selected
negative background when pasting it to the exterior limit. This supplies
the B0-SOL conclusion on the same fields as the quantitative exterior rows. -/
theorem physicalLimit_with_paper_data (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U V C_H : ℝ, 0 < U ∧ 0 < V ∧ 1 ≤ C_H ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ V →
    ∃ B : ExteriorBackground 3 n Λ κ C_H a,
    ∃ F : ExteriorAuxiliaryFamily B T,
    ∃ ΩE rE φE Ωm rm φm Ω r φ : ℝ × ℝ → ℝ,
      let Dm := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
      B.domain = (toUV n '' B0.regionII n Λ a ∪ coneC0minus a) ∧
      (∀ p ∈ B.domain, 0 < partialV B.domain B.radius p) ∧
      IsDoubleNullSolution 3 Λ (exterior a T) ΩE rE φE ∧
      localCkLimit 3 a T F.lapse ΩE ∧
      localCkLimit 4 a T F.radius rE ∧
      localCkLimit 3 a T F.scalar φE ∧
      B.domain ⊆ Dm ∧ EqOn Ωm B.lapse B.domain ∧ EqOn rm B.radius B.domain ∧
      EqOn φm B.scalar B.domain ∧ IsDoubleNullSolution 3 Λ Dm Ωm rm φm ∧
      (∀ p ∈ Dm, 0 < partialV Dm rm p) ∧
      (EqOn Ω Ωm Dm ∧ EqOn r rm Dm ∧ EqOn φ φm Dm) ∧
      (EqOn Ω ΩE (exterior a T) ∧ EqOn r rE (exterior a T) ∧ EqOn φ φE (exterior a T)) ∧
      IsDoubleNullSolution 3 Λ (b0P n a T) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (B0x287.paperLapse n Ω) (b0D a) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a T) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
        partialV (b0P n a T) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2 := by
  intro κ
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UB,VB,C_I,C_H,_,hUB,hVB,hCI,hCH,_,hB⟩ :=
    B0ChainANinth.b0In51_source n hn Λ hΛ
  obtain ⟨UA,VA,hUA,hVA,hA⟩ :=
    ExtOwnerD.exteriorAuxiliaryFamily_exists n 3 hn (by norm_num) Λ κ C_H hΛ hκ hCH
  obtain ⟨UC,hUC,VC,hVC,hC⟩ := B0ChainANinth.b0_convergence_source n hn Λ C_H hΛ hCH
  obtain ⟨UP,hUP,_,hP⟩ := b0_source_cutoff n Λ hΛ
  refine ⟨min UP (min UB (min UA UC)),min VB (min VA VC),C_H,
    lt_min hUP (lt_min hUB (lt_min hUA hUC)),lt_min hVB (lt_min hVA hVC),hCH,?_⟩
  intro a T ha haAll hT hTV
  have haP := hP a (haAll.trans (min_le_left _ _))
  have haU := haAll.trans (min_le_right _ _)
  have haA := (haU.trans (min_le_right _ _)).trans (min_le_left UA UC)
  have haC := (haU.trans (min_le_right _ _)).trans (min_le_right UA UC)
  have hTA := (hTV.trans (min_le_right _ _)).trans (min_le_left VA VC)
  have hTC := (hTV.trans (min_le_right _ _)).trans (min_le_right VA VC)
  obtain ⟨ΩI,rI,φI,ΩV,rV,φV,h31,h41,B,hD,eO,er,eφ,_⟩ :=
    hB a T (haU.trans (min_le_left _ _)) ha hT (hTV.trans (min_le_left _ _))
  obtain ⟨F⟩ := hA a T ha haA hT hTA B
  obtain ⟨ΩE,rE,φE,hs,hΩ,hr,hφ,_,_,hMatch⟩ := (hC a T haC ha hT hTC B F).2.1
  have hSlope : ∀ p ∈ B.domain, 0 < partialV B.domain B.radius p := by
    have hSol := B.solution
    rw [hD] at hSol ⊢
    apply physicalSlope_for_paper_data (by omega) hΛ hCI hSol (h41.2.1 3 (by norm_num)) er
    intro p hp
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (inv_nonneg.mpr hCI.le)).trans (h41.2.2.2.2.2.1 p hp).2.2.1
  let Dm := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  obtain ⟨Ωm,rm,φm,Ωb,rb,φb,eb,hsb,_,_,em,hsm,hPaper,hCenter⟩ :=
    b0Sol_negative_of_inputs n hn Λ C_I hΛ hCI a ha haP
      ΩI rI φI ΩI rI φI ΩV rV φV h31 h41
  have hBsub : B.domain ⊆ Dm := by
    rw [hD]
    intro p hp
    rcases hp with hp | hp
    · have hR : B0.regionII n Λ a ⊆ b0D a := by
        have hPcurve : ∀ u ∈ Ico a 0, b0vC n Λ u > u :=
          fun u hu => (b0Par_P1 n hn hΛ ha).2 (physicalCurveCutoff n hΛ ha haP) u hu
        rw [← regionI_union_regionII hΛ hPcurve]
        exact subset_union_right
      have hD' : p ∈ toUV n '' b0D a := image_mono hR hp
      rw [toUV_image_b0D (by omega : 1 ≤ n)] at hD'
      exact ⟨hD'.1,hD'.2.1,hD'.2.2.1,hD'.2.2.2.le⟩
    · exact ⟨hp.1,hp.2.1,by rw [hp.2.2]; exact (b0Vchart_neg (n := n) hp.2.1).le,
        hp.2.2.le⟩
  have hSB := B.solution
  rw [hD] at hSB
  have eqO := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsb.2.2.1.continuousOn hSB.2.2.1.continuousOn (eb.1.trans eO.symm)
  have eqr := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsb.2.2.2.1.continuousOn hSB.2.2.2.1.continuousOn (eb.2.1.trans er.symm)
  have eqφ := reg41_extension_unique (by omega : 1 ≤ n) hΛ
    hsb.2.2.2.2.1.continuousOn hSB.2.2.2.2.1.continuousOn (eb.2.2.trans eφ.symm)
  have emO : EqOn Ωm B.lapse B.domain := hD ▸ em.1.trans eqO
  have emr : EqOn rm B.radius B.domain := hD ▸ em.2.1.trans eqr
  have emφ : EqOn φm B.scalar B.domain := hD ▸ em.2.2.trans eqφ
  have eJet {f g : ℝ × ℝ → ℝ} {k j : ℕ}
      (hf : ContDiffOn ℝ k f Dm) (he : EqOn f g B.domain) (hj : j ≤ k)
      {u : ℝ} (hu : u ∈ Ico a 0) :
      ((partialV Dm)^[j] f) (u,0) = ((partialV B.domain)^[j] g) (u,0) :=
    (Ren227.iterate_partialV_subset hBsub B.solution.2.1 hsm.2.1 hf hj (B.cone u hu)).symm.trans
      (Calc.iterate_partialV_congr j he (B.cone u hu))
  have hlog : ContDiffOn ℝ 3 (fun p => Real.log (Ωm p)) Dm :=
    hsm.2.2.1.log (fun p hp => (hsm.2.2.2.2.2.1 p hp).ne')
  obtain ⟨Ω,r,φ,eM,eE,hGlobal⟩ := b0Sol_paste_actual_domain (by omega : 1 ≤ n) ha hT hsm hs
    (fun j hj u hu => (eJet hsm.2.2.2.2.1 emφ hj hu).trans ((hMatch u hu).2.2.2.1 j hj).symm)
    (fun j hj u hu => (eJet hlog (fun p hp => congrArg Real.log (emO hp)) hj hu).trans
      ((hMatch u hu).2.2.2.2.1 j hj).symm)
    (fun j hj u hu => (eJet hsm.2.2.2.1 emr hj hu).trans ((hMatch u hu).2.2.2.2.2 j hj).symm)
  have hSlopeM : ∀ p ∈ Dm, 0 < partialV Dm rm p := by
    intro p hp
    rcases lt_or_eq_of_le hp.2.2.2 with hv | hv
    · have hPG : Dm ⊆ b0P n a T :=
        fun q hq => ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.trans hT.le⟩
      have heV := (Calc.partialV_congr eM.2.1 hp).symm.trans
        (Model2.partialV_subset hPG hsm.2.1 hp
          (hGlobal.2.2.2.1.differentiableOn (by norm_num) p (hPG hp)))
      rw [heV]
      have hmem : p ∈ toUV n '' b0D a := by
        rw [toUV_image_b0D (by omega : 1 ≤ n)]
        exact ⟨hp.1,hp.2.1,hp.2.2.1,hv⟩
      obtain ⟨q,hq,rfl⟩ := hmem
      obtain ⟨hPaperSol,hChart⟩ := B0ChainB.paperChart_solutionAndPartialV hn ha hT hGlobal
      have hCenterR (u : ℝ) (hu : u ∈ Ico a 0) : r (u,b0VGamma n u) = 0 := by
        have hm : (u,b0VGamma n u) ∈ Dm := ⟨hu.1,hu.2,le_rfl,(b0Vchart_neg (n := n) hu.2).le⟩
        exact (eM.2.1 hm).trans (hCenter u hu).1
      have hVCenter (u : ℝ) (hu : u ∈ Ico a 0) :
          partialV (b0D a) (fun p => r (toUV n p)) (u,u) = 1/2 := by
        rw [hChart (u,u) ⟨hu.1,le_rfl,hu.2⟩]
        change partialV (b0P n a T) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2
        have hm : (u,b0VGamma n u) ∈ Dm :=
          ⟨hu.1,hu.2,le_rfl,(b0Vchart_neg (n := n) hu.2).le⟩
        rw [← Model2.partialV_subset hPG hsm.2.1 hm
          (hGlobal.2.2.2.1.differentiableOn (by norm_num) _ (hPG hm)),
          Calc.partialV_congr eM.2.1 hm]
        exact (hCenter u hu).2.2.2
      have hMono := B0.b0Mono hΛ (hPaperSol.2.2.2.1.of_le (by norm_num))
        hPaperSol.2.2.2.2.2.1 (fun x hx => (hPaperSol.2.2.2.2.2.2 x hx).2.1)
        hCenterR hVCenter q hq
      have hden : 0 < 2*(n:ℝ)*|b0VGamma n q.2|^(2*(n:ℝ)-1) := by
        have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hv' : 0 < |b0VGamma n q.2| := abs_pos.mpr (b0Vchart_neg (n := n) hq.2.2).ne
        positivity
      exact (div_pos_iff_of_pos_right hden).mp
        (hChart q hq ▸ (show 0 < partialV (b0D a) (fun p => r (toUV n p)) q from
          (by norm_num : (0:ℝ) < 1/2).trans_le hMono.2.1))
    · have hu : p.1 ∈ Ico a 0 := ⟨hp.1,hp.2.1⟩
      have hb : p ∈ B.domain := by simpa only [← hv] using B.cone p.1 hu
      have e := (Model2.partialV_subset hBsub B.solution.2.1 hb
        (hsm.2.2.2.1.differentiableOn (by norm_num) p hp)).symm.trans (Calc.partialV_congr emr hb)
      exact e ▸ hSlope p hb
  let Q := b0P n a T
  have hsub : Dm ⊆ Q := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hT.le⟩
  have hmap : MapsTo (toUV n) (b0D a) Dm := by
    intro p hp
    have hm : toUV n p ∈ toUV n '' b0D a := mem_image_of_mem _ hp
    rw [toUV_image_b0D (by omega : 1 ≤ n)] at hm
    exact ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.le⟩
  have hPaperGlobal (k : ℕ) :
      ContDiffOn ℝ k (B0x287.paperLapse n Ω) (b0D a) ∧
      ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
      ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a) := by
    obtain ⟨hO, hR, hφ⟩ := hPaper k
    refine ⟨hO.congr ?_,hR.congr (fun p hp => eM.2.1 (hmap hp)),
      hφ.congr (fun p hp => eM.2.2 (hmap hp))⟩
    intro p hp
    unfold B0x287.paperLapse
    rw [eM.1 (hmap hp)]
  have eU (p : ℝ × ℝ) (hp : p ∈ Dm) : partialU Q r p = partialU Dm rm p :=
    (Model2.partialU_subset hsub hsm.2.1 hp
      (hGlobal.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))).symm.trans
      (DoubleNull.partialU_congr eM.2.1 hp)
  have eV (p : ℝ × ℝ) (hp : p ∈ Dm) : partialV Q r p = partialV Dm rm p :=
    (Model2.partialV_subset hsub hsm.2.1 hp
      (hGlobal.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))).symm.trans
      (Calc.partialV_congr eM.2.1 hp)
  refine ⟨B,F,ΩE,rE,φE,Ωm,rm,φm,Ω,r,φ,hD,hSlope,hs,hΩ,hr,hφ,
    hBsub,emO,emr,emφ,hsm,hSlopeM,eM,eE,hGlobal,hPaperGlobal,?_⟩
  intro u hu
  have hm : (u,b0VGamma n u) ∈ Dm :=
    ⟨hu.1,hu.2,le_rfl,(b0Vchart_neg (n := n) hu.2).le⟩
  obtain ⟨hR,hM,hφ,hV⟩ := hCenter u hu
  refine ⟨(eM.2.1 hm).trans hR,?_,(eM.2.2 hm).trans hφ,?_⟩
  · unfold hawkingMass
    rw [eM.1 hm,eM.2.1 hm,eU _ hm,eV _ hm]
    exact hM
  · rw [eV _ hm]
    exact hV

end CriticalCollapse.P66ExtB
