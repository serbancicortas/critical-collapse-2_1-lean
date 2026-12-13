module

public import CriticalCollapse.Proofs.P66ExtB.SourceBackgroundJacobian
public import CriticalCollapse.Proofs.CovRootA.RestrictedGeometry

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.Prio11
open Set B0 B0x287 Elem NCData P51x289 P66ExtB
open scoped ContDiff

private theorem sourceNegativeRectangle (n : ℕ) (hn : 4 ≤ n) {Λ a ε₀ : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hε₀ : 0 < ε₀)
    (haP : |a| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))) :
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    ∃ θ > 0, θ ≤ ε₀ ∧ ∀ ε ∈ Ioo 0 θ, vneg ε < 0 ∧
      Icc a (uEps ε) ×ˢ Icc (vneg ε) 0 ⊆
        {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0} := by
  intro vneg
  have hbase : |a| < (curveCoeffEps (b0c n) Λ 0) ^ (-(1 / (b0c n ^ 2 + 1))) := by
    simpa [curveCoeffEps,zEps,cEps,b0K,b0z] using haP
  obtain ⟨σ,hσ,hOrder⟩ := exists_smallEps_orderCutoff hΛ (b0Par_c_pos n hn).ne' hbase
  obtain ⟨θ,hθ,hCut⟩ :=
    cutoff_uniform_threshold (abs_pos.mpr ha.ne) (lt_min hε₀ hσ)
  refine ⟨θ,hθ.1,hθ.2.trans ((min_le_left _ _).trans (min_le_left _ _)),?_⟩
  intro ε hε
  obtain ⟨hεmin,_,hAbs⟩ := hCut ε hε
  have heNeg := uEps_neg hε.1
  have hae : a < uEps ε := by
    rw [abs_of_neg heNeg,abs_of_neg ha] at hAbs
    linarith
  obtain ⟨hce,hs⟩ := hOrder ε hε.1 (hεmin.2.trans_le (min_le_right _ _))
  have hve := vCurveEps_neg (b0c n) Λ ε (uEps ε) hΛ hce heNeg
  have hgt := vCurveEps_gt_u_onInterval hΛ hce ha heNeg hs (uEps ε) ⟨hae.le,le_rfl⟩
  refine ⟨b0Vchart_neg hve,?_⟩
  intro p hp
  have hp1 := hp.1.2.trans_lt heNeg
  have hl := (b0Vchart_le_iff (by omega : 1 ≤ n) hp1 hve).2 (hp.1.2.trans hgt.le)
  exact ⟨hp.1.1,hp1,hl.trans hp.2.1,hp.2.2⟩

private theorem sourceNegative_uniqueDiffOn (n : ℕ) (hn : 4 ≤ n) (a : ℝ) :
    UniqueDiffOn ℝ (b0P n a 0) := by
  intro p hp
  let b := p.1 / 2
  have hpb : p.1 < b := by dsimp [b]; linarith [hp.2.1]
  have hb : b < 0 := by dsimp [b]; linarith [hp.2.1]
  have hwidth : ∀ t ∈ Icc a b, b0VGamma n t < (0 : ℝ) :=
    fun t ht => b0Vchart_neg (n := n) (ht.2.trans_lt hb)
  have hder : ∀ t ∈ Icc a b,
      HasDerivWithinAt (b0VGamma n) (deriv (b0VGamma n) t) (Icc a b) t :=
    fun t ht => (CovRootA.centreChartJacobian hn (ht.2.trans_lt hb)).2.1.hasDerivWithinAt
  have hstrip := XiOde.uniqueDiffOn_curvedStrip (hp.1.trans_lt hpb) hwidth hder
  have hpstrip : p ∈ XiOde.curvedStrip a b 0 (b0VGamma n) :=
    ⟨⟨hp.1, hpb.le⟩, hp.2.2⟩
  exact (hstrip p hpstrip).mono fun q hq => ⟨hq.1.1, hq.1.2.trans_lt hb, hq.2⟩

/-- Graph nodes P66-TRANS and P66-CORNER (P66-BOOTSTRAP L406–432):
restrict each source background to its two charts, preserving all thirteen
exterior rows and the seam jets. The negative matching cone fits after a
uniform cutoff in the incoming time and a per-cone cutoff in epsilon. -/
theorem p66_sourceBackgroundCharts (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
    (hΛ : Λ < 0) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    let κ := kappaLN n (b0c n) Λ
    let q := b0c n^2
    ∃ U_E V_E CE : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ V_E → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
       (∀ k : ℕ,
         ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
         ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
         ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
       ∀ u ∈ Ico a 0,
         r (u,b0VGamma n u) = 0 ∧
         hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
         φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
         partialV (b0P n a V₀) r (u,b0VGamma n u) /
           (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
    ∀ (B : ExteriorBackground 3 n Λ κ C_H a) (F₀ : ExteriorAuxiliaryFamily B V₀),
      localCkLimit 3 a V₀ F₀.lapse Ω →
      localCkLimit 4 a V₀ F₀.radius r →
      localCkLimit 3 a V₀ F₀.scalar φ →
      let I := Ico a (0 : ℝ)
      let D := I ×ˢ Icc 0 V₀
      let Sminus := b0P n a 0
      let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
      ∃ ε₁ > 0, ε₁ ≤ ε₀ ∧
    IsDoubleNullSolution 3 Λ D Ω r φ ∧
    IsDoubleNullSolution 3 Λ Sminus Ω r φ ∧
    (∀ ε ∈ Ioo 0 ε₁, vneg ε < 0 ∧ Icc a (uEps ε) ×ˢ Icc (vneg ε) 0 ⊆ Sminus) ∧
    (∀ p ∈ Sminus, 0 < partialV Sminus r p) ∧
    (∀ a₁ ∈ I,
      let Q := Ico a₁ (0 : ℝ) ×ˢ Icc 0 V₀
      ∀ p ∈ Q,
      CE⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE*|Real.log (-p.1)| ∧
      CE⁻¹*|p.1|^(-1 : ℝ) ≤ |partialU Q φ p| ∧
      |partialU Q φ p| ≤ CE*|p.1|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)-1)) ∧
      |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
      |partialU Q r p+1/2| ≤ CE*|p.1|^(q+1) ∧
      |partialV Q r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-b0alpha n) ∧
      (∀ i ≤ 4, |((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 4, |partialU Q ((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1))) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      |partialU Q Ω p| ≤ CE*|p.1|^(q-1) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤
          CE*|p.1|^((j : ℝ)*(q+1)-1))) ∧
    (∀ u ∈ I,
      Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0) ∧
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV Sminus)^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV Sminus)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV Sminus)^[j] r) (u,0))) := by
  intro κ q
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UR,VR,CE,hUR,hVR,hCE,hRows⟩ :=
    sourceRows_from_landed_limit n hn Λ κ C_H hΛ hκ hCH
  obtain ⟨UP,hUP,_,hP⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  have hα := (b0Par_two_sub_alpha n hn).2.1
  let UPos := min (1/2 : ℝ) ((κ/(4*CE))^(1/(2-b0alpha n)))
  have hUPos : 0 < UPos := lt_min (by norm_num)
    (Real.rpow_pos_of_pos (div_pos hκ (mul_pos (by norm_num) (by linarith))) _)
  refine ⟨min UR (min UP UPos),VR,CE,lt_min hUR (lt_min hUP hUPos),hVR,hCE,?_⟩
  intro a V₀ ε₀ ha haU hV₀ hV₀E hε₀ Ω r φ hSol B F₀ hΩ hr hφ I D Sminus vneg
  have hSmall := (haU.trans (min_le_right _ _)).trans (min_le_right _ _)
  let P := b0P n a V₀
  have hDP : D ⊆ P := fun _ hp =>
    ⟨hp.1.1,hp.1.2,(b0Vchart_neg (n := n) hp.1.2).le.trans hp.2.1,hp.2.2⟩
  have hDu : UniqueDiffOn ℝ D := (uniqueDiffOn_Ico a 0).prod (uniqueDiffOn_Icc hV₀)
  have hsPos := Model2.isDoubleNullSolution_mono hSol.1 hDP hDu
  have hAllRows := hRows a V₀ (haU.trans (min_le_left _ _)) ha hV₀ hV₀E
    B F₀ Ω r φ hsPos hΩ hr hφ
  have hMP : Sminus ⊆ P := fun p hp =>
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hV₀.le⟩
  have hMu : UniqueDiffOn ℝ Sminus := sourceNegative_uniqueDiffOn n hn a
  have hsNeg := Model2.isDoubleNullSolution_mono hSol.1 hMP hMu
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ ha hV₀ hSol
  obtain ⟨_,hPaper⟩ := B0ChainB.paperChart_solutionAndPartialV hn ha hV₀ hSol.1
  have hSlope : ∀ p ∈ Sminus, 0 < partialV Sminus r p := by
    intro p hp
    rw [Model2.partialV_subset hMP hMu hp
      (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (hMP hp))]
    by_cases hzero : p.2 = 0
    · have hExt : p ∈ D := ⟨⟨hp.1,hp.2.1⟩,hzero.ge,hzero.le.trans hV₀.le⟩
      rw [← Model2.partialV_subset hDP hDu hExt
        (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (hDP hExt))]
      -- Use H7 at the seam, with the same uniform exterior threshold.
      have hConePos := exteriorPositivity_from_source_rows (by linarith : 0 < CE) hκ
        (b0Par_two_sub_alpha n hn).2.1 a V₀ r φ Ω hAllRows a ⟨le_rfl,ha⟩ hSmall
      exact (hConePos p hExt).2.trans_le (hConePos p hExt).1
    · have hneg : p.2 < 0 := lt_of_le_of_ne hp.2.2.2 hzero
      have hW := b0vOfV_neg (n := n) hneg
      have hChart := b0Vchart_b0vOfV (by omega : 1 ≤ n) hneg
      have hle : p.1 ≤ b0vOfV n p.2 := by
        apply (b0Vchart_le_iff (by omega : 1 ≤ n) hp.2.1 hW).mp
        rw [hChart]
        exact hp.2.2.1
      have hm : (p.1,b0vOfV n p.2) ∈ b0D a := ⟨hp.1,hle,hW⟩
      have hLower := (hMono _ hm).2.1
      rw [hPaper _ hm] at hLower
      have hPoint : toUV n (p.1,b0vOfV n p.2) = p := Prod.ext rfl hChart
      rw [hPoint] at hLower
      have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hDen : 0 < 2*(n : ℝ)*|b0VGamma n (b0vOfV n p.2)|^(2*(n : ℝ)-1) := by
        change 0 < 2*(n : ℝ)*|b0Vchart n (b0vOfV n p.2)|^(2*(n : ℝ)-1)
        rw [hChart]
        exact mul_pos (mul_pos two_pos hnR)
          (Real.rpow_pos_of_pos (abs_pos.mpr hneg.ne) _)
      exact (div_pos_iff_of_pos_right hDen).mp (half_pos one_pos |>.trans_le hLower)
  have eJet {f : ℝ × ℝ → ℝ} {k j : ℕ} (hf : ContDiffOn ℝ k f P) (hj : j ≤ k)
      {u : ℝ} (hu : u ∈ I) :
      ((partialV D)^[j] f) (u,0) = ((partialV Sminus)^[j] f) (u,0) := by
    have hp : (u,0) ∈ D := ⟨hu,le_rfl,hV₀.le⟩
    have hm : (u,0) ∈ Sminus := ⟨hu.1,hu.2,(b0Vchart_neg (n := n) hu.2).le,le_rfl⟩
    exact (Ren227.iterate_partialV_subset hDP hsPos.2.1 hSol.1.2.1 hf hj hp).trans
      (Ren227.iterate_partialV_subset hMP hsNeg.2.1 hSol.1.2.1 hf hj hm).symm
  have hlog : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) P :=
    hSol.1.2.2.1.log (fun p hp => (hSol.1.2.2.2.2.2.1 p hp).ne')
  have hJets : ∀ u ∈ I,
      Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0) ∧
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV Sminus)^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV Sminus)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV Sminus)^[j] r) (u,0)) :=
    fun _ hu => ⟨rfl,rfl,rfl,fun _ hj => eJet hSol.1.2.2.2.2.1 hj hu,
      fun _ hj => eJet hlog hj hu,fun _ hj => eJet hSol.1.2.2.2.1 hj hu⟩
  obtain ⟨θ,hθ,hθε,hDomain⟩ := sourceNegativeRectangle n hn hΛ ha hε₀
    (physicalCurveCutoff n hΛ ha (hP a ((haU.trans (min_le_right _ _)).trans (min_le_left _ _))))
  exact ⟨θ,hθ,hθε,hsPos,hsNeg,hDomain,hSlope,hAllRows,hJets⟩

/-- Graph node P66-JAC (P66-BOOTSTRAP L389–405): the source Jacobian
bounds, inverse regularity and width for each B0 solution realizing
the actual exterior limit. -/
theorem p66Jac_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ)
    (hΛ : Λ < 0) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U_E V_E CE : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧
    let q := b0c n^2
    let A := max (max CE (4/κ)) 1
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ V_E → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
       (∀ k : ℕ,
         ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
         ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
         ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
       ∀ u ∈ Ico a 0,
         r (u,b0VGamma n u) = 0 ∧
         hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
         φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
         partialV (b0P n a V₀) r (u,b0VGamma n u) /
           (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
    ∀ (B : ExteriorBackground 3 n Λ κ C_H a) (F₀ : ExteriorAuxiliaryFamily B V₀),
      localCkLimit 3 a V₀ F₀.lapse Ω →
      localCkLimit 4 a V₀ F₀.radius r →
      localCkLimit 3 a V₀ F₀.scalar φ →
      let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
      let I := Ico a (0 : ℝ)
      ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
        let u := Elem.uEps ε
        let U := |u|
        let S := Icc (vneg ε) V₀
        let γ := fun v => Ω (u,v) / derivWithin (fun v => r (u,v)) S v
        let F := fun v => ∫ t in (0 : ℝ)..v, (2*U^q/γ t)^(ε*(2-ε))
        let T := Icc (F (vneg ε)) (F V₀)
        let V := Function.invFunOn F S
        let l := fun v => Real.log (γ v)
        let κJ := 128*A^2
        u ∈ I ∧ ε < ε₀ ∧ F 0 = 0 ∧ F (vneg ε) < F V₀ ∧ F '' S = T ∧
        ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V T ∧
        LeftInvOn V F S ∧ RightInvOn V F T ∧
        MapsTo V (Icc 0 (F V₀)) (Icc 0 V₀) ∧
        κJ⁻¹*V₀ ≤ F V₀ ∧ F V₀ ≤ κJ*V₀ ∧
        ContDiffOn ℝ 4 (fun v => r (u,v)) S ∧ ContDiffOn ℝ 3 l S ∧
        ∀ w ∈ Icc 0 (F V₀),
          let J := derivWithin V T w
          κJ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ J ∧ J ≤ κJ ∧
          iteratedDerivWithin 2 V T w = ε*(2-ε)*J^2*derivWithin l S (V w) ∧
          |iteratedDerivWithin 2 V T w| ≤ 4*ε*κJ^2*A^2*U^(q+1) ∧
          iteratedDerivWithin 3 V T w = ε*(2-ε)*J^3*
            (2*(ε*(2-ε))*(derivWithin l S (V w))^2+iteratedDerivWithin 2 l S (V w)) ∧
          |iteratedDerivWithin 3 V T w| ≤ 22*ε*κJ^3*A^4*U^(2*(q+1)) :=
  P66ExtB.p66Jac_from_source_background n hn Λ hΛ C_H hCH

end CriticalCollapse.Prio11
