module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.RegionalFamily
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.ComparisonAtOrderTwo
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.FirstStripEdges

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function Filter Topology B0 B0x287 B0ChainB BnChainA BnChainB Elem FrontierBP
  Geom NCData Rrx294

set_option autoImplicit false

/-- On the selected family the exterior and Region I second jets propagate
through the second strip and into both ends of the first strip. -/
theorem COV_NEGFAM_fixed_radius_with_native (h₆ : Skel.COV_V6)
    (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let cut := fun ε w => invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let RE := fun ε w => r ε (u,K ε (cut ε w))
    let H := fun ε => RE ε S
    let R := rb (u,S/2)
    let J := Icc 0 (rb (u,V₀))
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => r ε (u,K ε 0)
    let datum := fun lam ρ => if lam < 0 then d (-lam) ρ else f ρ
    let normBound := fun e => ∃ M : ℝ, ∀ lam ∈ Ioc (-e) 0, YClass.ckNorm 3 R (datum lam) ≤ M
    let sizeAtCut := fun τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ,
      |H ε-rb (u,S)| ≤ B*ε*|u|^(c^2+2-2*η)
    let radius := fun τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ, ∀ w ∈ Icc 0 S,
      |RE ε w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η)
    let second := fun (P : ℝ → Set ℝ) τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ, ∀ ρ ∈ P ε,
      |iteratedDerivWithin 2 (d ε) (P ε) ρ - iteratedDerivWithin 2 f J ρ| ≤ B*ε
    (∀ ε ∈ Ioo 0 δ, IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε)) ∧
    (∀ ε ∈ Ioo 0 δ, RetainedCone n Λ u V₀ S ε Ωb rb φb (K ε) (Ω ε) (r ε) (φ ε)) ∧
    (∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 δ, |ρE ε-rb (u,0)| ≤ B*ε*|u|^(c^2+2-2*η)) ∧
    (∀ ε ∈ Ioo 0 δ, RetainedFirstStrip n Λ u ε (X ε) (K ε) (Ω ε) (r ε) (φ ε) rb φb) ∧
    radius δ ∧
    (∃ ζ ∈ Ioc (0:ℝ) δ, normBound ζ ∧ second (fun ε => Icc (ρE ε) (H ε)) ζ ∧
      ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 ζ,
        (∀ z ∈ Icc (ρS ε) (ρE ε), |iteratedDerivWithin 2 (d ε) (Icc (ρS ε) (ρE ε)) z -
          iteratedDerivWithin 2 f J z| ≤ B*ε) ∧
        ∀ z ∈ Icc (ρI ε) (ρS ε), z ≤ ρI ε+ε ∨ ρS ε-ε ≤ z →
          |iteratedDerivWithin 2 (d ε) (Icc (ρI ε) (ρS ε)) z - iteratedDerivWithin 2 f J z| ≤ B*ε) ∧
    (∀ τ ∈ Ioc (0:ℝ) δ, (∀ ε ∈ Ioo 0 τ, R ≤ H ε) → normBound τ) ∧
    (∀ τ ∈ Ioc (0:ℝ) δ, sizeAtCut τ → ∃ σ ∈ Ioc (0:ℝ) τ, normBound σ) ∧
    (Skel.BN_05e → Skel.P_main_noncollapsing_proposition_convergence_on_c_in →
      ∀ τ ∈ Ioc (0:ℝ) δ, radius τ →
      second (fun ε => Icc (ρI ε) (ρS ε)) τ →
      second (fun ε => Icc (ρE ε) (H ε)) τ →
      ∃ σ ∈ Ioc (0:ℝ) τ, ∃ C > (0:ℝ),
        (∀ ε ∈ Ioo 0 σ, ∀ ρ ∈ Icc 0 R, (∑ i ∈ Finset.range 3,
          |iteratedDerivWithin i (d ε) (Icc 0 R) ρ -
            iteratedDerivWithin i f (Icc 0 R) ρ|) ≤ C*ε) ∧
        ∀ e ≤ σ, ∀ ρ ∈ Icc 0 R, Tendsto (fun lam => datum lam ρ)
          (𝓝[Ioc (-e) 0] 0) (𝓝 (f ρ))) := by
  obtain ⟨η,hη,A,hA,each⟩ := COV_NEGFAM_regional_estimates_with_native h₆ Λ hΛ n hn
  obtain ⟨UB,hUB,hRestrict⟩ := NegativeCut.admissible_cone n hn Λ hΛ
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := each κ CE CI
  refine ⟨min U UB,⟨lt_min hU.1 hUB.1,(min_le_left _ _).trans_lt hU.2⟩,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb hBg c S u hu
  have haU : a ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  obtain ⟨hk,hB⟩ := hRestrict ⟨(neg_le_neg (min_le_right _ _)).trans ha.1,ha.2⟩ hu hV.1 hBg
  obtain ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,M,hM,C,hC,geo,rows,native,physical,_,_,BE,hBE,NE,hNE,ext⟩ := cones a haU V₀ hV Ωb rb φb hBg u hu
  refine ⟨δ,hδ,K,Ω,r,φ,?_⟩
  intro cut X RE H R J d f F ρI ρS ρE datum normBound sizeAtCut radius second
  have ha₁ := (neg_lt_neg hU.2).trans_le haU.1
  have hS : 0 < S := (NegativeCut.cut_chart ha₁ hV.1 hu hBg hδ).1
  have hpow : (4:ℝ)^(-(c^2+2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hk₁ : min 1 (κ/(2*CE))*(4:ℝ)^(-(c^2+2)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (by simpa using hpow)
  have hSV : S < V₀ := (min_le_left _ _).trans_lt (by
    have h := mul_le_mul_of_nonneg_right hk₁ hV.1.le
    linarith only [h,hV.1])
  have hFlat : S/2 ∈ Ioc 0 V₀ := ⟨half_pos hS,(half_lt_self hS).le.trans hSV.le⟩
  have hR := hB.2.2.2.1.2 (u,S/2) ⟨le_rfl,hu.2,hFlat.1.le,hFlat.2⟩
  have hRpos : 0 < R := hR.2.2.trans_le (hR.2.1.trans hR.1)
  have hGauge := b0GaugeFf_fromSolution_of_inputs hn hΛ hu.2 hB.1 hB.2.2.1 hV.1
  have hm := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc
    hGauge.1.continuousOn (fun v hv => (hGauge.2.1 v hv).2)
  have hL : b0VGamma n u ≤ 0 := (b0Vchart_neg (n := n) hu.2).le
  have hsI : S ∈ Icc (b0VGamma n u) V₀ := ⟨hL.trans hS.le,hSV.le⟩
  have hsGap := hm ⟨hL.trans hFlat.1.le,hFlat.2⟩ hsI (half_lt_self hS)
  have hEndGap := hm hsI ⟨hsI.1.trans hSV.le,le_rfl⟩ hSV
  change 2*R < 2*rb (u,S) at hsGap
  change 2*rb (u,S) < 2*rb (u,V₀) at hEndGap
  have hG : R < rb (u,S) := by linarith only [hsGap]
  have hJ : 0 < rb (u,V₀) := by linarith only [hRpos,hG,hEndGap]
  have hf : ContDiffOn ℝ 3 f J := by
    have hGaugeR : gaugeF u rb V₀ / 2 = rb (u,V₀) := by unfold gaugeF; ring
    simpa only [hGaugeR] using (hB.2.2.2.2.1 _ hFlat).2.2.1
  have widen {τ ε : ℝ} (hτ : τ ≤ δ) (he : ε ∈ Ioo 0 τ) : ε ∈ Ioo 0 δ := ⟨he.1,he.2.trans_le hτ⟩
  have norm_of_reach (τ : ℝ) (hτ : τ ∈ Ioc 0 δ)
      (hReach : ∀ ε ∈ Ioo 0 τ, R ≤ H ε) : normBound τ := by
    apply COV_NEGFAM_norm_of_regional hRpos (hτ.2.trans (hδ.2.trans (min_le_left _ _))) le_rfl
      hM.le H ρI ρS ρE d f _ hReach
    · intro ε he
      exact (rows ε (widen hτ.2 he)).2.2.2.2
    · intro ε he
      obtain ⟨_,h₁,h₂,h₃,h₄,hd,hz,_⟩ := geo ε (widen hτ.2 he)
      exact ⟨h₁,h₂,h₃,h₄,hd,hz⟩
  have hRadius : radius δ := ⟨BE,hBE,fun ε he w hw => ((ext ε he).1 w hw).1⟩
  refine ⟨fun ε he => (geo ε he).1,native,⟨Cd,hCd,fun ε he => (geo ε he).2.2.2.2.2.2.2.1⟩,physical,hRadius,?_,norm_of_reach,?_,?_⟩
  · let D := BE*|u|^(c^2+2-2*η)
    have hD : 0 < D := mul_pos hBE (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
    let margin := min (rb (u,S)-R) (rb (u,V₀)-rb (u,S))
    have hMargin : 0 < margin := lt_min (sub_pos.mpr hG) (by linarith only [hEndGap])
    let ζ := min δ (margin/D)
    have hζ : ζ ∈ Ioc 0 δ := ⟨lt_min hδ.1 (div_pos hMargin hD),min_le_left _ _⟩
    have ends (ε : ℝ) (he : ε ∈ Ioo 0 ζ) : R ≤ H ε ∧ H ε ≤ rb (u,V₀) := by
      have herr := abs_le.mp (((ext ε (widen hζ.2 he)).1 S ⟨hS.le,le_rfl⟩).1)
      change -(BE*ε*|u|^(c^2+2-2*η)) ≤ H ε-rb (u,S) ∧ _ at herr
      have hlim := (lt_div_iff₀ hD).mp (he.2.trans_le (min_le_right δ (margin/D)))
      dsimp only [D] at hlim
      have h₁ := hlim.trans_le (min_le_left _ _)
      have h₂ := hlim.trans_le (min_le_right _ _)
      constructor <;> linarith only [herr.1,herr.2,h₁,h₂]
    let N := YClass.ckNorm 3 (rb (u,V₀)) f
    have hN : 0 ≤ N := YClass.ckNorm_nonneg
    let E := NE+N+N*D
    have hE : 0 < E := by dsimp only [E]; positivity
    have outer : ∀ ε ∈ Ioo 0 ζ, ∀ ρ ∈ Icc (ρE ε) (H ε),
        |iteratedDerivWithin 2 (d ε) (Icc (ρE ε) (H ε)) ρ - iteratedDerivWithin 2 f J ρ| ≤ E*ε := by
      intro ε he ρ hρ
      have he' := widen hζ.2 he
      obtain ⟨w,hw,hwρ⟩ := (ext ε he').2 hρ
      obtain ⟨hRad,hJet⟩ := (ext ε he').1 w hw
      change RE ε w = ρ at hwρ
      change |RE ε w-rb (u,w)| ≤ _ at hRad
      change |iteratedDerivWithin 2 (d ε) (Icc (ρE ε) (H ε)) (RE ε w) -
          (1-ε)*iteratedDerivWithin 2 f J (rb (u,w))| ≤ NE*ε at hJet
      rw [hwρ] at hRad hJet
      have hwI : w ∈ Icc (b0VGamma n u) V₀ := ⟨hL.trans hw.1,hw.2.trans hSV.le⟩
      have hzero := (hB.1.2.2 u ⟨le_rfl,hu.2⟩).1
      have pos := hm.monotoneOn (left_mem_Icc.mpr (hL.trans hV.1.le)) hwI hwI.1
      have upper := hm.monotoneOn hwI (right_mem_Icc.mpr (hL.trans hV.1.le)) hwI.2
      change 2*rb (u,b0VGamma n u) ≤ 2*rb (u,w) at pos
      change 2*rb (u,w) ≤ 2*rb (u,V₀) at upper
      have hwb : rb (u,w) ∈ J := ⟨by linarith only [pos,hzero],by linarith only [upper]⟩
      obtain ⟨_,h₀,h₁,h₂,_,_⟩ := geo ε he'
      have hρJ : ρ ∈ J := ⟨(h₀.trans (h₁.trans h₂)).le.trans hρ.1,hρ.2.trans (ends ε he).2⟩
      let jet := iteratedDerivWithin 2 f J
      have hdiff := hf.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) (uniqueDiffOn_Icc hJ)
      have lip := (convex_Icc 0 (rb (u,V₀))).norm_image_sub_le_of_norm_derivWithin_le hdiff
        (fun v hv => by simpa only [← iteratedDerivWithin_succ,Real.norm_eq_abs] using
          (YClass.abs_le_ckNorm (k := 3) hf (le_refl 3) hv)) hwb hρJ
      change ‖jet ρ-jet (rb (u,w))‖ ≤ N*‖ρ-rb (u,w)‖ at lip
      rw [Real.norm_eq_abs,Real.norm_eq_abs] at lip
      have hlip := lip.trans (mul_le_mul_of_nonneg_left hRad hN)
      have hscalar := YClass.abs_le_ckNorm (k := 3) hf (show 2 ≤ 3 by decide) hwb
      change |jet (rb (u,w))| ≤ N at hscalar
      have hscale := mul_le_mul_of_nonneg_left hscalar he.1.le
      have habs : |ε*jet (rb (u,w))| ≤ ε*N := by rwa [abs_mul,abs_of_pos he.1]
      change |_ - (1-ε)*jet (rb (u,w))| ≤ _ at hJet
      change |_ - jet ρ| ≤ _
      dsimp only [E,D]
      rw [abs_le] at hJet hlip habs ⊢
      constructor <;> linarith only [hJet.1,hJet.2,hlip.1,hlip.2,habs.1,habs.2]
    refine ⟨ζ,hζ,norm_of_reach ζ hζ (fun ε he => (ends ε he).1),⟨E,hE,outer⟩,
      C+E+(M+N)*(M+1),add_pos_of_pos_of_nonneg (add_pos hC hE)
        (mul_nonneg (add_nonneg hM.le hN) (by positivity)),?_⟩
    intro ε he
    have he' := widen hζ.2 he
    obtain ⟨_,h₀,h₁,h₂,h₃,hd,_⟩ := geo ε he'
    obtain ⟨_,inner,inside,width,sizes⟩ := rows ε he'
    apply COV_NEGFAM_first_strip_edges h₀ h₁ h₂ h₃
      (inside (right_mem_Icc.mpr (h₀.trans (h₁.trans h₂)).le)).2 he.1.le hM.le hC.le hE.le hd hf width
    · intro P hP z hz
      rcases List.mem_cons.mp hP with rfl | hP
      · exact sizes _ (by simp) 3 (by decide) z hz
      · obtain rfl := List.mem_singleton.mp hP
        exact sizes _ (by simp) 3 (by decide) z hz
    · exact inner.2 2 le_rfl _ (right_mem_Icc.mpr h₀.le)
    · exact outer ε he _ (left_mem_Icc.mpr h₃.le)
  · rintro τ hτ ⟨B,hB',error⟩
    let D := B*|u|^(c^2+2-2*η)
    have hD : 0 < D := mul_pos hB' (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
    let σ := min τ ((rb (u,S)-R)/D)
    have hσ : σ ∈ Ioc 0 τ := ⟨lt_min hτ.1 (div_pos (sub_pos.mpr hG) hD),min_le_left _ _⟩
    refine ⟨σ,hσ,norm_of_reach σ ⟨hσ.1,hσ.2.trans hτ.2⟩ ?_⟩
    intro ε he
    have hlim := (lt_div_iff₀ hD).mp (he.2.trans_le (min_le_right _ _))
    have herr := (abs_le.mp (error ε ⟨he.1,he.2.trans_le hσ.2⟩)).1
    dsimp only [D] at hlim
    linarith only [hlim,herr]
  rintro hGlue hCin τ hτ ⟨B,hB',error⟩ ⟨C₁,hC₁,first⟩ ⟨C₃,hC₃,outer⟩
  let D := B*|u|^(c^2+2-2*η)
  have hD : 0 < D := mul_pos hB' (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
  let σ := min τ ((rb (u,V₀)-rb (u,S))/D)
  have hσ : σ ∈ Ioc 0 τ := ⟨lt_min hτ.1 (div_pos (by linarith only [hEndGap]) hD),min_le_left _ _⟩
  have heτ {ε : ℝ} (he : ε ∈ Ioo 0 σ) : ε ∈ Ioo 0 τ := ⟨he.1,he.2.trans_le hσ.2⟩
  have heδ {ε : ℝ} (he : ε ∈ Ioo 0 σ) := widen hτ.2 (heτ he)
  let N₁ := (1+rb (u,V₀))^2*(C+C₁)
  let N₂ := N₁+(M+YClass.ckNorm 3 (rb (u,V₀)) f)*M
  let N₃ := (1+rb (u,V₀))^2*(N₂+C₃)
  have hN₁ : 0 < N₁ := by dsimp [N₁]; positivity
  have hN₂ : 0 < N₂ := add_pos_of_pos_of_nonneg hN₁
    (mul_nonneg (add_nonneg hM.le YClass.ckNorm_nonneg) hM.le)
  have hN₃ : 0 < N₃ := by dsimp only [N₃]; positivity
  let cmp := fun (P : Set ℝ) (N ε : ℝ) => P ⊆ J ∧ ∀ z ∈ P, ∀ i ≤ 2,
    |iteratedDerivWithin i (d ε) P z - iteratedDerivWithin i f J z| ≤ N*ε
  have allCmp (ε : ℝ) (he : ε ∈ Ioo 0 σ) :
      cmp (Icc (ρI ε) (ρS ε)) N₁ ε ∧ cmp (Icc (ρS ε) (ρE ε)) N₂ ε ∧
      cmp (Icc (ρE ε) (H ε)) N₃ ε := by
    obtain ⟨_,h₀,h₁,h₂,h₃,hd,_⟩ := geo ε (heδ he)
    obtain ⟨_,hInner,hInside,hWidth,hSize⟩ := rows ε (heδ he)
    have hlim := (lt_div_iff₀ hD).mp (he.2.trans_le (min_le_right _ _))
    have herr := (abs_le.mp (error ε (heτ he) S ⟨hS.le,le_rfl⟩)).2
    change H ε-rb (u,S) ≤ B*ε*|u|^(c^2+2-2*η) at herr
    dsimp only [D] at hlim
    have hHJ : H ε ≤ rb (u,V₀) := by linarith only [hlim,herr]
    have hEJ := (hInside (right_mem_Icc.mpr (h₀.trans (h₁.trans h₂)).le)).2
    have h₁' := COV_NEGFAM_comparison_of_second (d := d ε) (f := f) (le_refl 0)
      h₀ h₁ (h₂.trans h₃).le (h₂.le.trans hEJ) hd hf hC.le hC₁.le he.1.le
      (fun i hi => hInner.2 i (by omega) _ (right_mem_Icc.mpr h₀.le)) (first ε (heτ he))
    have h₂' := COV_NEGFAM_second_strip_comparison h₀.le h₁ h₂ h₃.le hEJ hM.le hd hf hWidth
      (hSize _ (by simp)) (fun i hi => h₁' i hi _ (right_mem_Icc.mpr h₁.le))
    have h₃' := COV_NEGFAM_comparison_of_second (h₀.trans h₁).le h₂ h₃ le_rfl hHJ
      hd hf hN₂.le hC₃.le he.1.le
      (fun i hi => h₂' _ (right_mem_Icc.mpr h₂.le) i (by omega)) (outer ε (heτ he))
    exact ⟨⟨Icc_subset_Icc h₀.le (h₂.le.trans hEJ),fun z hz i hi => h₁' i hi z hz⟩,
      ⟨Icc_subset_Icc (h₀.trans h₁).le hEJ,h₂'⟩,
      ⟨Icc_subset_Icc (h₀.trans (h₁.trans h₂)).le hHJ,fun z hz i hi => h₃' i hi z hz⟩⟩
  have hCE := NegativeCut.exterior_constant ha.2 hV.1 hBg
  subst κ
  obtain ⟨ζ,hζ,N,hN,rate,join⟩ := COV_NEGFAM_zero_join_of_regional hGlue hCin n hn Λ hΛ
    η hη CE hCE u ⟨ha₁.trans hu.1,hu.2⟩ V₀ hV.1 Ωb rb φb K r φ σ
    ⟨hσ.1,hσ.2.trans (hτ.2.trans hδ.2)⟩ ⟨hS,hSV⟩ hRpos hG (hf.of_le (by norm_num))
    (fun ε he => by obtain ⟨_,h₀,h₁,h₂,h₃,hd,_⟩ := geo ε (heδ he); exact ⟨h₀,h₁,h₂,h₃,hd⟩)
    ⟨C,hC,fun ε he => ⟨(rows ε (heδ he)).2.1.1,fun z hz i hi => (rows ε (heδ he)).2.1.2 i hi z hz⟩⟩
    ⟨N₁,hN₁,fun ε he => (allCmp ε he).1⟩ ⟨N₂,hN₂,fun ε he => (allCmp ε he).2.1⟩
    ⟨N₃,hN₃,fun ε he => (allCmp ε he).2.2⟩ ⟨B,hB',fun ε he => error ε (heτ he)⟩
  exact ⟨ζ,⟨hζ.1,hζ.2.trans hσ.2⟩,N,hN,rate,join⟩

theorem COV_NEGFAM_fixed_radius_realized (h₆ : Skel.COV_V6)
    (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let cut := fun ε w => invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let RE := fun ε w => r ε (u,K ε (cut ε w))
    let H := fun ε => RE ε S
    let R := rb (u,S/2)
    let J := Icc 0 (rb (u,V₀))
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => r ε (u,K ε 0)
    let datum := fun lam ρ => if lam < 0 then d (-lam) ρ else f ρ
    let normBound := fun e => ∃ M : ℝ, ∀ lam ∈ Ioc (-e) 0, YClass.ckNorm 3 R (datum lam) ≤ M
    let sizeAtCut := fun τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ,
      |H ε-rb (u,S)| ≤ B*ε*|u|^(c^2+2-2*η)
    let radius := fun τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ, ∀ w ∈ Icc 0 S,
      |RE ε w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η)
    let second := fun (P : ℝ → Set ℝ) τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ, ∀ ρ ∈ P ε,
      |iteratedDerivWithin 2 (d ε) (P ε) ρ - iteratedDerivWithin 2 f J ρ| ≤ B*ε
    (∀ ε ∈ Ioo 0 δ, IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε)) ∧
    (∀ ε ∈ Ioo 0 δ, RetainedFirstStrip n Λ u ε (X ε) (K ε) (Ω ε) (r ε) (φ ε) rb φb) ∧
    radius δ ∧
    (∃ ζ ∈ Ioc (0:ℝ) δ, normBound ζ ∧ second (fun ε => Icc (ρE ε) (H ε)) ζ ∧
      ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 ζ,
        (∀ z ∈ Icc (ρS ε) (ρE ε), |iteratedDerivWithin 2 (d ε) (Icc (ρS ε) (ρE ε)) z -
          iteratedDerivWithin 2 f J z| ≤ B*ε) ∧
        ∀ z ∈ Icc (ρI ε) (ρS ε), z ≤ ρI ε+ε ∨ ρS ε-ε ≤ z →
          |iteratedDerivWithin 2 (d ε) (Icc (ρI ε) (ρS ε)) z - iteratedDerivWithin 2 f J z| ≤ B*ε) ∧
    (∀ τ ∈ Ioc (0:ℝ) δ, (∀ ε ∈ Ioo 0 τ, R ≤ H ε) → normBound τ) ∧
    (∀ τ ∈ Ioc (0:ℝ) δ, sizeAtCut τ → ∃ σ ∈ Ioc (0:ℝ) τ, normBound σ) ∧
    (Skel.BN_05e → Skel.P_main_noncollapsing_proposition_convergence_on_c_in →
      ∀ τ ∈ Ioc (0:ℝ) δ, radius τ →
      second (fun ε => Icc (ρI ε) (ρS ε)) τ →
      second (fun ε => Icc (ρE ε) (H ε)) τ →
      ∃ σ ∈ Ioc (0:ℝ) τ, ∃ C > (0:ℝ),
        (∀ ε ∈ Ioo 0 σ, ∀ ρ ∈ Icc 0 R, (∑ i ∈ Finset.range 3,
          |iteratedDerivWithin i (d ε) (Icc 0 R) ρ -
            iteratedDerivWithin i f (Icc 0 R) ρ|) ≤ C*ε) ∧
        ∀ e ≤ σ, ∀ ρ ∈ Icc 0 R, Tendsto (fun lam => datum lam ρ)
          (𝓝[Ioc (-e) 0] 0) (𝓝 (f ρ))) := by
  obtain ⟨η,hη,A,hA,each⟩ := COV_NEGFAM_fixed_radius_with_native h₆ Λ hΛ n hn
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := each κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg c S u hu
  obtain ⟨δ,hδ,K,Ω,r,φ,sol,_,_,rest⟩ := cones a ha V₀ hV Ωb rb φb bg u hu
  exact ⟨δ,hδ,K,Ω,r,φ,sol,rest⟩

/-- Fixed-radius and strip estimates with the geometric witnesses projected out. -/
theorem COV_NEGFAM_fixed_radius_strip_edges (h₆ : Skel.COV_V6)
    (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let cut := fun ε w => invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let RE := fun ε w => r ε (u,K ε (cut ε w))
    let H := fun ε => RE ε S
    let R := rb (u,S/2)
    let J := Icc 0 (rb (u,V₀))
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => r ε (u,K ε 0)
    let datum := fun lam ρ => if lam < 0 then d (-lam) ρ else f ρ
    let normBound := fun e => ∃ M : ℝ, ∀ lam ∈ Ioc (-e) 0, YClass.ckNorm 3 R (datum lam) ≤ M
    let sizeAtCut := fun τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ,
      |H ε-rb (u,S)| ≤ B*ε*|u|^(c^2+2-2*η)
    let radius := fun τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ, ∀ w ∈ Icc 0 S,
      |RE ε w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η)
    let second := fun (P : ℝ → Set ℝ) τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ, ∀ ρ ∈ P ε,
      |iteratedDerivWithin 2 (d ε) (P ε) ρ - iteratedDerivWithin 2 f J ρ| ≤ B*ε
    (∀ ε ∈ Ioo 0 δ, IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε)) ∧
    radius δ ∧
    (∃ ζ ∈ Ioc (0:ℝ) δ, normBound ζ ∧ second (fun ε => Icc (ρE ε) (H ε)) ζ ∧
      ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 ζ,
        (∀ z ∈ Icc (ρS ε) (ρE ε), |iteratedDerivWithin 2 (d ε) (Icc (ρS ε) (ρE ε)) z -
          iteratedDerivWithin 2 f J z| ≤ B*ε) ∧
        ∀ z ∈ Icc (ρI ε) (ρS ε), z ≤ ρI ε+ε ∨ ρS ε-ε ≤ z →
          |iteratedDerivWithin 2 (d ε) (Icc (ρI ε) (ρS ε)) z - iteratedDerivWithin 2 f J z| ≤ B*ε) ∧
    (∀ τ ∈ Ioc (0:ℝ) δ, (∀ ε ∈ Ioo 0 τ, R ≤ H ε) → normBound τ) ∧
    (∀ τ ∈ Ioc (0:ℝ) δ, sizeAtCut τ → ∃ σ ∈ Ioc (0:ℝ) τ, normBound σ) ∧
    (Skel.BN_05e → Skel.P_main_noncollapsing_proposition_convergence_on_c_in →
      ∀ τ ∈ Ioc (0:ℝ) δ, radius τ →
      second (fun ε => Icc (ρI ε) (ρS ε)) τ →
      second (fun ε => Icc (ρE ε) (H ε)) τ →
      ∃ σ ∈ Ioc (0:ℝ) τ, ∃ C > (0:ℝ),
        (∀ ε ∈ Ioo 0 σ, ∀ ρ ∈ Icc 0 R, (∑ i ∈ Finset.range 3,
          |iteratedDerivWithin i (d ε) (Icc 0 R) ρ -
            iteratedDerivWithin i f (Icc 0 R) ρ|) ≤ C*ε) ∧
        ∀ e ≤ σ, ∀ ρ ∈ Icc 0 R, Tendsto (fun lam => datum lam ρ)
          (𝓝[Ioc (-e) 0] 0) (𝓝 (f ρ))) := by
  obtain ⟨η,hη,A,hA,each⟩ := COV_NEGFAM_fixed_radius_realized h₆ Λ hΛ n hn
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,H⟩ := each κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg c S u hu
  obtain ⟨δ,hδ,K,Ω,r,φ,sol,_,remaining⟩ := H a ha V₀ hV Ωb rb φb bg u hu
  exact ⟨δ,hδ,K,Ω,r,φ,sol,remaining⟩

/-- On the selected family, the full exterior radius comparison yields fixed
reach, a uniform C³ bound and the equal-radius exterior comparison. -/
theorem COV_NEGFAM_fixed_radius_exterior (h₆ : Skel.COV_V6)
    (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let cut := fun ε w => invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let RE := fun ε w => r ε (u,K ε (cut ε w))
    let H := fun ε => RE ε S
    let R := rb (u,S/2)
    let J := Icc 0 (rb (u,V₀))
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => r ε (u,K ε 0)
    let datum := fun lam ρ => if lam < 0 then d (-lam) ρ else f ρ
    let normBound := fun e => ∃ M : ℝ, ∀ lam ∈ Ioc (-e) 0, YClass.ckNorm 3 R (datum lam) ≤ M
    let sizeAtCut := fun τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ,
      |H ε-rb (u,S)| ≤ B*ε*|u|^(c^2+2-2*η)
    let radius := fun τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ, ∀ w ∈ Icc 0 S,
      |RE ε w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η)
    let second := fun (P : ℝ → Set ℝ) τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ, ∀ ρ ∈ P ε,
      |iteratedDerivWithin 2 (d ε) (P ε) ρ - iteratedDerivWithin 2 f J ρ| ≤ B*ε
    (∀ ε ∈ Ioo 0 δ, IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε)) ∧
    radius δ ∧
    (∃ ζ ∈ Ioc (0:ℝ) δ, normBound ζ ∧ second (fun ε => Icc (ρE ε) (H ε)) ζ) ∧
    (∀ τ ∈ Ioc (0:ℝ) δ, (∀ ε ∈ Ioo 0 τ, R ≤ H ε) → normBound τ) ∧
    (∀ τ ∈ Ioc (0:ℝ) δ, sizeAtCut τ → ∃ σ ∈ Ioc (0:ℝ) τ, normBound σ) ∧
    (Skel.BN_05e → Skel.P_main_noncollapsing_proposition_convergence_on_c_in →
      ∀ τ ∈ Ioc (0:ℝ) δ, radius τ →
      second (fun ε => Icc (ρI ε) (ρS ε)) τ →
      second (fun ε => Icc (ρE ε) (H ε)) τ →
      ∃ σ ∈ Ioc (0:ℝ) τ, ∃ C > (0:ℝ),
        (∀ ε ∈ Ioo 0 σ, ∀ ρ ∈ Icc 0 R, (∑ i ∈ Finset.range 3,
          |iteratedDerivWithin i (d ε) (Icc 0 R) ρ -
            iteratedDerivWithin i f (Icc 0 R) ρ|) ≤ C*ε) ∧
        ∀ e ≤ σ, ∀ ρ ∈ Icc 0 R, Tendsto (fun lam => datum lam ρ)
          (𝓝[Ioc (-e) 0] 0) (𝓝 (f ρ))) := by
  obtain ⟨η,hη,A,hA,H⟩ := COV_NEGFAM_fixed_radius_strip_edges h₆ Λ hΛ n hn
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := H κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg c S u hu
  obtain ⟨δ,hδ,K,Ω,r,φ,sol,rad,⟨ζ,hζ,bound,outer,_⟩,rest⟩ := cones a ha V₀ hV Ωb rb φb bg u hu
  exact ⟨δ,hδ,K,Ω,r,φ,sol,rad,⟨ζ,hζ,bound,outer⟩,rest⟩

/-- At the original cut all regional sizes are supplied. The endpoint radius
error gives the fixed C³ norm. For the zero join the only scalar comparisons
required upstream are order two on the first strip and the exterior. -/
theorem COV_NEGFAM_fixed_radius_estimates (h₆ : Skel.COV_V6) (hGlue : Skel.BN_05e)
    (hCin : Skel.P_main_noncollapsing_proposition_convergence_on_c_in)
    (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let cut := fun ε w => invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let RE := fun ε w => r ε (u,K ε (cut ε w))
    let H := fun ε => RE ε S
    let R := rb (u,S/2)
    let J := Icc 0 (rb (u,V₀))
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => r ε (u,K ε 0)
    let datum := fun lam ρ => if lam < 0 then d (-lam) ρ else f ρ
    let normBound := fun e => ∃ M : ℝ, ∀ lam ∈ Ioc (-e) 0, YClass.ckNorm 3 R (datum lam) ≤ M
    let sizeAtCut := fun τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ,
      |H ε-rb (u,S)| ≤ B*ε*|u|^(c^2+2-2*η)
    let radius := fun τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ, ∀ w ∈ Icc 0 S,
      |RE ε w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η)
    let second := fun (P : ℝ → Set ℝ) τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ, ∀ ρ ∈ P ε,
      |iteratedDerivWithin 2 (d ε) (P ε) ρ - iteratedDerivWithin 2 f J ρ| ≤ B*ε
    (∀ ε ∈ Ioo 0 δ, IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε)) ∧
    (A ≤ CE → radius δ) ∧
    (∀ τ ∈ Ioc (0:ℝ) δ, (∀ ε ∈ Ioo 0 τ, R ≤ H ε) → normBound τ) ∧
    (∀ τ ∈ Ioc (0:ℝ) δ, sizeAtCut τ → ∃ σ ∈ Ioc (0:ℝ) τ, normBound σ) ∧
    (∀ τ ∈ Ioc (0:ℝ) δ, radius τ →
      second (fun ε => Icc (ρI ε) (ρS ε)) τ →
      second (fun ε => Icc (ρE ε) (H ε)) τ →
      ∃ σ ∈ Ioc (0:ℝ) τ, ∃ C > (0:ℝ),
        (∀ ε ∈ Ioo 0 σ, ∀ ρ ∈ Icc 0 R, (∑ i ∈ Finset.range 3,
          |iteratedDerivWithin i (d ε) (Icc 0 R) ρ -
            iteratedDerivWithin i f (Icc 0 R) ρ|) ≤ C*ε) ∧
        ∀ e ≤ σ, ∀ ρ ∈ Icc 0 R, Tendsto (fun lam => datum lam ρ)
          (𝓝[Ioc (-e) 0] 0) (𝓝 (f ρ))) := by
  obtain ⟨η,hη,A,hA,H⟩ := COV_NEGFAM_fixed_radius_exterior h₆ Λ hΛ n hn
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := H κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg c S u hu
  obtain ⟨δ,hδ,K,Ω,r,φ,sol,rad,_,reach,atCut,join⟩ := cones a ha V₀ hV Ωb rb φb bg u hu
  exact ⟨δ,hδ,K,Ω,r,φ,sol,fun _ => rad,reach,atCut,join hGlue hCin⟩

/-- A single family on the original cut has the uniform fixed-radius C³
norm for every smaller threshold. The quantitative zero join on that
same family now needs only the first-strip second derivative estimate. -/
theorem COV_NEGFAM_fixed_radius_and_zero_join (h₆ : Skel.COV_V6)
    (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let cut := fun ε w => invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let RE := fun ε w => r ε (u,K ε (cut ε w))
    let R := rb (u,S/2)
    let J := Icc 0 (rb (u,V₀))
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let datum := fun lam ρ => if lam < 0 then d (-lam) ρ else f ρ
    let normBound := fun e => ∃ M : ℝ, ∀ lam ∈ Ioc (-e) 0, YClass.ckNorm 3 R (datum lam) ≤ M
    let second := fun (P : ℝ → Set ℝ) τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ, ∀ ρ ∈ P ε,
      |iteratedDerivWithin 2 (d ε) (P ε) ρ - iteratedDerivWithin 2 f J ρ| ≤ B*ε
    (∀ ε ∈ Ioo 0 δ, IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε)) ∧
    (∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 δ, ∀ w ∈ Icc 0 S,
      |RE ε w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η)) ∧
    ∃ ζ ∈ Ioc (0:ℝ) δ,
      (∀ ε₁ ε₂ ε₃ εStar εMG εF : ℝ, ∀ extra : List ℝ,
        normBound (BnChainC.familyThreshold ε₁ ε₂ ε₃ εStar εMG εF (ζ :: extra))) ∧
      (Skel.BN_05e → Skel.P_main_noncollapsing_proposition_convergence_on_c_in →
      ∀ τ ∈ Ioc (0:ℝ) ζ, second (fun ε => Icc (ρI ε) (ρS ε)) τ →
      ∃ σ ∈ Ioc (0:ℝ) τ, ∃ C > (0:ℝ),
        (∀ ε ∈ Ioo 0 σ, ∀ ρ ∈ Icc 0 R, (∑ i ∈ Finset.range 3,
          |iteratedDerivWithin i (d ε) (Icc 0 R) ρ -
            iteratedDerivWithin i f (Icc 0 R) ρ|) ≤ C*ε) ∧
        ∀ e ≤ σ, ∀ ρ ∈ Icc 0 R, Tendsto (fun lam => datum lam ρ)
          (𝓝[Ioc (-e) 0] 0) (𝓝 (f ρ))) := by
  obtain ⟨η,hη,A,hA,H⟩ := COV_NEGFAM_fixed_radius_exterior h₆ Λ hΛ n hn
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := H κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg c S u hu
  obtain ⟨δ,hδ,K,Ω,r,φ,sol,⟨B,hB,radius⟩,⟨ζ,hζ,⟨M,norm⟩,E,hE,outer⟩,_,_,join⟩ :=
    cones a ha V₀ hV Ωb rb φb bg u hu
  refine ⟨δ,hδ,K,Ω,r,φ,sol,⟨B,hB,radius⟩,ζ,hζ,?_,?_⟩
  · intro ε₁ ε₂ ε₃ εStar εMG εF extra
    have he : BnChainC.familyThreshold ε₁ ε₂ ε₃ εStar εMG εF (ζ :: extra) ≤ ζ := min_le_left _ _
    exact ⟨M,fun lam hlam => norm lam ⟨(neg_le_neg he).trans_lt hlam.1,hlam.2⟩⟩
  · intro hGlue hCin τ hτ first
    have hτδ := hτ.2.trans hζ.2
    exact join hGlue hCin τ ⟨hτ.1,hτδ⟩
      ⟨B,hB,fun ε he => radius ε ⟨he.1,he.2.trans_le hτδ⟩⟩ first
      ⟨E,hE,fun ε he => outer ε ⟨he.1,he.2.trans_le hτ.2⟩⟩

/-- The comparisons at the two first-strip seams extend over radial distances ε.
Only the open interval between these neighborhoods needs a transport estimate. -/
theorem COV_NEGFAM_zero_join_of_first_strip_interior (h₆ : Skel.COV_V6)
    (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let cut := fun ε w => invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let RE := fun ε w => r ε (u,K ε (cut ε w))
    let R := rb (u,S/2)
    let J := Icc 0 (rb (u,V₀))
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => r ε (u,F ε (vCurveEps c Λ ε u))
    let ρS := fun ε => r ε (u,K ε (epsilonVSeam n c Λ ε))
    let datum := fun lam ρ => if lam < 0 then d (-lam) ρ else f ρ
    let normBound := fun e => ∃ M : ℝ, ∀ lam ∈ Ioc (-e) 0, YClass.ckNorm 3 R (datum lam) ≤ M
    let interiorEstimate := fun τ => ∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 τ,
      ∀ ρ ∈ Ioo (ρI ε+ε) (ρS ε-ε),
        |iteratedDerivWithin 2 (d ε) (Icc (ρI ε) (ρS ε)) ρ - iteratedDerivWithin 2 f J ρ| ≤ B*ε
    (∀ ε ∈ Ioo 0 δ, IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε)) ∧
    (∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 δ, ∀ w ∈ Icc 0 S,
      |RE ε w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η)) ∧
    ∃ ζ ∈ Ioc (0:ℝ) δ,
      (∀ ε₁ ε₂ ε₃ εStar εMG εF : ℝ, ∀ extra : List ℝ,
        normBound (BnChainC.familyThreshold ε₁ ε₂ ε₃ εStar εMG εF (ζ :: extra))) ∧
      (Skel.BN_05e → Skel.P_main_noncollapsing_proposition_convergence_on_c_in →
      ∀ τ ∈ Ioc (0:ℝ) ζ, interiorEstimate τ →
      ∃ σ ∈ Ioc (0:ℝ) τ, ∃ C > (0:ℝ),
        (∀ ε ∈ Ioo 0 σ, ∀ ρ ∈ Icc 0 R, (∑ i ∈ Finset.range 3,
          |iteratedDerivWithin i (d ε) (Icc 0 R) ρ -
            iteratedDerivWithin i f (Icc 0 R) ρ|) ≤ C*ε) ∧
        ∀ e ≤ σ, ∀ ρ ∈ Icc 0 R, Tendsto (fun lam => datum lam ρ)
          (𝓝[Ioc (-e) 0] 0) (𝓝 (f ρ))) := by
  obtain ⟨η,hη,A,hA,H⟩ := COV_NEGFAM_fixed_radius_strip_edges h₆ Λ hΛ n hn
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := H κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg c S u hu
  obtain ⟨δ,hδ,K,Ω,r,φ,sol,⟨B,hB,radius⟩,⟨ζ,hζ,⟨M,norm⟩,⟨E,hE,outer⟩,D,hD,edges⟩,_,_,join⟩ :=
    cones a ha V₀ hV Ωb rb φb bg u hu
  refine ⟨δ,hδ,K,Ω,r,φ,sol,⟨B,hB,radius⟩,ζ,hζ,?_,?_⟩
  · intro ε₁ ε₂ ε₃ εStar εMG εF extra
    have he : BnChainC.familyThreshold ε₁ ε₂ ε₃ εStar εMG εF (ζ :: extra) ≤ ζ := min_le_left _ _
    exact ⟨M,fun lam hlam => norm lam ⟨(neg_le_neg he).trans_lt hlam.1,hlam.2⟩⟩
  · rintro hGlue hCin τ hτ ⟨F,hF,core⟩
    have hτδ := hτ.2.trans hζ.2
    apply join hGlue hCin τ ⟨hτ.1,hτδ⟩
      ⟨B,hB,fun ε he => radius ε ⟨he.1,he.2.trans_le hτδ⟩⟩ _
      ⟨E,hE,fun ε he => outer ε ⟨he.1,he.2.trans_le hτ.2⟩⟩
    refine ⟨max D F,hD.trans_le (le_max_left _ _),?_⟩
    intro ε he ρ hρ
    let v := vCurveEps c Λ ε u
    let left := r ε (u,if v ≤ uEps ε then v else K ε (b0Vchart n v))
    let right := r ε (u,K ε (epsilonVSeam n c Λ ε))
    by_cases h : ρ ≤ left+ε ∨ right-ε ≤ ρ
    · exact ((edges ε ⟨he.1,he.2.trans_le hτ.2⟩).2 ρ hρ h).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) he.1.le)
    · push Not at h
      exact (core ε he ρ h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.1.le)

end CriticalCollapse.Cond
