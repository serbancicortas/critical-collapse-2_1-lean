module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.ZeroJoin
import CriticalCollapse.Proofs.BnChainD.CommonRadius

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function Filter Topology B0 B0x287 B0ChainB BnChainA BnChainB BnChainC Elem FrontierBP Geom

set_option autoImplicit false

/-- On one family at the covering threshold, the C³ norm is uniformly bounded
and the C² norm of the difference tends to zero at the background member.
The same choices give the two endpoint errors and the full-triangle developments. -/
theorem COV_NEGFAM_at_zero (h₆ : Skel.COV_V6) (hGlue : Skel.BN_05e)
    (hCin : Skel.P_main_noncollapsing_proposition_convergence_on_c_in)
    (hBN : Skel.BN_THM) (h_P64 : Skel.P_region_ii_epsilon_part_1_proposition) :
  ∀ (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n),
  ∃ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC (b0c n)) / 4)),
  ∀ κ CE CI : ℝ,
  ∃ U ∈ Ioo (0 : ℝ) 1, ∃ W > 0,
  ∀ uIn₀ ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) W,
  ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
  IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg →
  let q := b0c n ^ 2
  let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
  let VSharp := min (κ₁ * V₀ / 2) V₀
  let VFlat := VSharp / 2
  ∀ u₁ ∈ Ioo uIn₀ 0,
  let R := rbg (u₁, VFlat)
  let T := bnTildeV n u₁ V₀ Ωbg rbg
  let cut := fun ε w => Function.invFunOn (T ε) (Icc 0 V₀) w
  ∃ Cd > 0, ∃ εMG > 0, ∃ εStar ∈ Ioc 0 (min 1 (eps1 u₁)),
  ∃ extra : List ℝ, (∀ a ∈ extra, 0 < a) ∧
  ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
  let X := fun ε => K ε (cut ε VSharp)
  let Cc := Cd * |u₁|^(-η)
  let hc := b0Par_c_sq_mem n hn
  let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) (hc.2 hc.1).1 (hc.2 hc.1).2
  let e := familyThreshold (eps1 u₁) (κ * VSharp * |u₁|^(2 * η) / (16 * Cd))
    (κ * VFlat * |u₁|^η / (8 * Cc)) εStar εMG (1 / Real.logb 2 (1 / UF)) extra
  let d := fun ε => coneDatum u₁ u₁ (X ε) (r ε) (φ ε)
  let φ₀ := initialScalar n u₁ V₀ rbg φbg
  let φMinus := fun lam ρ => if lam < 0 then d (-lam) ρ else φ₀ ρ
  0 < e ∧
  (∀ ε ∈ Ioo 0 εStar, RetainedCone n Λ u₁ V₀ VSharp ε Ωbg rbg φbg
    (K ε) (Ω ε) (r ε) (φ ε)) ∧
  (∃ μ > (0:ℝ), ∀ ε ∈ Ioo 0 εStar, R + μ ≤ r ε (u₁,X ε)) ∧
  (∀ ε ∈ Ioo 0 εStar,
    u₁ < uEps ε ∧ uEps ε < K ε 0 ∧ K ε 0 < X ε ∧
    IsDoubleNullSolution 3 Λ (kM u₁ (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
    r ε (u₁, u₁) = 0 ∧
    (∀ v ∈ Icc u₁ (X ε), 0 < partialV (kM u₁ (uEps ε) (X ε)) (r ε) (u₁, v))) ∧
  (∀ ε ∈ Ioo 0 εStar,
    |r ε (u₁, K ε 0) - rbg (u₁, 0)| ≤ Cd * ε * |u₁|^(q + 2 - 2 * η) ∧
    |r ε (u₁, X ε) - rbg (u₁, VSharp)| ≤ Cd * ε * |u₁|^(q + 2 - 2 * η)) ∧
  (∃ M : ℝ, ∀ lam ∈ Ioc (-e) 0, YClass.ckNorm 3 R (φMinus lam) ≤ M) ∧
  (∃ C > 0, ∀ ε ∈ Ioo 0 e, YClass.ckNorm 2 R (d ε - φ₀) ≤ C*ε) ∧
  Tendsto (fun lam => YClass.ckNorm 2 R (φMinus lam - φ₀)) (𝓝[Ioc (-e) 0] 0) (𝓝 0) ∧
  (∀ ρ ∈ Icc 0 R, Tendsto (fun lam => φMinus lam ρ) (𝓝[Ioc (-e) 0] 0) (𝓝 (φMinus 0 ρ))) ∧
  (∀ lam ∈ Ioo (-e) 0, ∃ ΩT rT ψT : ℝ × ℝ → ℝ,
    IsDevelopment 3 Λ R (d (-lam)) (domainOfDependence R) ΩT rT ψT) := by
  intro Λ hΛ n hn
  obtain ⟨η,hη,_,_,each⟩ := COV_NEGFAM_retained_zero_join h₆ hGlue hCin h_P64 Λ hΛ n hn
  obtain ⟨UB,hUB,restrictBg⟩ := NegativeCut.admissible_cone n hn Λ hΛ
  refine ⟨η,hη,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := each κ CE CI
  refine ⟨min U UB,⟨lt_min hU.1 hUB.1,(min_le_left _ _).trans_lt hU.2⟩,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg q κ₁ S VFlat u hu R T cut
  have haU : a ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  obtain ⟨δ,hδ,K,Ω,r,φ,native,⟨B₀,hB₀,seam⟩,⟨B,hB,exterior⟩,σ,hσ,M,C,hC,bound,
    rate,pointwise⟩ := cones a haU V₀ hV Ωb rb φb bg u hu
  obtain ⟨hk,bgU⟩ := restrictBg ⟨(neg_le_neg (min_le_right _ _)).trans ha.1,ha.2⟩ hu hV.1 bg
  have hS : 0 < S := (NegativeCut.cut_chart ((neg_lt_neg hU.2).trans_le haU.1) hV.1 hu bg hδ).1
  have hSV : S ≤ V₀ := min_le_right _ _
  have flat : VFlat ∈ Ioc (0:ℝ) V₀ := ⟨half_pos hS,(half_lt_self hS).le.trans hSV⟩
  have hGauge := b0GaugeFf_fromSolution_of_inputs hn hΛ hu.2 bgU.1 bgU.2.2.1 hV.1
  have mono := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hGauge.1.continuousOn
    (fun v hv => (hGauge.2.1 v hv).2)
  have left : b0VGamma n u ≤ 0 := (b0Vchart_neg hu.2).le
  have gap := mono ⟨left.trans flat.1.le,flat.2⟩ ⟨left.trans hS.le,hSV⟩ (half_lt_self hS)
  change 2*R < 2*rb (u,S) at gap
  have hRpos : 0 < R := by
    have hp := bgU.2.2.2.1.2 (u,VFlat) ⟨le_rfl,hu.2,flat.1.le,flat.2⟩
    exact hp.2.2.trans_le (hp.2.1.trans hp.1)
  let weight := |u|^(q+2-2*η)
  have hw : 0 < weight := Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _
  let Cd := max B₀ B
  have hCd : 0 < Cd := hB.trans_le (le_max_right _ _)
  let μ := (rb (u,S)-R)/2
  have hμ : 0 < μ := by dsimp only [μ]; linarith only [gap]
  let star := min σ (μ/(B*weight))
  have hStar : 0 < star := lt_min hσ.1 (div_pos hμ (mul_pos hB hw))
  have toδ : star ≤ δ := (min_le_left _ _).trans hσ.2
  have small {ε : ℝ} (he : ε ∈ Ioo 0 star) : ε ∈ Ioo 0 δ := ⟨he.1,he.2.trans_le toδ⟩
  let X := fun ε => K ε (cut ε S)
  have margin (ε : ℝ) (he : ε ∈ Ioo 0 star) : R + μ ≤ r ε (u,X ε) := by
    have lo := (abs_le.mp (exterior ε (small he) S ⟨hS.le,le_rfl⟩)).1
    have size := (lt_div_iff₀ (mul_pos hB hw)).mp (he.2.trans_le (min_le_right _ _))
    change -(B*ε*weight) ≤ r ε (u,X ε)-rb (u,S) at lo
    change ε*(B*weight) < (rb (u,S)-R)/2 at size
    dsimp only [μ]
    linarith only [lo,size]
  have reach (ε : ℝ) (he : ε ∈ Ioo 0 star) := (lt_add_of_pos_right R hμ).trans_le (margin ε he)
  let Cc := Cd*|u|^(-η)
  have hCc : 0 < Cc := mul_pos hCd (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
  let ε₂ := κ*S*|u|^(2*η)/(16*Cd)
  let ε₃ := κ*VFlat*|u|^η/(8*Cc)
  let hc := b0Par_c_sq_mem n hn
  let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) (hc.2 hc.1).1 (hc.2 hc.1).2
  let εF := 1/Real.logb 2 (1/UF)
  let base := familyThreshold (eps1 u) ε₂ ε₃ star 1 εF []
  have hBase : base ≤ star :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have inStar {ε : ℝ} (he : ε ∈ Ioo 0 base) : ε ∈ Ioo 0 star := ⟨he.1,he.2.trans_le hBase⟩
  have bnh := hBN n hn Λ hΛ η hη CE (NegativeCut.exterior_constant ha.2 hV.1 bg)
    CI Cd Cc 1 bg.2.2.2.2.2.1 hCd hCc one_pos U hU V₀ hV.1 V₀ ⟨hV.1,le_rfl⟩
    u ⟨haU.1.trans hu.1.le,hu.2⟩ Ωb rb φb bgU
  rw [← hk] at bnh
  obtain ⟨ζ,hζ,hζbase,R',_,hR',maximal⟩ := bnh star hStar [] (by simp) K Ω r φ
    (fun ε he => (native ε (small (inStar he))).2) (fun ε he => reach ε (inStar he))
  change R' = R at hR'
  subst R'
  refine ⟨Cd,hCd,1,one_pos,star,⟨hStar,toδ.trans hδ.2⟩,[σ,ζ],by simp [hσ.1,hζ],K,Ω,r,φ,?_⟩
  intro X' Cc' hc' UF' e d f datum
  have heσ : e ≤ σ := min_le_left _ _
  have heζ : e ≤ ζ := (min_le_right _ _).trans (min_le_left _ _)
  have heStar : e ≤ star := (heζ.trans hζbase).trans hBase
  have normRate (ε : ℝ) (he : ε ∈ Ioo 0 e) : YClass.ckNorm 2 R (d ε - f) ≤ C*ε := by
    have hest : ε ∈ Ioo 0 star := ⟨he.1,he.2.trans_le heStar⟩
    obtain ⟨hut,htk,hkx,sol,zero,slope⟩ := (native ε (small hest)).1
    have hd := (COV_NEGFAM_radial_datum hut (htk.trans hkx) sol zero slope).2
    have hf := (bgU.2.2.2.2.1 _ flat).2.1
    have hGaugeR : gaugeF u rb VFlat / 2 = R := by unfold gaugeF; dsimp only [R]; ring
    rw [hGaugeR] at hf
    apply BnChainD.bn16_ckNorm_bound he.1.le hC.le hRpos
      ((hd.mono (Icc_subset_Icc_right (reach ε hest).le)).of_le (by norm_num)) (hf.of_le (by norm_num))
    intro i hi ρ hρ
    have total := rate ε ⟨he.1,he.2.trans_le heσ⟩ ρ hρ
    exact (Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : i < 3))).trans total
  refine ⟨lt_min hσ.1 (lt_min hζ (hζ.trans_le hζbase)),fun ε he => native ε (small he),
    ⟨μ,hμ,margin⟩,fun ε he => (native ε (small he)).1,?_,⟨M,bound _ _ _ _ _ _ [ζ]⟩,
    ⟨C,hC,normRate⟩,?_,?_,?_⟩
  · intro ε he
    have enlarge {b : ℝ} (hb : b ≤ Cd) : b*ε*weight ≤ Cd*ε*weight :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb he.1.le) hw.le
    exact ⟨(seam ε (small he)).trans (enlarge (le_max_left _ _)),
      (exterior ε (small he) S ⟨hS.le,le_rfl⟩).trans (enlarge (le_max_right _ _))⟩
  · have lim := COV_NEGFAM_zero_join_of_rate (C := C) (δ := e)
        (g := fun ε => YClass.ckNorm 2 R (d ε-f)) (b := 0) hC (by
          intro ε he
          simpa only [sub_zero,abs_of_nonneg YClass.ckNorm_nonneg] using normRate ε he) (le_refl e)
    apply lim.congr
    intro lam
    by_cases h : lam < 0
    · simp only [datum,ite_eq_left h]
    · simp only [datum,ite_eq_right h]
      have zero : YClass.ckNorm 2 R (f-f) = 0 := by
        apply le_antisymm _ YClass.ckNorm_nonneg
        rw [sub_self]
        apply YClass.ckNorm_le le_rfl
        intro j hj z hz
        simp
      exact zero.symm
  · intro ρ hρ
    have atZero : datum 0 ρ = f ρ := ite_eq_right (lt_irrefl (0:ℝ))
    rw [atZero]
    exact pointwise e heσ ρ hρ
  · intro lam hlam
    obtain ⟨⟨D,ΩT,rT,ψT,dev⟩,domain⟩ := maximal lam ⟨(neg_le_neg heζ).trans_lt hlam.1,hlam.2⟩
    have eqD := domain D ΩT rT ψT dev
    have eqData : negativeFamily (fun ε ξ => φ ε (u,ξ))
        (fun ε => invFunOn (fun v => r ε (u,v)) (Icc u (X ε)))
        (initialScalar n u V₀ rb φb) lam = d (-lam) := by
      funext ρ
      exact ite_eq_left hlam.2
    exact ⟨ΩT,rT,ψT,eqData ▸ eqD ▸ dev.1⟩

end CriticalCollapse.Cond
