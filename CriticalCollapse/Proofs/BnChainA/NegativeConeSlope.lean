module

public import CriticalCollapse.Proofs.BnChainA.CommonFirstStripConeSlope
public import CriticalCollapse.Proofs.BnChainA.MovingChartConeAssembly
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set B0 BnChainB DoubleNull Elem Geom LocRi191 NCData Rrx294 RrChainC RiiEps

/-- BNASM-C0 on the closed negative part of the initial cone.
The first-strip estimates are measured in the physical coordinate, which
agrees with the common chart up to the separating seam. The second-strip
estimates are already measured in old V. Both transfers include the seams. -/
theorem bnasmC0_negative_cone_of_regional_rows
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {uIn l c₂ : ℝ} (hu1 : -1 ≤ uIn) (hu0 : uIn < 0)
    (hl : 0 < l) (hc₂ : 0 < c₂) :
    ∃ cap > 0, ∃ c₀ > 0, ∀ ε ∈ Ioo 0 cap, uIn < uEps ε →
      let c := b0c n
      let t := uEps ε
      let a := vCurveEps c Λ ε uIn
      let v := epsilonSeam c Λ ε
      let M := epsilonVSeam n c Λ ε
      uIn ≤ a → a < v → t ≤ v →
      ∀ vStar ∈ Ioo v 0,
      let H := bnc01CommonCoordinate n vStar
      let K := kM uIn t (H 0)
      let D := bndRetainedOldV n uIn t 0
      {X : ℝ} → {A : ℝ → ℝ} → {W R P : ℝ × ℝ → ℝ} →
      ∀ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine A W R P,
      K ⊆ d.domain →
      (∀ p ∈ firstStrip c Λ uIn ε, p ∈ d.domain ∧
        l * (1 + |p.1|^((cEps c ε)^2+2)*|p.2|^(-(cEps c ε)^2)) ≤
          partialV d.domain d.radius p) →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (strip2 uIn t M) Ω r φ →
      (∀ p ∈ strip2 uIn t M, r p = d.radius (p.1,H p.2)) →
      (∀ V ∈ Icc M (0 : ℝ), c₂ ≤ partialV (strip2 uIn t M) r (uIn,V)) →
      (∀ V ∈ Icc (b0VGamma n uIn) 0, c₀ ≤ partialV D (paperChartField H d.radius) (uIn,V)) ∧
      (∀ ξ ∈ Icc uIn (H 0), c₀ ≤ partialV K d.radius (uIn,ξ)) := by
  obtain ⟨e,he,he16,firstRows⟩ := bnasmC0_common_firstStrip_cone_slope hn hΛ
  obtain ⟨cS,hcS,firstBound⟩ := firstRows uIn ⟨hu1,hu0⟩ l hl
  obtain ⟨cap,hcap,c₀,hc₀,assemble⟩ :=
    bnasmC0_moving_chart_cone_assembly hn hΛ hu1 hu0 hcS hc₂ hc₂
  refine ⟨min e cap,lt_min he hcap,c₀,hc₀,?_⟩
  intro ε hε ht c t a v M hua hav htv vStar hStar H K D X A W R P d hCover hFirst Ω r φ
    hSecond hSame hSlope
  have hn1 : 1 ≤ n := by omega
  have hStar' : vStar ∈ Ioo t 0 := ⟨htv.trans_lt hStar.1,hStar.2⟩
  have hCentre : H (b0VGamma n t) = t :=
    bnc01_common_centre hn1 hStar.2 hStar'.1.le
  have hMono := (bnc01_common_smooth hn1 hStar.2).2.1
  have hCut : t < H 0 := by
    rw [← hCentre]
    exact hMono (b0Vchart_neg (uEps_neg hε.1))
  have hDiff := gtContU_uniqueDiff_kM ht hCut
  have hSol := Model2.isDoubleNullSolution_mono d.solution hCover hDiff
  have hNonneg (p : ℝ × ℝ) (hp : p ∈ K) : 0 ≤ d.radius p := by
    by_cases hpC : p ∈ centerLine
    · exact (d.centre p ⟨hCover hp,hpC⟩).1.ge
    · exact (d.positive p (hCover hp) hpC).le
  have hAxis (u : ℝ) (hu : u ∈ Icc uIn t) : partialV K d.radius (u,u) = 1/2 := by
    have hK : (u,u) ∈ K := ⟨hu.1,hu.2,le_rfl,hu.2.trans hCut.le⟩
    rw [Model2.partialV_subset hCover hDiff hK
      (d.solution.2.2.2.1.differentiableOn (by norm_num) _ (hCover hK))]
    exact (d.centre (u,u) ⟨hCover hK,rfl⟩).2.1
  have hMap : MapsTo (fun p : ℝ × ℝ => (p.1,H p.2)) D K := by
    intro p hp
    refine ⟨hp.1,hp.2.1,?_,hMono.monotone hp.2.2.2⟩
    rw [← bnc01_common_centre hn1 hStar.2 (hp.2.1.trans hStar'.1.le)]
    exact hMono.monotone hp.2.2.1
  let χ := H ∘ b0Vchart n
  let J := Icc uIn v
  have hJ : uIn < v := hua.trans_lt hav
  have hχ (x : ℝ) (hx : x ∈ J) : χ x = x :=
    bnc01_common_centre hn1 hStar.2 (hx.2.trans hStar.1.le)
  have hχv : χ v = v := hχ v ⟨hJ.le,le_rfl⟩
  have hdχ : IsIncrDiffeoOn 4 χ id J (Icc uIn (χ v)) := by
    rw [hχv]
    refine ⟨ordConnected_Icc,ordConnected_Icc,⟨uIn,⟨le_rfl,hJ.le⟩,v,⟨hJ.le,le_rfl⟩,hJ.ne⟩,
      ?_,fun _ hx => hx,?_,?_,contDiffOn_id.congr hχ,contDiffOn_id,?_⟩
    · intro x hx
      rwa [hχ x hx]
    · exact hχ
    · exact hχ
    · intro x hx y hy hxy
      rwa [hχ x hx,hχ y hy]
  have hRdiff := d.solution.2.2.2.1.differentiableOn (by norm_num)
  have hεe : ε ∈ Ioc 0 e := ⟨hε.1,hε.2.le.trans (min_le_left _ _)⟩
  have hce : cEps c ε ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (lt_of_le_of_lt (hεe.2.trans he16) (by norm_num)).ne')
    (b0Par_c_pos n hn).ne'
  have hRows : ∀ p ∈ firstStrip c Λ uIn ε, (p.1,χ p.2) ∈ d.domain ∧
      l * (1 + |p.1|^((cEps c ε)^2+2)*|p.2|^(-(cEps c ε)^2)) ≤
        derivWithin χ J p.2 * partialV d.domain d.radius (p.1,χ p.2) := by
    intro p hp
    have hpC := (bnasm_source_curve_order hn1 hΛ hce hp.1.1
      (hp.1.2.1.trans_lt (uEps_neg hε.1))).1
    have hpJ : p.2 ∈ J := ⟨hua.trans (hpC.trans hp.1.2.2.1),hp.2⟩
    rw [derivWithin_congr hχ (hχ p.2 hpJ),derivWithin_id' _ _ (uniqueDiffOn_Icc hJ _ hpJ),
      one_mul,hχ p.2 hpJ]
    exact hFirst p hp
  have hεcap : ε ∈ Ioo 0 cap := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  have hFirstOld := firstBound ε hεe vStar hStar.2 ht htv hua hav
    (hStar.1.trans hStar.2) id hdχ 0 le_rfl d.domain d.radius hRdiff
    (fun p hp => hCover (hMap hp)) hRows
  have hStrip : strip2 uIn t M ⊆ D := by
    intro p hp
    refine ⟨hp.1,hp.2.1,?_,hp.2.2.2⟩
    have hv : v < 0 := hStar.1.trans hStar.2
    exact ((b0Vchart_le_iff hn1 (hp.2.1.trans_lt (htv.trans_lt hv)) hv).mpr
      (hp.2.1.trans htv)).trans hp.2.2.1
  have hOldDiff : DifferentiableOn ℝ (paperChartField H d.radius) D := by
    apply hRdiff.comp _ (fun p hp => hCover (hMap hp))
    exact (differentiable_fst.prodMk
      (((bnc01_common_smooth hn1 hStar.2).1.differentiable (by simp)).comp
        differentiable_snd)).differentiableOn
  have hSecondOld (V : ℝ) (hV : V ∈ Icc M (0 : ℝ)) :
      c₂ ≤ partialV D (paperChartField H d.radius) (uIn,V) := by
    have hM : M < 0 := b0Vchart_neg (hStar.1.trans hStar.2)
    have hMem (x : ℝ) (hx : x ∈ Icc M (0 : ℝ)) : (uIn,x) ∈ strip2 uIn t M :=
      ⟨le_rfl,ht.le,hx.1,hx.2⟩
    have hCov := bnasmC0_closed_cone_covariance_within hM
      (fun x hx => hStrip (hMem x hx)) hMem
      (fun x hx => hOldDiff _ (hStrip (hMem x hx)))
      (fun x hx => hSecond.2.2.2.1.differentiableOn (by norm_num) _ (hMem x hx))
      (fun x _ => (hasDerivAt_id x).hasDerivWithinAt)
      (fun x hx => (hSame (uIn,x) (hMem x hx)).symm)
    rw [hCov V hV,one_mul]
    exact hSlope V hV
  apply assemble ε hεcap ht vStar hStar' 0 le_rfl d.lapse d.radius d.scalar hSol hNonneg hAxis
  · intro V _ hLeft hRight
    exact hFirstOld V ⟨hLeft,hRight⟩
  · exact fun V hV => hSecondOld V hV.2
  · intro V hV
    have hV0 : V = 0 := le_antisymm hV.2.2 hV.2.1
    exact hSecondOld V ⟨hV0.symm ▸ (b0Vchart_neg (hStar.1.trans hStar.2)).le,hV.2.2⟩

end CriticalCollapse.BnChainA
