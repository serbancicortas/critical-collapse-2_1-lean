module

public import CriticalCollapse.Proofs.C3Fwd.InitialTrace
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.Reg41b.Geometry
public import CriticalCollapse.Proofs.Ren227.Taylor

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set B0 Elem

/-- H4-RII matching-curve step (H4-CHECK L167–169).
The Region II jet and the jet on the Region I vertical trace are restrictions
of the same smooth negative-chart jet. -/
private theorem weightedTraceAcrossCurve {G D : Set (ℝ × ℝ)} {I : Set ℝ}
    {r φ : ℝ × ℝ → ℝ} {u V : ℝ}
    (hG : UniqueDiffOn ℝ G) (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hsub : D ⊆ G) (htrace : ∀ W ∈ I, (u,W) ∈ G)
    (hr : ContDiffOn ℝ 3 r G) (hφ : ContDiffOn ℝ 4 φ G)
    (hrpos : ∀ p ∈ G, 0 < r p) (hp : (u,V) ∈ D) (hV : V ∈ I) :
    ((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (u,V) =
      iteratedDerivWithin 3
        (fun W => Real.sqrt (r (u,W))*derivWithin (fun T => φ (u,T)) I W) I V := by
  let F := fun p => Real.sqrt (r p)*partialV G φ p
  have hF : ContDiffOn ℝ 3 F G :=
    (hr.sqrt (fun p hp => (hrpos p hp).ne')).mul (Calc.contDiffOn_partialV hG hφ)
  have hEq : EqOn (fun p => Real.sqrt (r p)*partialV D φ p) F D := by
    intro p hp
    dsimp only [F]
    rw [Model2.partialV_subset hsub hD hp (hφ.differentiableOn (by norm_num) p (hsub hp))]
  rw [Calc.iterate_partialV_congr 3 hEq hp,
    Ren227.iterate_partialV_subset hsub hD hG hF (by norm_num) hp]
  refine (Bt233.iterate_partialV_trace hI hG htrace 3 hF V hV).trans ?_
  apply iteratedDerivWithin_congr _ hV
  intro W hW
  have hVφ := Bt233.iterate_partialV_trace hI hG htrace 1
    (hφ.of_le (by norm_num)) W hW
  simpa only [F,Function.iterate_one,iteratedDerivWithin_one] using
    congrArg (Real.sqrt (r (u,W)) * ·) hVφ

/-- H4-RII matching-curve step (H4-CHECK L167–169, REGION-I-FOURTH L296–306)
on the source negative chart. The matching value is the within-Region-II
transport jet, with a coefficient fixed before the background and curve point. -/
theorem h4Area_matchingCurveJet
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ C > 0,
      let c := b0c n
      let hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
      let UF := R1fu287.r1fU_UF Λ hΛ c hc.1 hc.2
      ∀ uIn ∈ Ico (-UF) 0, ∀ V0 > 0,
        ∀ Ω r φ : ℝ × ℝ → ℝ,
        (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
          (∀ k : ℕ,
            ContDiffOn ℝ k (B0x287.paperLapse n Ω) (b0D uIn) ∧
            ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
            ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
          ∀ u ∈ Ico uIn 0,
            r (u,b0VGamma n u) = 0 ∧
            hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
            φ (u,b0VGamma n u) = -c * Real.log (-u) ∧
            partialV (b0P n uIn V0) r (u,b0VGamma n u) /
              (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
        let D := toUV n '' B0.regionII n Λ uIn
        IsDoubleNullSolution 5 Λ D Ω r φ ∧ (∀ p ∈ D, 0 < r p) ∧
        ∀ u ∈ Ico uIn 0,
          |((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p))
            (u,b0VC n Λ u)| ≤ C*|b0VC n Λ u|^((n:ℝ)-4) := by
  obtain ⟨C,hC,H⟩ := h4Area_r1fInit_on_paper_background n hn Λ hΛ
  refine ⟨C,hC,?_⟩
  intro c hc UF uIn huIn V0 hV0 Ω r φ hs D
  have hn1 : 1 ≤ n := by omega
  have ⟨hPaper,hCenter⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn.2 hV0 hs
  have hneg : Continuous (b0VGamma n) := by
    unfold b0VGamma b0Vchart
    exact (continuous_abs.rpow_const (fun _ => Or.inr (chartExp_pos hn1).le)).neg
  let G := b0P n uIn V0 ∩ {p | b0VGamma n p.1 < p.2 ∧ p.2 < 0}
  have hG : UniqueDiffOn ℝ G := hs.1.2.1.inter
    ((isOpen_lt (hneg.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))
  have hd : UniqueDiffOn ℝ D := by
    dsimp only [D]
    rw [(B0ChainA.hyp51_frozen_chart hn Λ uIn).1]
    exact (RiiOwnerB.regionIIV_calculus hn (b0c_sq_eq n hn) hΛ).1
  have hCurveLt : ∀ y ∈ Ico uIn 0, b0VGamma n y < b0VC n Λ y := by
    intro y hy
    have h := (Remainder.init_cone_geometry hΛ hc.1 hc.2 huIn hy).2
    unfold b0VGamma b0VC
    rw [B0ChainA.hyp51_frozen_curve hn]
    exact (b0Vchart_lt_iff hn1 hy.2 h.2.1).2 h.1
  have hDG : D ⊆ G := by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := (B0.reg41_region_iff hn1 hΛ).1 hp
    have ha := (hCurveLt p.1 ⟨h1,h2⟩).trans_le h3
    exact ⟨⟨h1,h2,ha.le,h4.le.trans hV0.le⟩,ha,h4⟩
  let g := fun p : ℝ × ℝ => (p.1,-(p.2^(2*n)))
  have hgV : ∀ p ∈ G, -(p.2^(2*n)) = b0vOfV n p.2 := by
    intro p hp
    unfold b0vOfV
    rw [show 2*(n:ℝ) = ((2*n:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      ← abs_pow,abs_of_nonneg]
    exact (even_two_mul n).pow_nonneg _
  have hgMap : MapsTo g G (b0D uIn) := by
    intro p hp
    change uIn ≤ p.1 ∧ p.1 ≤ -(p.2^(2*n)) ∧ -(p.2^(2*n)) < 0
    rw [hgV p hp]
    refine ⟨hp.1.1,?_,b0vOfV_neg hp.2.2⟩
    apply (b0Vchart_le_iff hn1 hp.1.2.1 (b0vOfV_neg hp.2.2)).1
    rw [b0Vchart_b0vOfV hn1 hp.2.2]
    exact hp.2.1.le
  have hgInv : ∀ p ∈ G, toUV n (g p) = p := by
    intro p hp
    refine Prod.ext rfl ?_
    change b0Vchart n (-(p.2^(2*n))) = p.2
    rw [hgV p hp,b0Vchart_b0vOfV hn1 hp.2.2]
  have hgDiff (k : ℕ) : ContDiff ℝ k g := by dsimp [g]; fun_prop
  have hr (k : ℕ) : ContDiffOn ℝ k r G :=
    ((hs.2.1 k).2.1.comp (hgDiff k).contDiffOn hgMap).congr
      (fun p hp => congrArg r (hgInv p hp).symm)
  have hφ (k : ℕ) : ContDiffOn ℝ k φ G :=
    ((hs.2.1 k).2.2.comp (hgDiff k).contDiffOn hgMap).congr
      (fun p hp => congrArg φ (hgInv p hp).symm)
  have hPower : ContDiffOn ℝ 5 (fun p : ℝ × ℝ => |p.2|^(2*(n:ℝ)-1)) G := by
    intro p hp
    have he : ContDiffAt ℝ 5 (fun q : ℝ × ℝ => |q.2|^(2*(n:ℝ)-1)) p :=
      (Real.contDiffAt_rpow_const_of_ne (abs_pos.mpr hp.2.2.ne).ne').comp p
      (contDiffAt_snd.abs hp.2.2.ne)
    exact he.contDiffWithinAt
  have hΩ : ContDiffOn ℝ 5 Ω G := by
    have hPaperLapse := (hs.2.1 5).1.comp (hgDiff 5).contDiffOn hgMap
    apply (hPaperLapse.mul (contDiffOn_const.mul hPower)).congr
    intro p hp
    have hV : b0Vchart n (g p).2 = p.2 := congrArg Prod.snd (hgInv p hp)
    change Ω p = B0x287.paperLapse n Ω (g p) * (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))
    rw [B0x287.paperLapse,hgInv p hp,hV,div_mul_cancel₀]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (mul_pos (mul_pos two_pos hnR)
      (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.2.ne) _)).ne'
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ huIn.2 hV0 hs
  have hpos : ∀ p ∈ G, 0 < r p := by
    intro p hp
    have hm := (hMono (g p) (hgMap hp)).2.2
    rw [hgInv p hp] at hm
    apply lt_of_lt_of_le _ hm
    have hp' : p.1 < (g p).2 := by
      change p.1 < -(p.2^(2*n))
      rw [hgV p hp]
      apply (b0Vchart_lt_iff hn1 hp.1.2.1 (b0vOfV_neg hp.2.2)).1
      rw [b0Vchart_b0vOfV hn1 hp.2.2]
      exact hp.2.1
    linarith only [hp']
  have hsolD := Model2.isDoubleNullSolution_mono hs.1
    (hDG.trans inter_subset_left) hd
  refine ⟨⟨by norm_num,hd,hΩ.mono hDG,(hr 6).mono hDG,(hφ 5).mono hDG,
      hsolD.2.2.2.2.2⟩,fun p hp => hpos p (hDG hp),?_⟩
  intro u hu
  obtain ⟨_,hut,ht,_⟩ := Remainder.init_cone_geometry hΛ hc.1 hc.2 huIn hu
  let t := vCurve c Λ u
  let s := (u+t)/2
  have hst : s < t := by dsimp [s,t]; linarith only [hut]
  have hus : u < s := by dsimp [s,t]; linarith only [hut]
  obtain ⟨hs0,hChart,_,_,hI,_⟩ := Remainder.init_chart_interval n hn hst ht
  let I := Icc (b0Vchart n s) (b0Vchart n t)
  have hcv : b0VC n Λ u = b0Vchart n t := by
    simp only [b0VC,t,c,B0ChainA.hyp51_frozen_curve hn]
  have hTrace : ∀ W ∈ I, (u,W) ∈ G := by
    intro W hW
    have hW0 : W < 0 := hW.2.trans_lt (b0Vchart_neg ht)
    have hΓ : b0VGamma n u < W :=
      ((b0Vchart_lt_iff hn1 hu.2 hs0).2 hus).trans_le hW.1
    exact ⟨⟨hu.1,hu.2,hΓ.le,hW0.le.trans hV0.le⟩,hΓ,hW0⟩
  have hpoint : (u,b0VC n Λ u) ∈ D :=
    (B0.reg41_region_iff hn1 hΛ).2 ⟨hu.1,hu.2,le_rfl,b0Vchart_neg (b0vC_neg n hΛ hu.2)⟩
  have hVI : b0VC n Λ u ∈ I := by rw [hcv]; exact ⟨hChart.le,le_rfl⟩
  rw [weightedTraceAcrossCurve hG hd hI hDG hTrace (hr 3) (hφ 4) hpos hpoint hVI,hcv]
  have hb := (H uIn huIn _ _ _ (hPaper 2 le_rfl) hCenter u hu).2
  change |iteratedDerivWithin 3
    (fun W => Real.sqrt (r (u,b0Vchart n (-(W^(2*n)))))*
      derivWithin (fun X => φ (u,b0Vchart n (-(X^(2*n))))) I W)
    I (b0Vchart n t)| ≤ C*|b0Vchart n t|^((n:ℝ)-4) at hb
  have hinv : ∀ W ∈ I, b0Vchart n (-(W^(2*n))) = W := by
    intro W hW
    exact congrArg Prod.snd (hgInv (u,W) (hTrace W hW))
  have hEq : EqOn
      (fun W => Real.sqrt (r (u,b0Vchart n (-(W^(2*n)))))*
        derivWithin (fun X => φ (u,b0Vchart n (-(X^(2*n))))) I W)
      (fun W => Real.sqrt (r (u,W))*derivWithin (fun X => φ (u,X)) I W) I := by
    intro W hW
    dsimp only
    have hφEq : EqOn (fun X => φ (u,b0Vchart n (-(X^(2*n)))))
        (fun X => φ (u,X)) I :=
      fun X hX => congrArg (fun Y => φ (u,Y)) (hinv X hX)
    rw [hinv W hW,derivWithin_congr hφEq (hφEq hW)]
  rw [iteratedDerivWithin_congr hEq ⟨hChart.le,le_rfl⟩] at hb
  exact hb

end CriticalCollapse.C3Fwd
