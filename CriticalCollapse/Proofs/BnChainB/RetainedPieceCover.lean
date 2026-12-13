module

public import CriticalCollapse.Proofs.BnChainB.EarlyRadiusWeights
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 BnChainA Elem Geom NCData RrChainC RrChainD Rrx294

/-- Graph nodes BNCD-CH, BNCD-Z and BNCD-TU (BNCD-CLOSE §§1.3, 3.3, 3.6).
The four closed early pieces and the two literal late rectangles cover
the retained common polygon. Both sides of each seam are included. The
second-strip edge is strictly after the centre and strictly before zero. -/
theorem bncd_retained_six_piece_cover {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 e, uIn < uEps ε →
    ∀ vStar ∈ Ioo (uEps ε) 0, ∀ cut ≥ (0 : ℝ),
    let H := bnc01CommonCoordinate n vStar
    let F := fun p : ℝ × ℝ => (p.1,H (b0Vchart n p.2))
    let t := uEps ε
    let z := H (epsilonVSeam n (b0c n) Λ ε)
    let RI := regionIEps uIn t (b0c n) Λ ε
    let S1 := firstStrip (b0c n) Λ uIn ε
    let L := {p : ℝ × ℝ | p.2 ≤ t}
    let R := {p : ℝ × ℝ | t ≤ p.2}
    t < z ∧ z < H 0 ∧
      (F '' (RI ∩ L) ∪ F '' (RI ∩ R)) ∪
        ((F '' (S1 ∩ L) ∪ F '' (S1 ∩ R)) ∪
          ((Icc uIn t ×ˢ Icc z (H 0)) ∪ (Icc uIn t ×ˢ Icc (H 0) (H cut)))) =
        kM uIn t (H cut) := by
  obtain ⟨UC,hUC,hCover⟩ := EpsChainB.firstStrip_compactPastCover hΛ
  obtain ⟨US,hUS,e,he,he16,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨min UC US,lt_min hUC hUS,e,he,he16,?_⟩
  intro uIn hu ε hε ht vStar hStar cut hCut H F t z RI S1 L R
  have huC : uIn ∈ Ico (-UC) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huS : |uIn| ≤ US := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans (min_le_right _ _)
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hSeam uIn hu.2 huS ε hε.1 hε.2 ht
  let s := epsilonSeam (b0c n) Λ ε
  have hs : s < 0 := h₁.trans h₂
  have hV : b0Vchart n s = epsilonVSeam n (b0c n) Λ ε := rfl
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨hH,hHm,_⟩ := bnc01_common_smooth hn₁ hStar.2
  have hHcentre (u : ℝ) (hu' : u ≤ t) : H (b0Vchart n u) = u :=
    bnc01_common_centre hn₁ hStar.2 (hu'.trans hStar.1.le)
  have hz : t < z := by
    rw [← hHcentre t le_rfl,show z = H (b0Vchart n s) from congrArg H hV.symm]
    exact hHm h₃
  have hz0 : z < H 0 := by
    rw [show z = H (b0Vchart n s) from congrArg H hV.symm]
    exact hHm (b0Vchart_neg hs)
  have h0cut : H 0 ≤ H cut := hHm.monotone hCut
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hcε : 3/4 ≤ (cEps (b0c n) ε)^2 :=
    (rrP_parameterShifts hc₀ hc₁ hε.1.le (hε.2.trans he16)).2.2.2.1.le
  have hEarly : RI ∪ S1 = kM uIn t s :=
    (hCover (b0c n) ε hε.1 hcε uIn huC s le_rfl).1
  have hImage : F '' (kM uIn t s) = kM uIn t z := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hqneg : q.2 < 0 := hq.2.2.2.trans_lt hs
      have hle := (b0Vchart_le_iff hn₁ (hq.2.2.1.trans_lt hqneg) hqneg).2 hq.2.2.1
      have hcap := (b0Vchart_le_iff hn₁ hqneg hs).2 hq.2.2.2
      refine ⟨hq.1,hq.2.1,?_,?_⟩
      · exact (hHcentre q.1 hq.2.1).symm.le.trans (hHm.monotone hle)
      · exact (hHm.monotone hcap).trans_eq (congrArg H hV)
    · intro hp
      let g := fun v : ℝ => H (b0Vchart n v)
      have hg : Continuous g := hH.continuous.comp
        ((continuous_abs.rpow_const (fun _ => Or.inr (by positivity))).neg)
      have hps : p.1 ≤ s := hp.2.1.trans h₀.le
      have hgU : g p.1 = p.1 := hHcentre p.1 hp.2.1
      have hgS : g s = z := congrArg H hV
      have hp2 : p.2 ∈ Icc (g p.1) (g s) := ⟨hgU.symm ▸ hp.2.2.1,hgS.symm ▸ hp.2.2.2⟩
      obtain ⟨v,hv,heq⟩ := intermediate_value_Icc hps hg.continuousOn hp2
      exact ⟨(p.1,v),⟨hp.1,hp.2.1,hv.1,hv.2⟩,Prod.ext rfl heq⟩
  have hSplit (D : Set (ℝ × ℝ)) : (D ∩ L) ∪ (D ∩ R) = D := by
    ext p
    exact ⟨fun hp => hp.elim And.left And.left,fun hp =>
      (le_total p.2 t).imp (fun h => ⟨hp,h⟩) (fun h => ⟨hp,h⟩)⟩
  refine ⟨hz,hz0,?_⟩
  rw [← image_union, hSplit, ← image_union, hSplit, ← union_assoc, ← image_union, hEarly, hImage]
  ext p
  constructor
  · intro hp
    rcases hp with hp | hp | hp
    · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hz0.le.trans h0cut)⟩
    · exact ⟨hp.1.1,hp.1.2,hp.1.2.trans (hz.le.trans hp.2.1),hp.2.2.trans h0cut⟩
    · exact ⟨hp.1.1,hp.1.2,hp.1.2.trans (hz.le.trans (hz0.le.trans hp.2.1)),hp.2.2⟩
  · intro hp
    if h₁ : p.2 ≤ z then
      exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h₁⟩
    else if h₂ : p.2 ≤ H 0 then
      exact Or.inr (Or.inl ⟨⟨hp.1,hp.2.1⟩,(lt_of_not_ge h₁).le,h₂⟩)
    else
      exact Or.inr (Or.inr ⟨⟨hp.1,hp.2.1⟩,(lt_of_not_ge h₂).le,hp.2.2.2⟩)

/-- Graph node BNCD-TU (BNCD-CLOSE §3.6). The actual union of the second
strip and exterior is a rectangle, with one positive centre clearance
for the whole compact interval. The compact BNCD-R bound then gives
one positive radius lower bound for every vertical transport segment. -/
theorem bncdTU_retained_late_clearance {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ εa εb : ℝ, εa ≤ εb → 0 < εa → εb ≤ e →
    (∀ ε ∈ Icc εa εb, uIn < uEps ε) →
    ∀ vStar ∈ Ioo (uEps εa) 0, ∀ cut : ℝ → ℝ,
    (∀ ε ∈ Icc εa εb, 0 ≤ cut ε) →
    let H := bnc01CommonCoordinate n vStar
    let z := fun ε => H (epsilonVSeam n (b0c n) Λ ε)
    let X := H ∘ cut
    ∃ d > 0, (∀ ε ∈ Icc εa εb,
      uEps ε < z ε ∧ z ε < X ε ∧ d ≤ z ε-uEps ε ∧
      (Icc uIn (uEps ε) ×ˢ Icc (z ε) (H 0)) ∪
        (Icc uIn (uEps ε) ×ˢ Icc (H 0) (X ε)) =
        Icc uIn (uEps ε) ×ˢ Icc (z ε) (X ε)) ∧
    ∀ (r : ℝ → ℝ × ℝ → ℝ),
      (∃ m > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ kM uIn (uEps ε) (X ε),
        m ≤ partialV (kM uIn (uEps ε) (X ε)) (r ε) p ∧
        m*(p.2-p.1) ≤ r ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r ε p) →
      ∃ rMin > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ Icc uIn (uEps ε) ×ˢ Icc (z ε) (X ε),
        rMin ≤ r ε p := by
  obtain ⟨U,hU,e,he,he16,hCover⟩ := bncd_retained_six_piece_cover hn hΛ
  refine ⟨U,hU,e,he,he16,?_⟩
  intro uIn hu εa εb hab ha hb hTime vStar hStar cut hCut H z X
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨hH,hMono,_⟩ := bnc01_common_smooth hn₁ hStar.2
  have hz (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε < z ε ∧ z ε < H 0 := by
    have hEarly := (bn01_strictAntiOn.antitoneOn ha (ha.trans_le hε.1) hε.1).trans_lt hStar.1
    obtain ⟨hz₁,hz₂,_⟩ := hCover uIn hu ε ⟨ha.trans_le hε.1,hε.2.trans hb⟩ (hTime ε hε)
      vStar ⟨hEarly,hStar.2⟩ (cut ε) (hCut ε hε)
    exact ⟨hz₁,hz₂⟩
  have h0 (ε : ℝ) (hε : ε ∈ Icc εa εb) : H 0 ≤ X ε := hMono.monotone (hCut ε hε)
  have hzC : ContinuousOn z (Icc εa εb) := by
    have hs := (Prio18.bnc02_interfaces (b0Par_c_pos n hn).ne' hΛ.ne ha
      (lt_of_le_of_lt (hb.trans he16) (by norm_num)) n).2
    refine hH.continuous.comp_continuousOn (hs.congr (fun ε _ => ?_))
    simp only [epsilonVSeam,epsilonSeam,vCurveEps,cEps,zEps,alphaEps,vCurve,zC,alphaC,
      neg_mul,Real.rpow_eq_pow,coordV]
  let g := fun ε => z ε-uEps ε
  have hgC : ContinuousOn g (Icc εa εb) :=
    hzC.sub (bn01_continuousOn.mono (fun ε hε => ha.trans_le hε.1))
  obtain ⟨ε₀,hε₀,hMin⟩ := isCompact_Icc.exists_isMinOn ⟨εa,le_rfl,hab⟩ hgC
  have hd : 0 < g ε₀ := sub_pos.mpr (hz ε₀ hε₀).1
  refine ⟨g ε₀,hd,?_,?_⟩
  · intro ε hε
    obtain ⟨hz₁,hz₂⟩ := hz ε hε
    refine ⟨hz₁,hz₂.trans_le (h0 ε hε),hMin hε,?_⟩
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨hp.1,hp.2.1,hp.2.2.trans (h0 ε hε)⟩
      · exact ⟨hp.1,hz₂.le.trans hp.2.1,hp.2.2⟩
    · intro hp
      by_cases hp0 : p.2 ≤ H 0
      · exact Or.inl ⟨hp.1,hp.2.1,hp0⟩
      · exact Or.inr ⟨hp.1,(lt_of_not_ge hp0).le,hp.2.2⟩
  · intro r hBncdR
    obtain ⟨m,hm,hRadius⟩ := hBncdR
    refine ⟨m*g ε₀,mul_pos hm hd,?_⟩
    intro ε hε p hp
    have hGap : g ε₀ ≤ p.2-p.1 := (hMin hε).trans (sub_le_sub hp.2.1 hp.1.2)
    have hpD : p ∈ kM uIn (uEps ε) (X ε) :=
      ⟨hp.1.1,hp.1.2,sub_nonneg.mp (hd.le.trans hGap),hp.2.2⟩
    exact (hRadius ε hε p hpD).2.2 (g ε₀) hd hGap

end CriticalCollapse.BnChainB
