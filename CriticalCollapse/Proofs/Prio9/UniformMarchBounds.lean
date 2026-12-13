module

public import CriticalCollapse.Proofs.Prio9.UniformCornerBounds
public import CriticalCollapse.Proofs.BnChainA.MarchingDomains

@[expose] public section
namespace CriticalCollapse.Prio9
open Set B03265 BnChainA GGGou2 CentreExt SmallSet2.Unique

/-- Graph node BN-07, general-reference marching controls: common constants are fixed before every reference and partial solution.
Transverse edge jets are derived from base equality. This analytic helper
retains an arbitrary reference, with no logarithmic-family restriction. -/
theorem bn07_uniformMarchBounds {Λ η0 KC KL : ℝ}
    (hΛ : Λ < 0) (hη0 : 0 < η0) (hKC : 0 ≤ KC)
    (hKL : 0 ≤ KL) :
    ∃ C : ℝ, 0 < C ∧ ∃ η2 : ℝ, 0 < η2 ∧
      η2 ≤ η0 ∧
    ∀ (c : ℝ) (rS ωS φS : ℝ × ℝ → ℝ)
    (_hsS : IsDoubleNullSolution 3 Λ (centreTriangle (c-η0) (c+η0))
      (fun p => Real.exp (ωS p)) rS φS)
    (_hz : rS (c,c)=0)
    (_hu : partialU (centreTriangle (c-η0) (c+η0)) rS (c,c)=-(1/2:ℝ))
    (_hv : partialV (centreTriangle (c-η0) (c+η0)) rS (c,c)=(1/2:ℝ))
    (_refRadius : ∀ p ∈ centreTriangle (c-η0) (c+η0), (p.2-p.1)/4 ≤ rS p)
    (_n2 : Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) φS +
      Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) ωS ≤ KL),
    ∀ H : ℝ, 0 < H → H ≤ η2/2 → 
    ∀ ρ x : ℝ, 0 < ρ → ρ ≤ H → 0 < x → x ≤ H →
      let R := cornerNullRectangle c x H
      ∀ X : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsDoubleNullSolution 3 Λ (bncMarchDomain c H ρ x)
        (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) →
      (∀ p ∈ Icc (c-H) c ×ˢ Icc c (c+ρ),
        (X p).1=rS p ∧ (X p).2.1=ωS p ∧
        (X p).2.2=φS p) →
      YClass.ckNorm 3 H (fun t => (X (c,c+t)).2.2)+
        YClass.ckNorm 3 H (fun t => (X (c,c+t)).2.1)+
        YClass.ckNorm 4 H (fun t => (X (c,c+t)).1) ≤ KC+1 →
      Inv.fieldCkNorm 2 R (fun p => (X p).2.2)+
        Inv.fieldCkNorm 2 R (fun p => (X p).2.1)+
        Inv.fieldCkNorm 3 R (fun p => (X p).1) ≤ C ∧
      (∀ p ∈ R, (1/4:ℝ) ≤ -partialU R (fun p => (X p).1) p ∧
        -partialU R (fun p => (X p).1) p ≤ 1 ∧
        (1/4:ℝ) ≤ partialV R (fun p => (X p).1) p ∧
        partialV R (fun p => (X p).1) p ≤ 1) ∧
      (∀ p ∈ R, (p.2-p.1)/4 ≤ (X p).1) ∧
      (∀ p ∈ R, C⁻¹ ≤ Real.exp (X p).2.1 ∧ Real.exp (X p).2.1 ≤ C) ∧
      (∀ p ∈ bncMarchDomain c H ρ x, (p.2-p.1)/4 ≤ (X p).1) := by
  obtain ⟨C,hC,η2,hη2,hη20,hLow⟩ := bn07_uniformCornerBounds hΛ hη0 hKC hKL
  refine ⟨C,hC,η2,hη2,hη20,?_⟩
  intro c rS ωS φS hsS hz hu hv refRadius n2 H hH hH2 ρ x hρ hρH hx hxH R X hX he hn
  let T := centreTriangle (c-η0) (c+η0)
  let A := Icc (c-x) c ×ˢ Icc c (c+ρ)
  have hHη : H ≤ η0 := by linarith
  have huR : UniqueDiffOn ℝ R :=
    (uniqueDiffOn_Icc (by linarith : c-x<c)).prod (uniqueDiffOn_Icc (by linarith : c<c+H))
  have huA : UniqueDiffOn ℝ A :=
    (uniqueDiffOn_Icc (by linarith : c-x<c)).prod (uniqueDiffOn_Icc (by linarith : c<c+ρ))
  have subR : R ⊆ bncMarchDomain c H ρ x := subset_union_right
  have subAR : A ⊆ R := by
    intro p hp
    exact ⟨hp.1,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  have subAB : A ⊆ Icc (c-H) c ×ˢ Icc c (c+ρ) := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,hp.2⟩
  have subAT : A ⊆ T := by
    intro p hp
    exact ⟨by linarith [hp.1.1],hp.1.2.trans hp.2.1,by linarith [hp.2.2]⟩
  have solR := Model2.isDoubleNullSolution_mono hX subR huR
  have cwR : ContDiffOn ℝ 3 (fun p => (X p).2.1) R := by
    have hh := solR.2.2.1.log (fun p _ => (Real.exp_pos (X p).2.1).ne')
    have he : (fun p => Real.log (Real.exp (X p).2.1))=(fun p => (X p).2.1) :=
      funext (fun _ => Real.log_exp _)
    rwa [he] at hh
  have huT := hsS.2.1
  have crT := hsS.2.2.2.1
  have cpT := hsS.2.2.2.2.1
  have cwT : ContDiffOn ℝ 3 ωS T := by
    have hh := hsS.2.2.1.log (fun p _ => (Real.exp_pos (ωS p)).ne')
    have he : (fun p => Real.log (Real.exp (ωS p))) = ωS :=
      funext (fun _ => Real.log_exp _)
    rw [he] at hh
    exact hh
  have jets : ∀ u ∈ Icc (c-x) c, ∀ w : List Bool, w.length ≤ 2 →
      wordPartial R w (fun p => (X p).1) (u,c)=wordPartial T w (rS) (u,c) ∧
      wordPartial R w (fun p => (X p).2.1) (u,c)=wordPartial T w (ωS) (u,c) ∧
      wordPartial R w (fun p => (X p).2.2) (u,c)=wordPartial T w (φS) (u,c) := by
    intro u hu w hw
    have hp : (u,c) ∈ A := ⟨hu,le_rfl,by linarith⟩
    exact ⟨bnc09RpLoc_words_agree_of_common_rectangle huR huT huA subAR subAT
        (solR.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 _ R)
        (crT.of_le (by norm_num) : ContDiffOn ℝ 2 _ T)
        (fun p hp => (he p (subAB hp)).1) w hw hp,
      bnc09RpLoc_words_agree_of_common_rectangle huR huT huA subAR subAT
        (cwR.of_le (by norm_num) : ContDiffOn ℝ 2 _ R)
        (cwT.of_le (by norm_num) : ContDiffOn ℝ 2 _ T)
        (fun p hp => (he p (subAB hp)).2.1) w hw hp,
      bnc09RpLoc_words_agree_of_common_rectangle huR huT huA subAR subAT
        (solR.2.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 _ R)
        (cpT.of_le (by norm_num) : ContDiffOn ℝ 2 _ T)
        (fun p hp => (he p (subAB hp)).2.2) w hw hp⟩
  have hm : MapsTo (fun t => (c,c+t)) (Icc 0 H) R := by
    intro t ht
    exact ⟨⟨by linarith,le_rfl⟩,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
  have cf := solR.2.2.2.2.1.comp (by fun_prop : ContDiffOn ℝ 3 (fun t : ℝ => (c,c+t)) (Icc 0 H)) hm
  have cw := cwR.comp (by fun_prop : ContDiffOn ℝ 3 (fun t : ℝ => (c,c+t)) (Icc 0 H)) hm
  have cr := solR.2.2.2.1.comp (by fun_prop : ContDiffOn ℝ 4 (fun t : ℝ => (c,c+t)) (Icc 0 H)) hm
  have low := hLow c rS ωS φS hsS hz hu hv n2 x H hx.le hH.le (by linarith)
    (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2)
    (GtMisc.gt19_solution_two solR) (by simpa only [Real.log_exp] using jets)
    cf (by simpa only [Real.log_exp,Function.comp_def] using cw) cr (by simpa only [Real.log_exp] using hn)
  simp only [Real.log_exp] at low
  refine ⟨low.1,low.2.1,low.2.2.1,low.2.2.2,?_⟩

  intro p hp
  rcases hp with hp | hp
  · have hpT : p ∈ T :=
      ⟨by linarith [hp.1.1],hp.1.2.trans hp.2.1,by linarith [hp.2.2]⟩
    rw [(he p hp).1]
    exact refRadius p hpT
  · exact low.2.2.1 p hp

end CriticalCollapse.Prio9
