module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionalJets

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull P66ExtA

set_option autoImplicit false

/-- The exterior size estimates and scalar profile bounds give the frozen M2
rows after restricting the joined solution to the exterior rectangle. -/
theorem mainNoncollapsing_exteriorM2
    {Λ a t W c C : ℝ} (hat : a < t) (hW : 0 < W)
    {D : Set (ℝ × ℝ)} {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSlope : ∀ p ∈ D, 0 < partialV D r p) :
    let E := exteriorRectangle a t W
    E ⊆ D →
    IsDoubleNullSolution 3 Λ E ΩE rE φE →
    EqOn ΩE Ω E → EqOn rE r E → EqOn φE φ E →
    (∀ p ∈ E,
      |rE p + p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
      |partialU E rE p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
      C⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV E rE p ∧
      partialV E rE p ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
      C⁻¹ * |p.1| ^ (c ^ 2) ≤ ΩE p ∧ ΩE p ≤ C * |p.1| ^ (c ^ 2) ∧
      ∀ j ∈ Icc (1 : ℕ) 3,
        |exteriorBondiRadialAt E rE φE j p.1 (rE p)| ≤ C * |p.1| ^ (-(j : ℝ))) →
    ∀ p ∈ E,
      |r p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
      |partialU D r p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
      C⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV D r p ∧
      partialV D r p ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
      C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ (c ^ 2) ∧
      |bondiDr1 D r φ p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
      |bondiDr2 D r φ p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
      |bondiDr3 D r φ p| ≤ C * |p.1| ^ (-3 : ℝ) := by
  intro E hSub hSolE hΩ hr hφ hRows p hp
  have hE : UniqueDiffOn ℝ E := (uniqueDiffOn_Icc hat).prod (uniqueDiffOn_Icc hW)
  have hReg := hSol.2.2.2.1.differentiableOn (by norm_num)
  have hV (q : ℝ × ℝ) (hq : q ∈ E) : partialV E rE q = partialV D r q := by
    rw [partialV_congr hr hq,Model2.partialV_subset hSub hE hq (hReg q (hSub hq))]
  have hU : partialU E rE p = partialU D r p := by
    rw [partialU_congr hr hp,Model2.partialU_subset hSub hE hp (hReg p (hSub hp))]
  have hSlice : BondiConv2.fixedUSlice E p.1 = Icc 0 W := by
    ext x
    exact ⟨fun hx => hx.2,fun hx => ⟨hp.1,hx⟩⟩
  have hJet := mainNoncollapsing_exteriorProfileJets hW (show 3 ≤ 3 from le_rfl) hE hSlice
    hSolE.2.2.2.1 hSolE.2.2.2.2.1
    (fun q hq => hV q hq ▸ hSlope q (hSub hq))
  have hBondi := (mainNoncollapsing_regionalBondiRestriction hSub hE hSol hSlope hΩ hr hφ).1
  obtain ⟨hR,hU',hLo,hHi,hΩlo,hΩhi,hΦ⟩ := hRows p hp
  have h (j : ℕ) (hj : j ∈ Icc (1 : ℕ) 3) :
      |((BdBondi.radial D r)^[j] φ) p| ≤ C * |p.1| ^ (-(j : ℝ)) := by
    have hEq := hJet p.2 hp.2 j hj.2
    have hEq' := (hBondi j hj.2).2.2 hp
    rw [Prod.eta] at hEq
    rw [← hEq', ← hEq]
    exact hΦ j hj
  refine ⟨?_,hU ▸ hU',hV p hp ▸ hLo,hV p hp ▸ hHi,
    hΩ hp ▸ hΩlo,hΩ hp ▸ hΩhi,?_,?_,?_⟩
  · have hEq : r p - -p.1 / 2 = rE p + p.1 / 2 := by rw [hr hp]; ring
    rwa [hEq]
  · have hEq : ((BdBondi.radial D r)^[1] φ) p = bondiDr1 D r φ p := rfl
    simpa only [hEq,Nat.cast_one] using h 1 (by decide)
  · have hEq : ((BdBondi.radial D r)^[2] φ) p = bondiDr2 D r φ p := rfl
    simpa only [hEq,Nat.cast_ofNat] using h 2 (by decide)
  · have hEq : ((BdBondi.radial D r)^[3] φ) p = bondiDr3 D r φ p := rfl
    simpa only [hEq,Nat.cast_ofNat] using h 3 (by decide)

/-- Exterior radial-profile differences give the frozen M3 rows after
restricting both solutions' jets to their stated carriers. -/
theorem mainNoncollapsing_exteriorM3
    {Λ a t W N α ε η C : ℝ} (_hat : a < t) (hW : 0 < W)
    {D DB P : Set (ℝ × ℝ)} {Ω r φ ΩE rE φE ΩB rB φB ΩV rV φV : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hBg : IsDoubleNullSolution 3 Λ DB ΩB rB φB)
    (hSlope : ∀ p ∈ D, 0 < partialV D r p)
    (hSlopeB : ∀ p ∈ DB, 0 < partialV DB rB p)
    (hPSub : P ⊆ DB) (hP : UniqueDiffOn ℝ P)
    (hΩB : EqOn ΩV ΩB P) (hrB : EqOn rV rB P) (hφB : EqOn φV φB P) :
    let E := exteriorRectangle a t W
    E ⊆ D →
    IsDoubleNullSolution 3 Λ E ΩE rE φE →
    EqOn ΩE Ω E → EqOn rE r E → EqOn φE φ E →
    ∀ (p : ℝ × ℝ) (l h : ℝ), p ∈ E → p ∈ P → l < h →
    BondiConv2.fixedUSlice DB p.1 = Icc l h →
    let γ := Gt36.bondiGamma E ΩE rE
    let γB := Gt36.bondiGamma DB ΩB rB
    let g := Gt36.bondiGammabar E rE
    let gB := Gt36.bondiGammabar DB rB
    let f := partialU E φE
    let fB := partialU DB φB
    let x := |p.1|
    (∀ i : ℕ, i ≤ 2 →
      |exteriorBondiRadialAt E rE γ i p.1 (rE p) -
        exteriorBondiRadialAt DB rB γB i p.1 (rB p)| ≤ C * ε * x ^ (-2 - (i : ℝ) - 2 * η)) →
    |g p - gB p| ≤ C * ε * (x ^ (2 - 2 * η) + p.2 * x ^ (N + 1 - 2 * η)) →
    (∀ j ∈ Icc (1 : ℕ) 2,
      |exteriorBondiRadialAt E rE g j p.1 (rE p) -
        exteriorBondiRadialAt DB rB gB j p.1 (rB p)| ≤ C * ε * x ^ (-(j : ℝ) - 2 * η) ∧
      |exteriorBondiRadialAt E rE φE j p.1 (rE p) -
        (1 - ε) * exteriorBondiRadialAt DB rB φB j p.1 (rB p)| ≤ C * ε * x ^ (-(j : ℝ) - 2 * η)) →
    |f p - (1 - ε) * fB p| ≤ C * ε * x ^ (1 - α - 2 * η) →
    |exteriorBondiRadialAt E rE f 1 p.1 (rE p) -
      (1 - ε) * exteriorBondiRadialAt DB rB fB 1 p.1 (rB p)| ≤ C * ε * x ^ (-2 - 2 * η) →
    let γT := lapseGamma D Ω r
    let γV := lapseGamma P ΩV rV
    let gT := lapseGammaBar D r
    let gV := lapseGammaBar P rV
    |γT p - γV p| ≤ C * (ε * x ^ (-2 - 2 * η)) ∧
    |bondiDr1 D r γT p - bondiDr1 P rV γV p| ≤ C * (ε * x ^ (-3 - 2 * η)) ∧
    |bondiDr2 D r γT p - bondiDr2 P rV γV p| ≤ C * (ε * x ^ (-4 - 2 * η)) ∧
    |gT p - gV p| ≤ C * (ε * (x ^ (2 - 2 * η) + p.2 * x ^ (N + 1 - 2 * η))) ∧
    |bondiDr1 D r gT p - bondiDr1 P rV gV p| ≤ C * (ε * x ^ (-1 - 2 * η)) ∧
    |bondiDr2 D r gT p - bondiDr2 P rV gV p| ≤ C * (ε * x ^ (-2 - 2 * η)) ∧
    |bondiDr1 D r φ p - (1 - ε) * bondiDr1 P rV φV p| ≤ C * (ε * x ^ (-1 - 2 * η)) ∧
    |bondiDr2 D r φ p - (1 - ε) * bondiDr2 P rV φV p| ≤ C * (ε * x ^ (-2 - 2 * η)) ∧
    |partialU D φ p - (1 - ε) * partialU P φV p| ≤ C * (ε * x ^ (1 - α - 2 * η)) ∧
    |bondiDr1 D r (partialU D φ) p - (1 - ε) * bondiDr1 P rV (partialU P φV) p| ≤
      C * (ε * x ^ (-2 - 2 * η)) := by
  intro E hSub hSolE hΩ hr hφ p l h hp hpP hlh hSliceB γ γB g gB f fB x hγ hg hGF hU hUF γT γV gT gV
  have hE : UniqueDiffOn ℝ E := hSolE.2.1
  have hV (q : ℝ × ℝ) (hq : q ∈ E) : partialV E rE q = partialV D r q := by
    rw [partialV_congr hr hq,Model2.partialV_subset hSub hE hq
      (hSol.2.2.2.1.differentiableOn (by norm_num) q (hSub hq))]
  have hPosE : ∀ q ∈ E, 0 < partialV E rE q := fun q hq => hV q hq ▸ hSlope q (hSub hq)
  have hSlice : BondiConv2.fixedUSlice E p.1 = Icc 0 W := by
    ext v
    exact ⟨fun hv => hv.2,fun hv => ⟨hp.1,hv⟩⟩
  have hpB : p.2 ∈ Icc l h := hSliceB ▸ show p.2 ∈ BondiConv2.fixedUSlice DB p.1 from hPSub hpP
  have hJetE {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F E) (j : ℕ) (hj : j ≤ 2) :
      exteriorBondiRadialAt E rE F j p.1 (rE p) = ((BdBondi.radial E rE)^[j] F) p := by
    simpa only [Prod.eta] using mainNoncollapsing_exteriorProfileJets hW (by decide)
      hE hSlice hSolE.2.2.2.1 hF hPosE p.2 hp.2 j hj
  have hJetB {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F DB) (j : ℕ) (hj : j ≤ 2) :
      exteriorBondiRadialAt DB rB F j p.1 (rB p) = ((BdBondi.radial DB rB)^[j] F) p := by
    simpa only [Prod.eta] using mainNoncollapsing_exteriorProfileJets hlh (by decide)
      hBg.2.1 hSliceB hBg.2.2.2.1 hF hSlopeB p.2 hpB j hj
  have hRegs {S : Set (ℝ × ℝ)} {o R Φ : ℝ × ℝ → ℝ}
      (hs : IsDoubleNullSolution 3 Λ S o R Φ) (hpos : ∀ p ∈ S, 0 < partialV S R p) :
      ContDiffOn ℝ 2 (Gt36.bondiGamma S o R) S ∧ ContDiffOn ℝ 2 (Gt36.bondiGammabar S R) S ∧
      ContDiffOn ℝ 2 Φ S ∧ ContDiffOn ℝ 2 (partialU S Φ) S := by
    refine ⟨?_,?_,hs.2.2.2.2.1.of_le (by norm_num),Calc.contDiffOn_partialU hs.2.1 hs.2.2.2.2.1⟩
    · exact (hs.2.2.1.div (Calc.contDiffOn_partialV hs.2.1 hs.2.2.2.1)
        (fun p hp => (hpos p hp).ne')).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    · exact (contDiffOn_const.mul (Calc.contDiffOn_partialU hs.2.1 hs.2.2.2.1) :
        ContDiffOn ℝ 3 (Gt36.bondiGammabar S R) S).of_le (by norm_num)
  obtain ⟨hΓE,hGE,hΦE,hNE⟩ := hRegs hSolE hPosE
  obtain ⟨hΓB,hGB,hΦB,hNB⟩ := hRegs hBg hSlopeB
  obtain ⟨hEJ,hEU⟩ := mainNoncollapsing_regionalBondiRestriction hSub hE hSol hSlope hΩ hr hφ
  obtain ⟨hBJ,hBU⟩ := mainNoncollapsing_regionalBondiRestriction hPSub hP hBg hSlopeB hΩB hrB hφB
  have hΓT : Gt36.bondiGamma D Ω r = γT := rfl
  have hΓV : Gt36.bondiGamma P ΩV rV = γV := rfl
  have hGT : Gt36.bondiGammabar D r = gT := rfl
  have hGV : Gt36.bondiGammabar P rV = gV := rfl
  have hΓ (j : ℕ) (hj : j ≤ 2) :
      |((BdBondi.radial D r)^[j] γT) p - ((BdBondi.radial P rV)^[j] γV) p| ≤
        C * (ε * x ^ (-2 - (j : ℝ) - 2 * η)) := by
    have hR := hγ j hj
    rw [hJetE hΓE j hj,hJetB hΓB j hj,
      (hEJ j (by omega)).1 hp,← (hBJ j (by omega)).1 hpP] at hR
    simpa only [hΓT,hΓV,mul_assoc] using hR
  have hGΦ (j : ℕ) (hj : j ∈ Icc (1 : ℕ) 2) :
      |((BdBondi.radial D r)^[j] gT) p - ((BdBondi.radial P rV)^[j] gV) p| ≤
        C * (ε * x ^ (-(j : ℝ) - 2 * η)) ∧
      |((BdBondi.radial D r)^[j] φ) p - (1-ε) * ((BdBondi.radial P rV)^[j] φV) p| ≤
        C * (ε * x ^ (-(j : ℝ) - 2 * η)) := by
    obtain ⟨hG,hΦ⟩ := hGF j hj
    have hj' : j ≤ 3 := hj.2.trans (by decide)
    rw [hJetE hGE j hj.2,hJetB hGB j hj.2,(hEJ j hj').2.1 hp,← (hBJ j hj').2.1 hpP] at hG
    rw [hJetE hΦE j hj.2,hJetB hΦB j hj.2,(hEJ j hj').2.2 hp,← (hBJ j hj').2.2 hpP] at hΦ
    constructor
    · simpa only [hGT,hGV,mul_assoc] using hG
    · simpa only [mul_assoc] using hΦ
  have hg₀ : g p = gT p := (hEJ 0 (by decide)).2.1 hp
  have hgb₀ : gV p = gB p := (hBJ 0 (by decide)).2.1 hpP
  have hf₀ : f p = partialU D φ p := hEU 0 (by decide) hp
  have hfb₀ : partialU P φV p = fB p := hBU 0 (by decide) hpP
  have hf1 := hEU 1 (by decide) hp
  have hfb1 := hBU 1 (by decide) hpP
  rw [hJetE hNE 1 (by decide),hJetB hNB 1 (by decide),hf1,← hfb1] at hUF
  have e1 {S : Set (ℝ × ℝ)} {R F : ℝ × ℝ → ℝ} :
      ((BdBondi.radial S R)^[1]) F = bondiDr1 S R F := rfl
  have e2 {S : Set (ℝ × ℝ)} {R F : ℝ × ℝ → ℝ} :
      ((BdBondi.radial S R)^[2]) F = bondiDr2 S R F := rfl
  have hg₁ := hΓ 1 (by decide)
  have hg₂ := hΓ 2 (by decide)
  norm_num only [Nat.cast_one,Nat.cast_ofNat,e1,e2,show (-2 : ℝ) - 1 = -3 by norm_num,
    show (-2 : ℝ) - 2 = -4 by norm_num] at hg₁ hg₂
  refine ⟨?_,hg₁,hg₂,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Function.iterate_zero_apply,Nat.cast_zero,sub_zero] using hΓ 0 (by decide)
  · simpa only [hg₀,← hgb₀,mul_assoc] using hg
  · simpa only [Nat.cast_one,e1] using (hGΦ 1 (by decide)).1
  · simpa only [Nat.cast_ofNat,e2] using (hGΦ 2 (by decide)).1
  · simpa only [Nat.cast_one,e1] using (hGΦ 1 (by decide)).2
  · simpa only [Nat.cast_ofNat,e2] using (hGΦ 2 (by decide)).2
  · simpa only [hf₀,← hfb₀,mul_assoc] using hU
  · simpa only [e1,mul_assoc] using hUF

end CriticalCollapse.Cond
