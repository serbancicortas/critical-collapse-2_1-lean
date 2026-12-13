module

public import CriticalCollapse.Proofs.LocRi191.WeightedRadius
public import CriticalCollapse.Proofs.LocRi191.RegionGeometry
public import CriticalCollapse.Proofs.LocRi191.Integrated
public import CriticalCollapse.Proofs.LocexRi184.Preliminary
public import CriticalCollapse.Proofs.GarfEight.Size

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set MeasureTheory DoubleNull CentreExt GarfExact

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1122–1132):
all source improvement estimates on an arbitrary compact centre triangle in
Region I. Only the source preliminary gamma/radius comparisons and A3 are
assumed. C and the initial-time cutoff are chosen from (c,|Lambda|) before
the triangle and the fields; delta3 is exactly (2-alphaC c)/2. -/
theorem mainPropositionRegionI_improveA3 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 0 < c^2) (hc1 : c^2 < 1) :
    ∃ C > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ a b : ℝ, a < b → b < 0 →
    centreTriangle a b ⊆ regionI c Λ uIn →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω r φ →
    HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ →
    (∀ p ∈ centreTriangle a b,
      |Ω p/partialV (centreTriangle a b) r p| ≤ 4*|garfinkleGamma c p|) →
    (∀ p ∈ centreTriangle a b, r p ≤ 4*(|p.1|-|p.2|)) →
    (∀ p ∈ centreTriangle a b,
      |partialV (centreTriangle a b) r p-1/2| ≤ |p.1|^((2-alphaC c)/2)) →
    ∀ p ∈ centreTriangle a b,
      |Real.log (partialV (centreTriangle a b) r p)-Real.log (1/2)| ≤
        (|Λ|/2)*∫ t in p.1..p.2,
          |r (t,p.2)*(Ω (t,p.2)/partialV (centreTriangle a b) r (t,p.2))| ∧
      |Real.log (partialV (centreTriangle a b) r p)-Real.log (1/2)| ≤
        C*r p^2*(|p.1|/|p.2|)^(c^2) ∧
      |partialV (centreTriangle a b) r p-1/2| ≤ C*r p^2*(|p.1|/|p.2|)^(c^2) ∧
      |partialV (centreTriangle a b) r p-1/2| ≤ C*|p.1|^(2-alphaC c) ∧
      |partialV (centreTriangle a b) r p-1/2| ≤ (1/2)*|p.1|^((2-alphaC c)/2) ∧
      |partialU (centreTriangle a b) r p+1/2| ≤
        C*min (r p^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) ∧
      |r p-garfinkleR p| ≤
        C*min (r p^3*(|p.1|/|p.2|)^(c^2)) (r p^2*|p.1|) := by
  let d := c^2
  let β := (2-alphaC c)/2
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  let P := 6*|Λ|
  let Cw := 1+2*P+P/(1-d)
  let Cg := 16*K^(-d)*Cw
  let C := Cw+Cg+1
  have hd : 0 ≤ d := hc.le
  have hden : 0 < 1-d := by dsimp [d]; linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hK : 0 < K := by
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hCw : 0 < Cw := by dsimp [Cw]; positivity
  have hCg : 0 ≤ Cg := by dsimp [Cg]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCwC : Cw ≤ C := by dsimp [C]; linarith
  have hCgC : Cg ≤ C := by dsimp [C]; linarith
  have h2PC : 2*P ≤ C := by
    have hh : 0 ≤ P/(1-d) := by positivity
    dsimp [Cw] at hCwC
    linarith only [hCwC,hh]
  have hPC : P ≤ C := by linarith only [h2PC,hP]
  have hPdC : P/(1-d) ≤ C := by dsimp [Cw] at hCwC; linarith only [hCwC,hP]
  have hβ : 0 < β := by
    have hh : 0 < (1-c^2)*(c^2+2) := mul_pos (by linarith) (by positivity)
    dsimp [β,alphaC]
    nlinarith only [hh]
  obtain ⟨U₀,hU₀,hsmall⟩ := improveA3_bootstrap_power C β hC.le hβ
  let U := min U₀ ((1/4:ℝ)^(β⁻¹))
  have hU : 0 < U := lt_min hU₀ (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C,hC,U,hU,?_⟩
  intro uIn huIn a b hab hb hRI Ω r φ hs hdata hγ hrad hA3
  let D := centreTriangle a b
  have hD0 : D ⊆ D0 := fun p hp => ⟨hp.2.1,hp.2.2.trans_lt hb⟩
  have hz := riaIe_source_centre hab hs hdata hD0 (Subset.rfl : D ⊆ D)
  have hcD : ∀ t ∈ Icc a b, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      partialU D r (t,t) = -(1/2) := fun t ht =>
    ⟨(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2.1⟩
  have hr : ∀ p ∈ D, 0 ≤ r p := fun p hp => (hdata.1 p hp).1
  have hmon := improveA3_radius_monotonicity hs hΛ.le hab (Subset.rfl : D ⊆ D) hr hcD
  have hpointU : ∀ p ∈ D, |p.1| ≤ U := by
    intro p hp
    have hpRI := hRI hp
    rw [abs_of_neg hpRI.2.1]
    linarith only [huIn.1,hpRI.1]
  have hquarter : ∀ p ∈ D, |partialV D r p-1/2| ≤ 1/4 := by
    intro p hp
    have hw : |p.1|^β ≤ 1/4 := by
      calc
        |p.1|^β ≤ (((1/4:ℝ)^(β⁻¹)))^β := Real.rpow_le_rpow (abs_nonneg _)
          ((hpointU p hp).trans (min_le_right _ _)) hβ.le
        _ = 1/4 := Real.rpow_inv_rpow (by norm_num) hβ.ne'
    exact (hA3 p hp).trans hw
  have hΩ : ∀ p ∈ D, Ω p ≤ 6*(|p.1|/|p.2|)^d := by
    intro p hp
    have hrv := abs_le.mp (hquarter p hp)
    have hvp : 0 < partialV D r p := by linarith only [hrv.1]
    have hgp : 0 < gamma c p := by unfold gamma lapse; positivity
    have hg := hγ p hp
    rw [LocexRi184.garfinkleGamma_eq c (hD0 hp),abs_of_pos hgp,
      abs_of_pos (div_pos (hs.2.2.2.2.2.1 p hp) hvp)] at hg
    have hG := (GarfEight.garfEight_gammaSize c (hD0 hp)).2
    have hxp : 0 < (GarfEight.scaleRatio p)^(c^2) := by
      unfold GarfEight.scaleRatio
      have huNeg : p.1 < 0 := (hD0 hp).1.trans_lt (hD0 hp).2
      exact Real.rpow_pos_of_pos (div_pos (abs_pos.mpr huNeg.ne)
        (abs_pos.mpr (hD0 hp).2.ne)) _
    have hgb := (div_le_iff₀ hxp).mp hG
    have hg' := (div_le_iff₀ hvp).mp hg
    dsimp only [GarfEight.scaleRatio] at hgb
    dsimp only [d]
    have hh := mul_nonneg (show 0 ≤ 4*gamma c p by positivity)
      (show 0 ≤ 3/4-partialV D r p by linarith)
    nlinarith only [hg',hgb,hh]
  intro p hp
  have hlog := improveA3_log_integral_bound hs (fun q hq => by linarith [(hmon.1 q hq).1])
    hp.2.1 (fun t ht => ⟨hp.1.trans ht.1,ht.2,hp.2.2⟩)
    (hcD p.2 ⟨hp.1.trans hp.2.1,hp.2.2⟩).2.1
  refine ⟨hlog,?_⟩
  by_cases he : p.1 = p.2
  · rcases p with ⟨x,y⟩
    dsimp only at he
    subst y
    obtain ⟨hr0,hv0,hu0⟩ := hcD x ⟨hp.1,hp.2.2⟩
    change partialV (centreTriangle a b) r (x,x) = 1/2 at hv0
    change partialU (centreTriangle a b) r (x,x) = -(1/2) at hu0
    have hw0 : 0 ≤ C*|x|^(2-alphaC c) := mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg _) _)
    have hwβ : 0 ≤ |x|^((2-alphaC c)/2) := Real.rpow_nonneg (abs_nonneg _) _
    simp [hr0,hv0,hu0,garfinkleR,hw0,hwβ]
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hp.2.1 he
    have hv : p.2 < 0 := hp.2.2.trans_lt hb
    have hsub : centreTriangle p.1 p.2 ⊆ D := fun q hq =>
      ⟨hp.1.trans hq.1,hq.2.1,hq.2.2.trans hp.2.2⟩
    have hcQ : ∀ t ∈ Icc p.1 p.2, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
        partialU D r (t,t) = -(1/2) := fun t ht => hcD t
      ⟨hp.1.trans ht.1,ht.2.trans hp.2.2⟩
    have hmonQ := improveA3_radius_monotonicity hs hΛ.le hlt hsub
      (fun q hq => hr q (hsub hq)) hcQ
    have hOut := improveA3_outgoing_weighted hs hΛ.le hlt hv hd (by norm_num : (0:ℝ) ≤ 6)
      hsub (fun q hq => hr q (hsub hq)) hcQ (fun q hq => hΩ q (hsub hq)) p
      ⟨le_rfl,hlt.le,le_rfl⟩
    have hIn := improveA3_incoming_weighted hs hΛ.le hlt hv hd hc1 (by norm_num : (0:ℝ) ≤ 6)
      hsub (fun q hq => hr q (hsub hq)) hcQ (fun q hq => hΩ q (hsub hq))
    have hRad := improveA3_radius_weighted hs hΛ.le hlt hv hd hc1 (by norm_num : (0:ℝ) ≤ 6)
      hsub (fun q hq => hr q (hsub hq)) hcQ (fun q hq => hΩ q (hsub hq))
    have hpow : 0 ≤ (|p.1|/|p.2|)^d := Real.rpow_nonneg (by positivity) d
    have hrp := hr p hp
    have hlen : p.2-p.1 ≤ 2*r p := by linarith only [hmonQ.2.2]
    have hmul := mul_le_mul_of_nonneg_left hlen
      (mul_nonneg (mul_nonneg (show 0 ≤ |Λ| *6/2 by positivity) hrp) hpow)
    have hdv : |partialV D r p-1/2| ≤ P*r p^2*(|p.1|/|p.2|)^d := by
      dsimp only [P]
      nlinarith only [hOut,hmul]
    have hlogW := improveA3_log_scalar (hmon.1 p hp).1
    have hgeom := improveA3_region_weight c Λ hc hΛ.ne (hRI hp) hrp
      ((hrad p hp).trans (by nlinarith only [abs_nonneg p.2]))
    have hpower : |partialV D r p-1/2| ≤ C*|p.1|^(2-alphaC c) := by
      have hh := mul_le_mul_of_nonneg_left hgeom hP
      have hPgeo : P*(16*K^(-d)) ≤ C := by
        have hPCw : P ≤ Cw := by
          have hh : 0 ≤ P/(1-d) := by positivity
          dsimp [Cw]
          linarith only [hP,hh]
        have hh := mul_le_mul_of_nonneg_right hPCw (show 0 ≤ 16*K^(-d) by positivity)
        calc
          P*(16*K^(-d)) ≤ Cw*(16*K^(-d)) := hh
          _ = Cg := by dsimp only [Cg]; ring
          _ ≤ C := hCgC
      have hhC := mul_le_mul_of_nonneg_right hPgeo (Real.rpow_nonneg (abs_nonneg p.1) (2-alphaC c))
      dsimp only [K,d] at hh hhC
      nlinarith only [hdv,hh,hhC]
    have hsmallP : |partialV D r p-1/2| ≤ (1/2)*|p.1|^β := by
      have hh := hsmall |p.1| ⟨abs_nonneg _,(hpointU p hp).trans (min_le_left _ _)⟩
      have heβ : 2*β = 2-alphaC c := by dsimp [β]; ring
      rw [heβ] at hh
      exact hpower.trans hh
    refine ⟨?_,?_,hpower,hsmallP,?_,?_⟩
    · have hh := mul_le_mul_of_nonneg_right h2PC (mul_nonneg (sq_nonneg (r p)) hpow)
      nlinarith only [hdv,hlogW,hh]
    · exact hdv.trans (by
        have hh := mul_le_mul_of_nonneg_right hPC (mul_nonneg (sq_nonneg (r p)) hpow)
        nlinarith only [hh])
    · rw [mul_min_of_nonneg _ _ hC.le]
      apply le_min
      · have hh := mul_le_mul_of_nonneg_left (min_le_left (r p^2*(|p.1|/|p.2|)^d) (r p*|p.1|/(1-d))) hP
        have hhC := mul_le_mul_of_nonneg_right hPC (mul_nonneg (sq_nonneg (r p)) hpow)
        dsimp only [P] at hh hhC
        nlinarith only [hIn,hh,hhC]
      · have hh := mul_le_mul_of_nonneg_left (min_le_right (r p^2*(|p.1|/|p.2|)^d) (r p*|p.1|/(1-d))) hP
        have hhC := mul_le_mul_of_nonneg_right hPdC (mul_nonneg hrp (abs_nonneg p.1))
        dsimp only [P,d] at hh hhC
        ring_nf at hIn hh hhC ⊢
        linarith only [hIn,hh,hhC]
    · change |r p-(p.2-p.1)/2| ≤ _
      rw [mul_min_of_nonneg _ _ hC.le]
      apply le_min
      · have hhC := mul_le_mul_of_nonneg_right h2PC
          (mul_nonneg (pow_nonneg hrp 3) hpow)
        dsimp only [P] at hhC
        nlinarith only [hRad.1,hhC]
      · have hhC := mul_le_mul_of_nonneg_right hPdC
          (mul_nonneg (sq_nonneg (r p)) (abs_nonneg p.1))
        dsimp only [P,d] at hhC
        ring_nf at hhC ⊢
        have hh := hRad.2
        ring_nf at hh
        linarith only [hh,hhC]

end CriticalCollapse.LocRi191
