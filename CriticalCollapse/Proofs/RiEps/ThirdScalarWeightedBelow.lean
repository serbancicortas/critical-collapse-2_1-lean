module

public import CriticalCollapse.Proofs.RiEps.EpsilonBeforeCharacteristic
public import CriticalCollapse.Proofs.C3Fwd.NormalJetLimits
public import CriticalCollapse.Proofs.Ria279.C3LapseIdentityFive
public import CriticalCollapse.Proofs.GarfEight.Bounds
public import CriticalCollapse.Proofs.RrChainB.ShiftedEnergyWeight

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull Ri211 Riabc272 NCData GarfExact Rij276

private theorem outgoingJet_eq_of_frechet {D E : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E) {p : ℝ × ℝ} (hp : p ∈ D) (hpE : p ∈ E)
    {f g : ℝ × ℝ → ℝ} {j : ℕ} (hf : ContDiffOn ℝ j f D) (hg : ContDiffOn ℝ j g E)
    (h : iteratedFDerivWithin ℝ j f D p = iteratedFDerivWithin ℝ j g E p) :
    ((partialV D)^[j] f) p = ((partialV E)^[j] g) p := by
  rw [C3Fwd.p53gConv_normal_eq_frechet_jet hD j hf hp,
    C3Fwd.p53gConv_normal_eq_frechet_jet hE j hg hpE,h]

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2–5.3), third outgoing scalar before
the prescribed characteristic. The fixed-parameter Region I estimates
supply the sharp third scalar weight after uniqueness
identifies each epsilon jet with its shifted centre solution. -/
theorem rieBC3_thirdScalarWeighted_beforeCEps {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ U ∈ Ioc (0 : ℝ) 1, ∃ C > 0, ∀ c : ℝ,
    c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ eps ∈ Ioc (0 : ℝ) (1/16),
    let a := Elem.uEps eps
    let d := cEps c eps
    let D := regionIEps uIn a c Lambda eps
    ∀ {OE rE phiE : ℝ × ℝ → ℝ}, IsDoubleNullSolution 3 Lambda D OE rE phiE →
      HasCenterData D (phiCenterLog d) OE rE phiE →
      ∀ p ∈ D, p.1 < p.2 → p.2 ≤ a →
        |partialV D (partialV D (partialV D phiE)) p| ≤
          C/(Real.sqrt |p.1| * Real.sqrt |p.2| * |p.2|^2) := by
  obtain ⟨UT,hUT,_,_,HT⟩ := rieBC3_intrinsic_beforeCEps hn hLambda
  obtain ⟨_,_,B,hB,UB,hUB,hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hLambda
  obtain ⟨W,hW,HW⟩ := RrChainB.rr63Dc2I2_shiftedSmallWeight hn hLambda
  let U := min UT UB
  refine ⟨U,⟨lt_min hUT.1 hUB,(min_le_right _ _).trans hUB1⟩,B*W+1,by positivity,?_⟩
  intro c hc uIn huIn eps heps a d D OE rE phiE he hdE p hp hpstrict hp_a
  let K := curveCoeffEps c Lambda eps
  let E := regionK (d^2) K uIn
  have huT : uIn ∈ Ico (-UT) (0 : ℝ) := ⟨by
    have hh : U ≤ UT := min_le_left _ _
    linarith only [huIn.1,hh],huIn.2⟩
  obtain ⟨O,r,phi,hs,hd,H⟩ := HT c hc uIn huT eps heps
  obtain ⟨hPhi,_,_,_,_⟩ := H he hdE p hp hpstrict hp_a
  have hpar := Ria279.r63b3srcClipped_epsParameters8 hn hLambda hc heps.1.le heps.2
  have hbox := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hpar
  have hd20 : 0 < d^2 := by linarith only [hbox.1]
  have hdabs : |d| ≤ 1 := by nlinarith only [sq_abs d,hbox.2.1,abs_nonneg d]
  have hd0 : d ≠ 0 := sq_pos_iff.mp hd20
  have ha : a < 0 := Elem.uEps_neg heps.1
  have hK : 0 < K := hbox.2.2
  have hpE : p ∈ E := Ria279.r63b3srcClipped_epsRegion8 hd0 ha hp
  have hp0 : p ∈ D0 := regionK_subset_D0 hK hpE
  have hu := hpE.2.1
  have hv := hp0.2
  let u := |p.1|
  let v := |p.2|
  let X := u/v
  have hu0 : 0 < u := abs_pos.mpr hu.ne
  have hv0 : 0 < v := abs_pos.mpr hv.ne
  have hvu : v ≤ u := by dsimp only [u,v]; rw [abs_of_neg hu,abs_of_neg hv]; exact neg_le_neg hpE.2.2.1
  have hUcut : |uIn| ≤ UB := by
    rw [abs_of_neg huIn.2]
    have hh : U ≤ UB := min_le_right _ _
    linarith only [huIn.1,hh]
  have hs3 := hs 3 (by decide)
  obtain ⟨_,_,_,_,H4,_⟩ := HB d K uIn hpar huIn.2 hUcut O r phi (hs 2 le_rfl) hd
  have heV {j : ℕ} (hj : j ≤ 3) : ((partialV D)^[j] phiE) p = ((partialV E)^[j] phi) p := by
    have hle : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    exact outgoingJet_eq_of_frechet he.2.1 hs3.2.1 hp hpE
      (he.2.2.2.2.1.of_le hle) (hs3.2.2.2.2.1.of_le hle) (hPhi j hj).2
  have hge3 : ContDiffOn ℝ 3 (GarfExact.phi d) D0 :=
    (garfExact_smooth d).2.of_le (by norm_num)
  have hgV {j : ℕ} (hj : j ≤ 3) :
      ((partialV E)^[j] (GarfExact.phi d)) p = ((partialV D0)^[j] (GarfExact.phi d)) p := by
    have hle : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    have hh := hge3.of_le hle
    exact outgoingJet_eq_of_frechet hs3.2.1 (garfExact_solution d 2 le_rfl).2.1 hpE hp0
      (hh.mono (regionK_subset_D0 hK)) hh
      (iteratedFDerivWithin_subset (regionK_subset_D0 hK) hs3.2.1
        (garfExact_solution d 2 le_rfl).2.1 hh hpE)
  have e3 := heV (j := 3) (by decide)
  have eg3 := hgV (j := 3) (by decide)
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at e3 eg3
  have bg := (GarfEight.garfEight_sourceBounds d hdabs hp0).2.2.2.2.2.1
  have hsub : E ⊆ D0 := regionK_subset_D0 hK
  have ephi3 := Ria279.ribC3lapse_third_sub hs3.2.1 hs3.2.2.2.2.1 (hge3.mono hsub) hpE
  let denom := Real.sqrt u * Real.sqrt v * v^2
  have hbGar : |partialV D0 (partialV D0 (partialV D0 (GarfExact.phi d))) p| ≤ 1/denom := by
    refine bg.trans_eq ?_
    change u^(-(1:ℝ)/2)*v^(-(5:ℝ)/2) = 1/denom
    rw [show -(5:ℝ)/2 = -(1:ℝ)/2+(-2) by norm_num, Real.rpow_add hv0,
      show -(1:ℝ)/2 = -(1/2:ℝ) by ring,Real.rpow_neg hu0.le,Real.rpow_neg hv0.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,Real.rpow_neg hv0.le,Real.rpow_two]
    dsimp [denom]
    ring
  have huIn1 : -1 ≤ uIn := by rw [abs_of_neg huIn.2] at hUcut; linarith only [hUcut,hUB1]
  have hc1 := (RrChainA.rrP_sourceParameterBounds hn hc).2
  have hdLe : d^2 ≤ c^2 := by
    change ((1-eps)*c)^2 ≤ c^2
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right
      (by nlinarith only [heps.1,heps.2]) (sq_nonneg c)).trans_eq (one_mul _)
  have hx1 : 1 ≤ X := (one_le_div hv0).2 hvu
  have hx : |p.1/p.2| = X := abs_div _ _
  have hgap : 0 ≤ 2-c^2*(c^2+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
  have hGain0 := HW c eps uIn (c^2) hc le_rfl hc1.le heps.1 heps.2 huIn1 p hp u hu0.le le_rfl
  rw [hx] at hGain0
  have hGain : u^2*X^(d^2) ≤ W := calc
    _ ≤ u^2*X^(c^2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hdLe) (sq_nonneg _)
    _ ≤ _ := hGain0.trans (mul_le_of_le_one_right hW.le
      (Real.rpow_le_one (abs_nonneg _) (hUcut.trans hUB1) hgap))
  have hfactor : u^(d^2+1)*v^(-d^2-2) =
      (u^2*X^(d^2))*(Real.sqrt v/Real.sqrt u)/denom := by
    have huRoot := Real.sqrt_pos.2 hu0
    have hvRoot := Real.sqrt_pos.2 hv0
    have hsq := Real.sq_sqrt hu0.le
    rw [show X = u/v from rfl,Real.div_rpow hu0.le hv0.le,
      Real.rpow_add hu0,Real.rpow_one,show -d^2-2 = -(d^2+2) by ring,
      Real.rpow_neg hv0.le,Real.rpow_add hv0,Real.rpow_two]
    dsimp only [denom]
    field_simp [hu0.ne',hv0.ne',huRoot.ne',hvRoot.ne',(Real.rpow_pos_of_pos hv0 (d^2)).ne']
    ring_nf
    rw [hsq]
  have hb3 : |partialV E (partialV E (partialV E (fun q => phi q-GarfExact.phi d q))) p| ≤ B*W/denom := by
    have hh := H4.2.1 p hpE
    change _ ≤ B*u^(d^2+1)*v^(-d^2-2) at hh
    have hratio : Real.sqrt v/Real.sqrt u ≤ 1 :=
      (div_le_one (Real.sqrt_pos.2 hu0)).2 (Real.sqrt_le_sqrt hvu)
    calc
      _ ≤ B*(u^(d^2+1)*v^(-d^2-2)) := hh.trans_eq (by ring)
      _ = B*((u^2*X^(d^2))*(Real.sqrt v/Real.sqrt u))/denom := by rw [hfactor]; ring
      _ ≤ B*(W*1)/denom := by gcongr
      _ = _ := by ring
  have h := abs_add_le (partialV E (partialV E (partialV E (fun q => phi q-GarfExact.phi d q))) p)
    (partialV E (partialV E (partialV E (GarfExact.phi d))) p)
  rw [ephi3,sub_add_cancel,eg3] at h
  rw [ephi3,eg3] at hb3
  rw [e3]
  exact h.trans ((add_le_add hb3 hbGar).trans_eq (by ring))

end CriticalCollapse.RiEps
