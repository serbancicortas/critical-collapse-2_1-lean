module

public import CriticalCollapse.Proofs.RiEps.EpsilonBeforeCharacteristic
public import CriticalCollapse.Proofs.C3Fwd.NormalJetLimits
public import CriticalCollapse.Proofs.Ria279.C3LapseIdentityFive
public import CriticalCollapse.Proofs.GarfEight.Bounds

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

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2–5.3), outgoing rows before
the prescribed characteristic. The fixed-parameter Region I estimates
supply the scalar and radius jets through order three after uniqueness
identifies each epsilon jet with its shifted centre solution. -/
theorem rieBC3_outgoingWeights_beforeCEps {n : ℕ} {Lambda : ℝ}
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
        (1/4 ≤ partialV D rE p ∧ partialV D rE p ≤ 3/4) ∧
        |partialV D phiE p| ≤ C/|p.2| ∧
        |partialV D (partialV D phiE) p| ≤ C/|p.2|^2 ∧
        |partialV D (partialV D (partialV D phiE)) p| ≤ C/|p.2|^3 ∧
        |partialV D (partialV D rE) p| ≤ C/|p.2|^2 ∧
        |partialV D (partialV D (partialV D rE)) p| ≤ C/|p.2|^3 := by
  obtain ⟨UT,hUT,CT,hCT,HT⟩ := rieBC3_intrinsic_beforeCEps hn hLambda
  obtain ⟨_,_,B,hB,UB,hUB,hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hLambda
  let U := min UT UB
  let C := CT+B+1
  have hBC : B ≤ C := by dsimp [C]; linarith only [hCT]
  have hBTC : B+1 ≤ C := by dsimp [C]; linarith only [hCT]
  have hCTC : CT ≤ C := by dsimp [C]; linarith only [hB]
  refine ⟨U,⟨lt_min hUT.1 hUB,(min_le_right _ _).trans hUB1⟩,C,by dsimp [C]; positivity,?_⟩
  intro c hc uIn huIn eps heps a d D OE rE phiE he hdE p hp hpstrict hp_a
  let K := curveCoeffEps c Lambda eps
  let E := regionK (d^2) K uIn
  have huT : uIn ∈ Ico (-UT) (0 : ℝ) := ⟨by
    have hh : U ≤ UT := min_le_left _ _
    linarith only [huIn.1,hh],huIn.2⟩
  obtain ⟨O,r,phi,hs,hd,H⟩ := HT c hc uIn huT eps heps
  obtain ⟨hPhi,hR,hpRange,_,hphiV⟩ := H he hdE p hp hpstrict hp_a
  have hpar := Ria279.r63b3srcClipped_epsParameters8 hn hLambda hc heps.1.le heps.2
  have hbox := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hpar
  have hd20 : 0 < d^2 := by linarith only [hbox.1]
  have hd1 : d^2 ≤ 1 := hbox.2.1.le
  have hdabs : |d| ≤ 1 := by nlinarith only [sq_abs d,hd1,abs_nonneg d]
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
  have hu1 : u ≤ 1 := by
    have hUU : U ≤ 1 := (min_le_right UT UB).trans hUB1
    dsimp only [u]
    rw [abs_of_neg hu]
    linarith only [huIn.1,hUU,hpE.1]
  have hv1 := hvu.trans hu1
  have hX : 1 ≤ X := (one_le_div hv0).2 hvu
  have hXv : X ≤ v⁻¹ := by rw [← one_div]; exact div_le_div_of_nonneg_right hu1 hv0.le
  have hXdv : X^(d^2) ≤ v⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le hX hd1).trans (by rwa [Real.rpow_one])
  have hUcut : |uIn| ≤ UB := by
    rw [abs_of_neg huIn.2]
    have hh : U ≤ UB := min_le_right _ _
    linarith only [huIn.1,hh]
  have hs3 := hs 3 (by decide)
  obtain ⟨_,_,H2,H3,H4,_⟩ := HB d K uIn hpar huIn.2 hUcut O r phi (hs 2 le_rfl) hd
  have hr := (hd.1 p hpE).1
  have hr1 : r p ≤ 1 := by
    have hh := (H2.1 p hpE).1.2.2.2.2.2.1
    change r p ≤ 3*(p.2-p.1)/4 at hh
    have hh' : r p ≤ u := by dsimp [u]; rw [abs_of_neg hu]; linarith only [hh,hu,hv]
    exact hh'.trans hu1
  have heV {j : ℕ} (hj : j ≤ 3) : ((partialV D)^[j] phiE) p = ((partialV E)^[j] phi) p := by
    have hle : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    exact outgoingJet_eq_of_frechet he.2.1 hs3.2.1 hp hpE
      (he.2.2.2.2.1.of_le hle) (hs3.2.2.2.2.1.of_le hle) (hPhi j hj).2
  have heR {j : ℕ} (hj : j ≤ 4) : ((partialV D)^[j] rE) p = ((partialV E)^[j] r) p := by
    have hle : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    exact outgoingJet_eq_of_frechet he.2.1 hs3.2.1 hp hpE
      (he.2.2.2.1.of_le hle) (hs3.2.2.2.1.of_le hle) (hR j hj)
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
  have e2 := heV (j := 2) (by decide)
  have e3 := heV (j := 3) (by decide)
  have er2 := heR (j := 2) (by decide)
  have er3 := heR (j := 3) (by decide)
  have eg2 := hgV (j := 2) (by decide)
  have eg3 := hgV (j := 3) (by decide)
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at e2 e3 er2 er3 eg2 eg3
  have bg := GarfEight.garfEight_sourceBounds d hdabs hp0
  have hsub : E ⊆ D0 := regionK_subset_D0 hK
  have ephi2 := Ria279.ribLapse2_second_sub hs3.2.1
    (hs3.2.2.2.2.1.of_le (by norm_num)) ((hge3.of_le (by norm_num)).mono hsub) hpE
  have ephi3 := Ria279.ribC3lapse_third_sub hs3.2.1 hs3.2.2.2.2.1 (hge3.mono hsub) hpE
  have hw2 : u^(-(1:ℝ)/2)*v^(-(3:ℝ)/2) ≤ 1/v^2 := by
    calc
      _ ≤ v^(-(1:ℝ)/2)*v^(-(3:ℝ)/2) := by
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hv0 hvu (by norm_num)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hv0]; norm_num [Real.rpow_neg,Real.rpow_two,one_div]
  have hw3 : u^(-(1:ℝ)/2)*v^(-(5:ℝ)/2) ≤ 1/v^3 := by
    calc
      _ ≤ v^(-(1:ℝ)/2)*v^(-(5:ℝ)/2) := by
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hv0 hvu (by norm_num)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hv0]; norm_num [Real.rpow_neg,Real.rpow_natCast,one_div]
  have hb2 : |partialV E (partialV E (fun q => phi q-GarfExact.phi d q)) p| ≤ B/v^2 := by
    have hh := (H2.2.2.1 p hpE).2.2.1
    change _ ≤ B*r p*u^(d^2)*v^(-d^2-1) at hh
    refine hh.trans ?_
    have hup : u^(d^2) ≤ 1 := Real.rpow_le_one hu0.le hu1 hd20.le
    have hvp : v^(-d^2-1) ≤ 1/v^2 := by
      have h := Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (show -(2:ℝ) ≤ -d^2-1 by linarith only [hd1])
      simpa only [Real.rpow_neg hv0.le,Real.rpow_two,one_div] using h
    calc
      _ ≤ B*1*1*(1/v^2) := by gcongr
      _ = _ := by ring
  have hb3 : |partialV E (partialV E (partialV E (fun q => phi q-GarfExact.phi d q))) p| ≤ B/v^3 := by
    have hh := H4.2.1 p hpE
    change _ ≤ B*u^(d^2+1)*v^(-d^2-2) at hh
    refine hh.trans ?_
    have hup : u^(d^2+1) ≤ 1 := Real.rpow_le_one hu0.le hu1 (by positivity)
    have hvp : v^(-d^2-2) ≤ 1/v^3 := by
      have h := Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (show -(3:ℝ) ≤ -d^2-2 by linarith only [hd1])
      rw [Real.rpow_neg hv0.le,show v^(3:ℝ) = v^(3:ℕ) from Real.rpow_natCast v 3] at h
      simpa only [one_div] using h
    calc
      _ ≤ B*1*(1/v^3) := by gcongr
      _ = _ := by ring
  refine ⟨hpRange,?_,?_,?_,?_,?_⟩
  · have hh : |p.1*p.2|^(-(1:ℝ)/2) ≤ 1/v := by
      rw [abs_mul]
      change (u*v)^(-(1:ℝ)/2) ≤ _
      have h := Real.rpow_le_rpow_of_nonpos (show 0 < v*v by positivity)
        (mul_le_mul_of_nonneg_right hvu hv0.le) (show -(1:ℝ)/2 ≤ 0 by norm_num)
      rw [← sq,← Real.rpow_natCast,← Real.rpow_mul hv0.le] at h
      norm_num [Real.rpow_neg_one,one_div] at h ⊢
      exact h
    exact hphiV.trans (by calc
      _ ≤ CT*(1/v) := by gcongr
      _ ≤ C/v := by rw [mul_one_div]; gcongr)
  · have h := abs_add_le (partialV E (partialV E (fun q => phi q-GarfExact.phi d q)) p)
      (partialV E (partialV E (GarfExact.phi d)) p)
    rw [ephi2,sub_add_cancel,eg2] at h
    rw [ephi2,eg2] at hb2
    rw [e2]
    calc
      _ ≤ _ := h
      _ ≤ B/v^2+1/v^2 := add_le_add hb2 (bg.2.2.2.1.trans hw2)
      _ = (B+1)/v^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hBTC (by positivity)
  · have h := abs_add_le (partialV E (partialV E (partialV E (fun q => phi q-GarfExact.phi d q))) p)
      (partialV E (partialV E (partialV E (GarfExact.phi d))) p)
    rw [ephi3,sub_add_cancel,eg3] at h
    rw [ephi3,eg3] at hb3
    rw [e3]
    calc
      _ ≤ _ := h
      _ ≤ B/v^3+1/v^3 := add_le_add hb3 (bg.2.2.2.2.2.1.trans hw3)
      _ = (B+1)/v^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hBTC (by positivity)
  · rw [er2]
    have hh := (H2.2.1 p hpE).2.2.2.2
    change _ ≤ B*r p*X^(d^2+1) at hh
    rw [Real.rpow_add (by positivity : 0 < X),Real.rpow_one] at hh
    calc
      _ ≤ B*r p*(X^(d^2)*X) := hh
      _ ≤ B*1*(v⁻¹*v⁻¹) := by gcongr
      _ = B/v^2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hBC (by positivity)
  · rw [er3]
    have hh := (H3 p hpE).2.2.2.2.2.2.1
    change _ ≤ B*u^(d^2+2)*v^(-d^2-2) at hh
    have hup : u^(d^2+2) ≤ 1 := Real.rpow_le_one hu0.le hu1 (by positivity)
    have hvp : v^(-d^2-2) ≤ 1/v^3 := by
      have h := Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (show -(3:ℝ) ≤ -d^2-2 by linarith only [hd1])
      rw [Real.rpow_neg hv0.le,show v^(3:ℝ) = v^(3:ℕ) from Real.rpow_natCast v 3] at h
      simpa only [one_div] using h
    calc
      _ ≤ B*u^(d^2+2)*v^(-d^2-2) := hh
      _ ≤ B*1*(1/v^3) := by gcongr
      _ = B/v^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hBC (by positivity)

end CriticalCollapse.RiEps
