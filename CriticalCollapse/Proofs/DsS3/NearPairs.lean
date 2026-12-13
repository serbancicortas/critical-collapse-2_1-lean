module

public import CriticalCollapse.Proofs.DsS3.Modulus
public import CriticalCollapse.Proofs.DsS3.Geometry

/-! # Near-pair estimates for C3X-DS
Source: L.246–268. Numerical bounds on the input
are intermediate norm bounds; the final theorem instantiates them from the landed Z carrier.
-/

@[expose] public section
namespace CriticalCollapse.DsS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.SideS3
  CriticalCollapse.ZClass CriticalCollapse.D1K0

/-- Graph node C3X-DS (L.259, L.265): the uniform first-order radial bound,
written for any numerical sup bound on the source data. -/
lemma firstPartial_radial_bound {t₀ δ M : ℝ} (hδ : 0 < δ) (isS radial : Bool)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (sideTriangle t₀ δ))
    (hM : ∀ q ∈ sideTriangle t₀ δ, |G q| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G) p| ≤ (4/3)*p.1*M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM p hp)
  have hnorm : sideC0Norm t₀ δ G ≤ M := by
    apply csSup_le
    · exact ⟨|G p|,p,hp,rfl⟩
    · rintro a ⟨q,hq,rfl⟩
      exact hM q hq
  have hs := (gtCtS3a_oneDerivative hG).2 p hp
  change |partialV (sideTriangle t₀ δ) (sideS G) p| ≤ _ ∧
    |partialU (sideTriangle t₀ δ) (sideS G) p| ≤ _ at hs
  have hd := gtCtD1_k0_firstOrderBound t₀ hδ hG hM hp
  cases isS <;> cases radial <;> simp only [firstPartial,sideOperator,Bool.false_eq_true,ite_false,ite_true]
  · nlinarith [mul_nonneg hp.1 hM0]
  · nlinarith [mul_nonneg hp.1 hM0]
  · exact hs.1.trans (mul_le_mul_of_nonneg_left hnorm (by nlinarith [hp.1]))
  · exact hs.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hnorm hp.1,mul_nonneg hp.1 hM0])

/-- Graph node C3X-DS (L.259): the explicit first formula has the same radial bound. -/
lemma firstFormula_radial_bound {ρ t M : ℝ} (hρ : 0 < ρ) (isS radial : Bool)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (sideTriangle (t-ρ) (2*ρ)))
    (hM : ∀ q ∈ sideTriangle (t-ρ) (2*ρ), |G q| ≤ M) :
    |firstFormula isS radial G (ρ,t)| ≤ (4/3)*ρ*M := by
  have hp : (ρ,t) ∈ sideTriangle (t-ρ) (2*ρ) :=
    ⟨hρ.le,by linarith,by linarith,by linarith⟩
  rw [← firstPartial_eq_formula (by positivity : 0 < 2*ρ) isS radial hG hp]
  exact firstPartial_radial_bound (by positivity) isS radial hG hM hp

/-- Graph node C3X-DS (L.246–263), intermediate estimate from the input's
sup, β and weighted moduli: near ordered pairs obey the common bound with
coefficient 10 in front of `√R d^α(g+w)` and `4/3` in front of `dM`. -/
theorem firstFormula_near_ordered_of_bounds {t₀ δ ρ R t T α M g w : ℝ}
    (hα : 1/2 < α) (hα1 : α < 1) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (isS radial : Bool) {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (sideTriangle t₀ δ))
    (hM : ∀ q ∈ sideTriangle t₀ δ, |G q| ≤ M)
    (hHold : ∀ x ∈ sideTriangle t₀ δ, ∀ y ∈ sideTriangle t₀ δ,
      |G x-G y| ≤ g*zDist x y^(α-1/2))
    (hWeight : ∀ x ∈ sideTriangle t₀ δ, ∀ y ∈ sideTriangle t₀ δ,
      0 < zDist x y → zDist x y ≤ x.1/2 →
      sqrt x.1*|G x-G y| ≤ w*zDist x y^α)
    (hx : (ρ,t) ∈ sideTriangle t₀ δ) (hy : (R,T) ∈ sideTriangle t₀ δ)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hd : 0 < zDist (ρ,t) (R,T))
    (hnear : zDist (ρ,t) (R,T) ≤ R/2) :
    |firstFormula isS radial G (R,T)-firstFormula isS radial G (ρ,t)| ≤
      10*sqrt R*zDist (ρ,t) (R,T)^α*(g+w)+(4/3)*zDist (ρ,t) (R,T)*M := by
  let d := zDist (ρ,t) (R,T)
  let l := R/ρ
  let c := T-l*t
  have hl1 : 1 ≤ l := (one_le_div hρ).2 hρR
  have hl : 0 < l := lt_of_lt_of_le zero_lt_one hl1
  have hlρ : l*ρ = R := by dsimp [l]; field_simp
  have hct : c+l*t = T := by dsimp [c]; ring
  have hrad : R-ρ ≤ d := by
    have h := abs_fst_sub_le_zDist (ρ,t) (R,T)
    dsimp only at h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hρR)] at h
    exact h
  have hl2 : l ≤ 2 := (div_le_iff₀ hρ).2 (by linarith)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ hx)
  have hlocal := hG.mono (past_subset_triangle hx)
  have hmap : MapsTo (affinePoint l c) (sideTriangle (t-ρ) (2*ρ)) (sideTriangle t₀ δ) := by
    intro q hq
    apply past_subset_triangle hy
    simpa only [hlρ,hct] using affinePoint_past hl.le (c := c) hq
  have hA : ContinuousOn (affineInput l c G) (sideTriangle (t-ρ) (2*ρ)) :=
    hG.comp (by fun_prop) hmap
  let H : ℝ × ℝ → ℝ := fun q => affineInput l c G q-G q
  have hH : ContinuousOn H (sideTriangle (t-ρ) (2*ρ)) := hA.sub hlocal
  have hdisp (q : ℝ × ℝ) (hq : q ∈ sideTriangle (t-ρ) (2*ρ)) :
      zDist (affinePoint l c q) q ≤ 2*d := zDist_affine_comparison hρ hρR hq
  have hsmall : ∀ q ∈ sideTriangle (t-ρ) (2*ρ), |H q| ≤ g*(2*d)^(α-1/2) := by
    intro q hq
    calc
      _ ≤ g*zDist (affinePoint l c q) q^(α-1/2) :=
        hHold _ (hmap hq) _ (past_subset_triangle hx hq)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zDist_nonneg _ _) (hdisp q hq) (by linarith)) hg
  have hlarge : ∀ q ∈ sideTriangle (t-ρ) (2*ρ), 2*(2*d) ≤ q.1 →
      |H q| ≤ w*q.1^(-(1/2:ℝ))*(2*d)^α := by
    intro q hq hqρ
    have hσ : 0 < q.1 := by linarith
    by_cases he : q = affinePoint l c q
    · have hHz : H q = 0 := by change G (affinePoint l c q)-G q = 0; rw [← he]; ring
      rw [hHz,abs_zero]
      positivity
    have hdist : zDist q (affinePoint l c q) ≤ 2*d := by
      rw [zDist_comm]
      exact hdisp q hq
    have hb := hWeight q (past_subset_triangle hx hq) _ (hmap hq) (zDist_pos he)
      (by linarith)
    have habs : |G q-G (affinePoint l c q)| = |H q| := abs_sub_comm _ _
    rw [habs] at hb
    have hb' : sqrt q.1*|H q| ≤ w*(2*d)^α := hb.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zDist_nonneg _ _) hdist (by linarith)) hw)
    rw [Real.rpow_neg hσ.le,← Real.sqrt_eq_rpow]
    calc
      _ = (sqrt q.1*|H q|)/sqrt q.1 := by field_simp
      _ ≤ (w*(2*d)^α)/sqrt q.1 := by gcongr
      _ = _ := by ring
  have hmod := firstFormula_modulus_of_slice_bounds hρ (by positivity : 0 < 2*d)
    hg hw isS radial hH hsmall hlarge
  have hsub := firstFormula_sub_local hρ isS radial hA hlocal
  have hcov := firstFormula_affine hl hρ.le isS radial G t c
  rw [hlρ,hct] at hcov
  have hbase := firstFormula_radial_bound hρ isS radial hlocal
    (fun q hq => hM q (past_subset_triangle hx hq))
  have hid : firstFormula isS radial G (R,T)-firstFormula isS radial G (ρ,t) =
      l*firstFormula isS radial H (ρ,t)+(l-1)*firstFormula isS radial G (ρ,t) := by
    rw [hcov]
    change _ = l*firstFormula isS radial (fun q => affineInput l c G q-G q) (ρ,t)+_
    rw [hsub]
    ring
  have hlS : l*sqrt ρ ≤ (3/2)*sqrt R := by
    have hsq : (l*sqrt ρ)^2 = l*R := by
      rw [mul_pow,Real.sq_sqrt hρ.le]
      calc l^2*ρ = l*(l*ρ) := by ring
           _ = _ := by rw [hlρ]
    nlinarith [Real.sq_sqrt hy.1,Real.sqrt_nonneg R,
      mul_nonneg hl.le (Real.sqrt_nonneg ρ),mul_le_mul_of_nonneg_right hl2 hy.1]
  have hpow : (2*d)^α ≤ 2*d^α := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hd.le]
    have h2 : (2:ℝ)^α ≤ 2 := by
      calc _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
           _ = _ := Real.rpow_one _
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hd.le _)
  rw [hid]
  calc
    _ ≤ |l*firstFormula isS radial H (ρ,t)|+|(l-1)*firstFormula isS radial G (ρ,t)| := abs_add_le _ _
    _ = l*|firstFormula isS radial H (ρ,t)|+(l-1)*|firstFormula isS radial G (ρ,t)| := by
      rw [abs_mul,abs_mul,abs_of_pos hl,abs_of_nonneg (by linarith : 0 ≤ l-1)]
    _ ≤ l*((10/3)*sqrt ρ*(2*d)^α*(g+w))+(l-1)*((4/3)*ρ*M) := by gcongr
    _ = (10/3)*(l*sqrt ρ)*(2*d)^α*(g+w)+(4/3)*((l-1)*ρ)*M := by ring
    _ ≤ (10/3)*((3/2)*sqrt R)*(2*d^α)*(g+w)+(4/3)*d*M := by
      gcongr
      · nlinarith [hlρ]
    _ = _ := by ring

/-- Graph node C3X-DS (L.261–263): the near-pair estimate for the actual
within-triangle first partials, in either ordering of the two radii. -/
theorem firstPartial_near_of_bounds {t₀ δ α M g w : ℝ} (hδ : 0 < δ)
    (hα : 1/2 < α) (hα1 : α < 1) (hg : 0 ≤ g) (hw : 0 ≤ w)
    (isS radial : Bool) {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (sideTriangle t₀ δ))
    (hM : ∀ q ∈ sideTriangle t₀ δ, |G q| ≤ M)
    (hHold : ∀ x ∈ sideTriangle t₀ δ, ∀ y ∈ sideTriangle t₀ δ,
      |G x-G y| ≤ g*zDist x y^(α-1/2))
    (hWeight : ∀ x ∈ sideTriangle t₀ δ, ∀ y ∈ sideTriangle t₀ δ,
      0 < zDist x y → zDist x y ≤ x.1/2 →
      sqrt x.1*|G x-G y| ≤ w*zDist x y^α)
    {x y : ℝ × ℝ} (hx : x ∈ sideTriangle t₀ δ) (hy : y ∈ sideTriangle t₀ δ)
    (hd : 0 < zDist x y) (hnear : zDist x y ≤ max x.1 y.1/2) :
    |firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G) x-
        firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G) y| ≤
      10*sqrt (max x.1 y.1)*zDist x y^α*(g+w)+(4/3)*zDist x y*M := by
  rw [firstPartial_eq_formula hδ isS radial hG hx,firstPartial_eq_formula hδ isS radial hG hy]
  rcases x with ⟨ρ,t⟩
  rcases y with ⟨R,T⟩
  dsimp only at hnear ⊢
  have hr := abs_fst_sub_le_zDist (ρ,t) (R,T)
  dsimp only at hr
  by_cases hρR : ρ ≤ R
  · rw [max_eq_right hρR] at hnear ⊢
    have hρ : 0 < ρ := by
      have hlow := (abs_le.mp hr).1
      linarith
    rw [abs_sub_comm]
    exact firstFormula_near_ordered_of_bounds hα hα1 hg hw isS radial hG hM hHold hWeight
      hx hy hρ hρR hd hnear
  · have hRρ : R ≤ ρ := le_of_lt (lt_of_not_ge hρR)
    rw [max_eq_left hRρ] at hnear ⊢
    have hR : 0 < R := by
      have hhi := (abs_le.mp hr).2
      linarith
    have hds : 0 < zDist (R,T) (ρ,t) := by rwa [zDist_comm]
    have hns : zDist (R,T) (ρ,t) ≤ ρ/2 := by rwa [zDist_comm]
    have hb := firstFormula_near_ordered_of_bounds hα hα1 hg hw isS radial hG hM hHold hWeight
      hy hx hR hRρ hds hns
    rwa [zDist_comm (R,T) (ρ,t)] at hb

end CriticalCollapse.DsS3
