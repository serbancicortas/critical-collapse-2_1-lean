module

public import CriticalCollapse.Proofs.R1fu287.Main
public import CriticalCollapse.Proofs.RiBootR.R1FGar4
public import CriticalCollapse.Proofs.GarfProv.Bounds
public import CriticalCollapse.Proofs.GarfProv.Solves
public import CriticalCollapse.Proofs.Ria279.OwnerGeometrySeven
public import CriticalCollapse.Proofs.Ria279.OwnerCalculusSeven
public import CriticalCollapse.Proofs.Ria279.C3RadiusIdentity
public import CriticalCollapse.Proofs.Ria279.F2Products
public import CriticalCollapse.Proofs.Ria279.C3LapseIdentityFive

@[expose] public section
namespace CriticalCollapse.Ri4293

open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-!
# Fourth-order Region I bounds (`R1F-RI4c#garfinkle-size`, `R1F-RI4`)

Formalizes §2.1a (`#garfinkle-size`, L.131–135; proof
L.89–93) and §2.1 (`R1F-RI4`, L.51; proof L.64–115).
-/

/-- Coordinate and `ε(u,v) ≤ K^{-c²}` bounds on `regionI c Λ uIn` under `R1F-U` smallness. -/
lemma regionI_fourth_coords {Λ c uIn : ℝ} (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1)
    (huIn : uIn ∈ Set.Ico (-R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂) 0)
    {p : ℝ × ℝ} (hp : p ∈ regionI c Λ uIn) :
    p.1 < 0 ∧ p.2 < 0 ∧ |p.2| ≤ |p.1| ∧ |p.1| ≤ 1 ∧
    |p.1| ≤ R1fu287.r1fU_U3 Λ hΛ c hc₁ hc₂ ∧
    R1fu287.r1fK c |Λ| * |p.1| ^ (c ^ 2 + 2) ≤ |p.2| ∧
    |p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2) ≤ (R1fu287.r1fK c |Λ|) ^ (-c ^ 2) := by
  have hd : 0 < c ^ 2 := by linarith only [hc₁]
  have hK : 0 < R1fu287.r1fK c |Λ| := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
  have hsp := R1fu287.r1fU_U3_spec hΛ hc₁ hc₂
  have hco := R1fu287.regionI_smallness_coords hΛ hd hsp.1 hsp.2.1 hsp.2.2.2.1 huIn
  obtain ⟨hu, hv, hvu, huuIn, hu1⟩ := hco.2.2.2 p hp
  have huU3 : |p.1| ≤ R1fu287.r1fU_U3 Λ hΛ c hc₁ hc₂ := by
    have hUF := (R1fu287.r1fUFOf_props hsp.1 hsp.2.1).2.1
    exact huuIn.trans (hco.2.1.trans hUF.le)
  have hpK : p ∈ regionK (c ^ 2) (R1fu287.r1fK c |Λ|) uIn := by
    rwa [← R1fu287.regionI_eq_regionK_r1fK hd]
  have hcurve : R1fu287.r1fK c |Λ| * |p.1| ^ (c ^ 2 + 2) ≤ |p.2| := by
    rw [abs_of_neg hv]
    linarith [hpK.2.2.2]
  have hweight : |p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2) ≤ (R1fu287.r1fK c |Λ|) ^ (-c ^ 2) := by
    have he := riaEs_region_weight (sq_nonneg c) hK hpK
    have hα : 2 - c ^ 2 * (c ^ 2 + 1) ≥ 0 := by
      have : c ^ 2 * (c ^ 2 + 1) ≤ 2 := by nlinarith only [hc₁, hc₂]
      linarith only [this]
    have hpow : |p.1| ^ (2 - c ^ 2 * (c ^ 2 + 1)) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) hu1 hα
    calc
      |p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)
          ≤ (R1fu287.r1fK c |Λ|) ^ (-c ^ 2) * |p.1| ^ (2 - c ^ 2 * (c ^ 2 + 1)) := he
      _ ≤ (R1fu287.r1fK c |Λ|) ^ (-c ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hK.le _)
      _ = (R1fu287.r1fK c |Λ|) ^ (-c ^ 2) := mul_one _
  exact ⟨hu, hv, hvu, hu1, huU3, hcurve, hweight⟩

/-- Algebraic weight bound: `|u|^{c² + 1} |v|^{-c²} ≤ K^{-c²} |u|^{-1/2} |v|^{-1/2}`
when `|v| ≤ |u|` and `|u|² (|u|/|v|)^{c²} ≤ K^{-c²}`. -/
lemma weight_b5_first {u v c K : ℝ} (hu : 0 < |u|) (hv : 0 < |v|) (hvu : |v| ≤ |u|)
    (hε : |u| ^ 2 * (|u| / |v|) ^ (c ^ 2) ≤ K ^ (-c ^ 2)) :
    |u| ^ (c ^ 2 + 1) * |v| ^ (-c ^ 2) ≤
      K ^ (-c ^ 2) * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by
  have hratio : (|v| / |u|) ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hv.le hu.le) ((div_le_one hu).mpr hvu) (by norm_num)
  have hu_pow : |u| ^ (c ^ 2 + 1) =
      |u| ^ (2 : ℝ) * (|u| ^ (c ^ 2) * (|u| ^ (-(1 / 2 : ℝ)) * |u| ^ (-(1 / 2 : ℝ)))) := by
    rw [← Real.rpow_add hu, ← Real.rpow_add hu, ← Real.rpow_add hu]
    congr 1; ring
  have hv_pow : |v| ^ (-c ^ 2) =
      (|v| ^ (c ^ 2))⁻¹ * (|v| ^ (1 / 2 : ℝ) * |v| ^ (-(1 / 2 : ℝ))) := by
    rw [← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero, mul_one, Real.rpow_neg hv.le]
  have hu_inv : (|u| ^ (1 / 2 : ℝ))⁻¹ = |u| ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg hu.le _).symm
  have hid : |u| ^ (c ^ 2 + 1) * |v| ^ (-c ^ 2) =
      (|u| ^ 2 * (|u| / |v|) ^ (c ^ 2)) * (|v| / |u|) ^ (1 / 2 : ℝ) *
        (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by
    rw [Real.div_rpow hu.le hv.le, Real.div_rpow hv.le hu.le, div_eq_mul_inv, div_eq_mul_inv,
      hu_inv, hu_pow, hv_pow, Real.rpow_two]
    ring
  rw [hid]
  have hε_nonneg : 0 ≤ |u| ^ 2 * (|u| / |v|) ^ (c ^ 2) := by positivity
  have h12 : (|u| ^ 2 * (|u| / |v|) ^ (c ^ 2)) * (|v| / |u|) ^ (1 / 2 : ℝ) ≤ K ^ (-c ^ 2) * 1 :=
    mul_le_mul hε hratio (by positivity) (hε_nonneg.trans hε)
  calc
    (|u| ^ 2 * (|u| / |v|) ^ (c ^ 2)) * (|v| / |u|) ^ (1 / 2 : ℝ) *
        (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ)))
        ≤ (K ^ (-c ^ 2) * 1) * (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = _ := by rw [mul_one]

/-- Algebraic weight bound for `|u|^{e₁}` against `|u|^{-1/2} |v|^{-1/2}`. -/
lemma weight_e1_phi {u v e₁ : ℝ} (hu : 0 < |u|) (hv : 0 < |v|)
    (hvu : |v| ≤ |u|) (hu1 : |u| ≤ 1) (he₁ : 0 < e₁) :
    |u| ^ e₁ ≤ |u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ)) := by
  have hu_pow : |u| ^ (e₁ + 1 / 2) ≤ 1 := Real.rpow_le_one hu.le hu1 (by linarith only [he₁])
  have hv_pow : |v| ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hv.le (hvu.trans hu1) (by norm_num)
  have hprod : |u| ^ (e₁ + 1 / 2) * |v| ^ (1 / 2 : ℝ) ≤ 1 := by
    calc
      |u| ^ (e₁ + 1 / 2) * |v| ^ (1 / 2 : ℝ) ≤ 1 * 1 :=
        mul_le_mul hu_pow hv_pow (by positivity) (by norm_num)
      _ = 1 := mul_one 1
  have hid : |u| ^ e₁ = (|u| ^ (e₁ + 1 / 2) * |v| ^ (1 / 2 : ℝ)) *
      (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by
    have h1 : |u| ^ (e₁ + 1 / 2) * |u| ^ (-(1 / 2 : ℝ)) = |u| ^ e₁ := by
      rw [← Real.rpow_add hu]; congr 1; ring
    have h2 : |v| ^ (1 / 2 : ℝ) * |v| ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero]
    calc
      |u| ^ e₁ = |u| ^ e₁ * 1 := (mul_one _).symm
      _ = (|u| ^ (e₁ + 1 / 2) * |u| ^ (-(1 / 2 : ℝ))) * (|v| ^ (1 / 2 : ℝ) * |v| ^ (-(1 / 2 : ℝ))) := by
          rw [h1, h2]
      _ = (|u| ^ (e₁ + 1 / 2) * |v| ^ (1 / 2 : ℝ)) *
            (|u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ))) := by ring
  rw [hid]
  exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans_eq (one_mul _)

/-- Algebraic weight bound for `|u|^{e₁ + 1/2} / |v|^{1/2} ≤ |v|^{-1}`. -/
lemma weight_b6_lapse {u v e₁ : ℝ} (hu : 0 < |u|) (hv : 0 < |v|)
    (hvu : |v| ≤ |u|) (hu1 : |u| ≤ 1) (he₁ : 0 < e₁) :
    |u| ^ (e₁ + 1 / 2) / |v| ^ (1 / 2 : ℝ) ≤ |v| ^ (-1 : ℝ) := by
  have hu_pow : |u| ^ (e₁ + 1 / 2) ≤ 1 := Real.rpow_le_one hu.le hu1 (by linarith only [he₁])
  have hv_pow : |v| ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hv.le (hvu.trans hu1) (by norm_num)
  have hprod : |u| ^ (e₁ + 1 / 2) * |v| ^ (1 / 2 : ℝ) ≤ 1 := by
    calc
      |u| ^ (e₁ + 1 / 2) * |v| ^ (1 / 2 : ℝ) ≤ 1 * 1 :=
        mul_le_mul hu_pow hv_pow (by positivity) (by norm_num)
      _ = 1 := mul_one 1
  have hid : |u| ^ (e₁ + 1 / 2) / |v| ^ (1 / 2 : ℝ) =
      (|u| ^ (e₁ + 1 / 2) * |v| ^ (1 / 2 : ℝ)) * |v| ^ (-1 : ℝ) := by
    rw [Real.rpow_neg hv.le, Real.rpow_one, div_eq_mul_inv]
    have hsq : |v| ^ (1 / 2 : ℝ) * |v|⁻¹ = (|v| ^ (1 / 2 : ℝ))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc
        (|v| ^ (1 / 2 : ℝ) * |v|⁻¹) * |v| ^ (1 / 2 : ℝ)
            = (|v| ^ (1 / 2 : ℝ) * |v| ^ (1 / 2 : ℝ)) * |v|⁻¹ := by ring
        _ = |v| * |v|⁻¹ := by
            rw [← Real.rpow_add hv, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
        _ = 1 := mul_inv_cancel₀ hv.ne'
    rw [mul_assoc, hsq]
  rw [hid]
  exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans_eq (one_mul _)

/-- Algebraic weight bound for `(|u|/|v|)^{c² + 1} ≤ K^{-c²} |v|^{-2}`. -/
lemma weight_b20_lapse {u v c K : ℝ} (hu : 0 < |u|) (hv : 0 < |v|) (hvu : |v| ≤ |u|)
    (hε : |u| ^ 2 * (|u| / |v|) ^ (c ^ 2) ≤ K ^ (-c ^ 2)) :
    (|u| / |v|) ^ (c ^ 2 + 1) ≤ K ^ (-c ^ 2) * |v| ^ (-2 : ℝ) := by
  have hid : (|u| / |v|) ^ (c ^ 2 + 1) =
      (|u| ^ 2 * (|u| / |v|) ^ (c ^ 2)) * (|v| / |u|) * |v| ^ (-2 : ℝ) := by
    rw [Real.rpow_add (div_pos hu hv), Real.rpow_one, Real.rpow_neg hv.le,
      show (|v| ^ (2 : ℝ))⁻¹ = (|v| ^ 2)⁻¹ by norm_cast]
    field_simp [hu.ne', hv.ne']
  rw [hid]
  have hε_nonneg : 0 ≤ |u| ^ 2 * (|u| / |v|) ^ (c ^ 2) := by positivity
  have h12 : (|u| ^ 2 * (|u| / |v|) ^ (c ^ 2)) * (|v| / |u|) ≤ K ^ (-c ^ 2) * 1 :=
    mul_le_mul hε ((div_le_one hu).mpr hvu) (by positivity) (hε_nonneg.trans hε)
  calc
    (|u| ^ 2 * (|u| / |v|) ^ (c ^ 2)) * (|v| / |u|) * |v| ^ (-2 : ℝ)
        ≤ (K ^ (-c ^ 2) * 1) * |v| ^ (-2 : ℝ) := by gcongr
    _ = _ := by rw [mul_one]

/-- Transfer of the Garfinkle bounds and `R1F-GAR4` `L_G` second-derivative bound to
`R = regionI c Λ uIn` using within-domain derivatives on `R`. -/
lemma garfinkle_bounds_on_regionI {Λ c uIn : ℝ} (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c ^ 2)
    (hc₂ : c ^ 2 < 1) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c ^ 2) (R1fu287.r1fK c |Λ|)) :
    let R := regionI c Λ uIn
    let φG := garfinklePhi c
    let lΩG : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 c q)
    R ⊆ D0 ∧
    UniqueDiffOn ℝ R ∧
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k 0 R (garfinkleOmega2 c) garfinkleR φG) ∧
    (∀ p ∈ R,
      |partialV R φG p| ≤ |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)) ∧
      |partialV R (partialV R φG) p| ≤ |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)) ∧
      |partialV R (partialV R (partialV R φG)) p| ≤
        |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ)) ∧
      |partialV R lΩG p| ≤ |p.2| ^ (-1 : ℝ) ∧
      |partialV R (partialV R lΩG) p| ≤ |p.2| ^ (-2 : ℝ) ∧
      |partialV R (partialV R (partialV R lΩG)) p| ≤ 2 * |p.2| ^ (-3 : ℝ)) := by
  intro R φG lΩG
  have hd : 0 < c ^ 2 := by linarith only [hc₁]
  have hK : 0 < R1fu287.r1fK c |Λ| := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
  have hUD : UniqueDiffOn ℝ R := R1fu287.regionI_uniqueDiffOn hΛ hc₁ hc₂ huIn hcut
  have hsub : R ⊆ D0 := by
    change regionI c Λ uIn ⊆ D0
    rw [R1fu287.regionI_eq_regionK_r1fK hd]
    exact regionK_subset_D0 hK
  have hGsol : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k 0 D0 (garfinkleOmega2 c) garfinkleR φG :=
    (GarfProv.garfinkleSolves_proof c).1
  have hRsol : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k 0 R (garfinkleOmega2 c) garfinkleR φG :=
    fun k hk => Model2.isDoubleNullSolution_mono (hGsol k hk) hsub hUD
  have hφ4 : ContDiffOn ℝ 4 φG D0 := (hGsol 4 (by norm_num)).2.2.2.2.1
  have hΩ4 : ContDiffOn ℝ 4 (garfinkleOmega2 c) D0 := (hGsol 4 (by norm_num)).2.2.1
  have hlΩ4 : ContDiffOn ℝ 4 lΩG D0 :=
    hΩ4.log (fun q hq => ((hGsol 4 (by norm_num)).2.2.2.2.2.1 q hq).ne')
  have hUD0 : UniqueDiffOn ℝ D0 := (hGsol 2 le_rfl).2.1
  have eφ1 : EqOn (partialV R φG) (partialV D0 φG) R := fun q hq =>
    Model2.partialV_subset hsub hUD hq (hφ4.differentiableOn (by norm_num) q (hsub hq))
  have eφ2 : EqOn (partialV R (partialV R φG)) (partialV D0 (partialV D0 φG)) R := fun q hq => by
    rw [partialV_congr eφ1 hq]
    exact Model2.partialV_subset hsub hUD hq
      (differentiableWithinAt_partialV (hφ4.of_le (by norm_num)) hUD0 (hsub hq))
  have eφ3 : EqOn (partialV R (partialV R (partialV R φG)))
      (partialV D0 (partialV D0 (partialV D0 φG))) R := fun q hq => by
    rw [partialV_congr eφ2 hq]
    exact Model2.partialV_subset hsub hUD hq
      (differentiableWithinAt_partialV (contDiffOn_partialV (n := 2) (hφ4.of_le (by norm_num)) hUD0)
        hUD0 (hsub hq))
  have hlΩ_eq : EqOn lΩG (fun q => Real.log (lapse c q)) D0 := fun q hq =>
    congrArg Real.log (GarfProv.lapse_eq c hq)
  have el1 : EqOn (partialV R lΩG) (partialV D0 lΩG) R := fun q hq =>
    Model2.partialV_subset hsub hUD hq (hlΩ4.differentiableOn (by norm_num) q (hsub hq))
  have el2 : EqOn (partialV R (partialV R lΩG)) (partialV D0 (partialV D0 lΩG)) R := fun q hq => by
    rw [partialV_congr el1 hq]
    exact Model2.partialV_subset hsub hUD hq
      (differentiableWithinAt_partialV (hlΩ4.of_le (by norm_num)) hUD0 (hsub hq))
  have el3 : EqOn (partialV R (partialV R (partialV R lΩG)))
      (partialV D0 (partialV D0 (partialV D0 (fun q => Real.log (lapse c q))))) R := fun q hq => by
    have el2' : EqOn (partialV R (partialV R lΩG))
        (partialV D0 (partialV D0 (fun z => Real.log (lapse c z)))) R := fun z hz => by
      rw [el2 hz]
      exact GarfProv.eqOn_partialV (GarfProv.eqOn_partialV hlΩ_eq) (hsub hz)
    rw [partialV_congr el2' hq]
    have hlap4 : ContDiffOn ℝ 4 (fun z => Real.log (lapse c z)) D0 :=
      hlΩ4.congr hlΩ_eq.symm
    exact Model2.partialV_subset hsub hUD hq
      (differentiableWithinAt_partialV (contDiffOn_partialV (n := 2) (hlap4.of_le (by norm_num)) hUD0)
        hUD0 (hsub hq))
  have hgb := GarfProv.garfinkleBounds_proof c
  have hg4 := (RiBootR.r1fGar4 c).1
  have hcabs : |c| ≤ 1 := by nlinarith [abs_nonneg c, sq_abs c, hc₂]
  have hc2_le1 : c ^ 2 ≤ 1 := hc₂.le
  refine ⟨hsub, hUD, hRsol, fun p hp => ?_⟩
  have hp0 : p ∈ D0 := hsub hp
  have hb := hgb p hp0
  have hg := hg4 p hp0
  have hhu : 0 ≤ |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)) := by positivity
  have h1 : |partialV R φG p| ≤ |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)) := by
    rw [eφ1 hp]
    have hsplit : |p.1 * p.2| ^ (-(1 / 2 : ℝ)) =
        |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg p.1) (abs_nonneg p.2)]
    have hb2 := hb.2.1
    rw [hsplit] at hb2
    exact hb2.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcabs hhu)
  have h2 : |partialV R (partialV R φG) p| ≤ |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)) := by
    rw [eφ2 hp]
    exact hb.2.2.2.1.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcabs (by positivity))
  have h3 : |partialV R (partialV R (partialV R φG)) p| ≤
      |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ)) := by
    rw [eφ3 hp]
    exact hb.2.2.2.2.2.1.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcabs (by positivity))
  have h4 : |partialV R lΩG p| ≤ |p.2| ^ (-1 : ℝ) := by
    rw [el1 hp]
    exact hb.2.2.2.2.2.2.1.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc2_le1 (by positivity))
  have h5 : |partialV R (partialV R lΩG) p| ≤ |p.2| ^ (-2 : ℝ) := by
    rw [el2 hp]
    exact hb.2.2.2.2.2.2.2.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc2_le1 (by positivity))
  have h6 : |partialV R (partialV R (partialV R lΩG)) p| ≤ 2 * |p.2| ^ (-3 : ℝ) := by
    rw [el3 hp]
    have hm : 2 * c ^ 2 ≤ 2 := by linarith only [hc2_le1]
    exact hg.2.2.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Graph node `R1F-RI4c#garfinkle-size` (proof L.89–93): under `R1F-U` smallness (`uIn ∈ [-U_F, 0)`), every `C²` centre-data
double-null solution on `regionI c Λ uIn` satisfies the Garfinkle-size bounds for
`k = 1, 2, 3` on `φ` and for `L = ∂_v log Ω²`, `L_v`, `L_vv` with a constant `C(c, |Λ|) > 0`
independent of `uIn` and the point `p`. Uses no B10–B15. -/
theorem r1fRi4c_garfinkleSize (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ) (hc₁ : 3 / 4 ≤ c ^ 2)
    (hc₂ : c ^ 2 < 1) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    ∃ C > 0, ∀ uIn ∈ Set.Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω2 r φ →
        HasCenterData R (phiCenterLog c) Ω2 r φ →
        let L : ℝ × ℝ → ℝ := partialV R (fun q => Real.log (Ω2 q))
        ∀ p ∈ R,
          |partialV R φ p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) ∧
          |partialV R (partialV R φ) p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) ∧
          |partialV R (partialV R (partialV R φ)) p| ≤
            C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ))) ∧
          |L p| ≤ C * |p.2| ^ (-1 : ℝ) ∧
          |partialV R L p| ≤ C * |p.2| ^ (-2 : ℝ) ∧
          |partialV R (partialV R L) p| ≤ C * |p.2| ^ (-3 : ℝ) := by
  intro U_F
  let P1 := Ria279.mainPropositionRegionI_c1_phiEstimates c Λ hΛ hc₁ hc₂
  let P2 := Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hc₁ hc₂
  let P4 := Ria279.mainPropositionRegionI_c2_phiEstimates c Λ hΛ hc₁ hc₂
  let P5 := Ria279.mainPropositionRegionI_c2_lapseEstimates5 c Λ hΛ hc₁ hc₂
  let P7 := Ria279.mainPropositionRegionI_c3_phiEstimates6 c Λ hΛ hc₁ hc₂
  let P8 := Ria279.mainPropositionRegionI_c3_lapseEstimates5 c Λ hΛ hc₁ hc₂
  let Q1 := Classical.choose P1
  let Q2 := Classical.choose P2
  let Q4 := Classical.choose P4
  let Q5 := Classical.choose P5
  let Q7 := Classical.choose P7
  let Q8 := Classical.choose P8
  have hQ1 : 0 < Q1 := (Classical.choose_spec P1).1
  have hQ2 : 0 < Q2 := (Classical.choose_spec P2).1
  have hQ4 : 0 < Q4 := (Classical.choose_spec P4).1
  have hQ5 : 0 < Q5 := (Classical.choose_spec P5).1
  have hQ7 : 0 < Q7 := (Classical.choose_spec P7).1
  have hQ8 : 0 < Q8 := (Classical.choose_spec P8).1
  have H1 := (Classical.choose_spec (Classical.choose_spec P1).2).2
  have H2 := (Classical.choose_spec (Classical.choose_spec P2).2).2
  have H4 := (Classical.choose_spec (Classical.choose_spec P4).2).2
  have H5 := (Classical.choose_spec (Classical.choose_spec P5).2).2
  have H7 := (Classical.choose_spec (Classical.choose_spec P7).2).2
  have H8 := (Classical.choose_spec (Classical.choose_spec P8).2).2
  let K := R1fu287.r1fK c |Λ|
  have hK : 0 < K := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
  let C := max (Q1 * (K ^ (-c ^ 2) + 1) + 1)
    (max (Q4 * K ^ (-c ^ 2) + 1)
      (max (Q7 * K ^ (-c ^ 2) + 1)
        (max (Q2 + 1)
          (max (Q5 * K ^ (-c ^ 2) + 3 / 2) (Q8 * K ^ (-c ^ 2) + 2)))))
  have hC : 0 < C := by
    dsimp only [C]
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro uIn huIn R Ω2 r φ hs hdata L p hp
  have hmem := R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn
  have huB : |uIn| ≤ bootstrapThreshold Λ (c ^ 2) K := hmem.2.2.2.1
  have hu1 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P1) 0 := hmem.2.2.2.2.2.1
  have hu2 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P2) 0 := hmem.2.2.2.2.2.2.1
  have hu4 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P4) 0 := hmem.2.2.2.2.2.2.2.2.1
  have hu5 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P5) 0 := hmem.2.2.2.2.2.2.2.2.2.1
  have hu7 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P7) 0 := hmem.2.2.2.2.2.2.2.2.2.2.2.1
  have hu8 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P8) 0 := hmem.2.2.2.2.2.2.2.2.2.2.2.2
  have hcoords := regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  obtain ⟨hu_neg, hv_neg, hvu, hu1_le, huU3, _, hε⟩ := hcoords
  have hu_pos : 0 < |p.1| := abs_pos.mpr hu_neg.ne
  have hv_pos : 0 < |p.2| := abs_pos.mpr hv_neg.ne
  have hsp := R1fu287.r1fU_U3_spec hΛ hc₁ hc₂
  have hGeo := Ria279.mainPropositionRegionI_geometry7 hΛ hc₁ hc₂ huIn.2 huB hs hdata
  have hall : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R Ω2 r φ := hGeo.1
  have hgarf := garfinkle_bounds_on_regionI hΛ hc₁ hc₂ huIn.2 huB
  obtain ⟨_, hUD, hGsol, hGb⟩ := hgarf
  have hGp := hGb p hp
  have hφ4 : ContDiffOn ℝ 4 φ R := (hall 4 (by norm_num)).2.2.2.2.1
  have hGφ4 : ContDiffOn ℝ 4 (garfinklePhi c) R := (hGsol 4 (by norm_num)).2.2.2.2.1
  have he1 : 0 < 1 + alphaC c / (2 * c ^ 2) - alphaC c :=
    (Ria279.improveA1_exponent hc₁ hc₂).2.1
  have hw_b5 := weight_b5_first hu_pos hv_pos hvu hε
  have hw_e1 := weight_e1_phi hu_pos hv_pos hvu hu1_le he1
  have hw_b6 := weight_b6_lapse hu_pos hv_pos hvu hu1_le he1
  have hw_b20 := weight_b20_lapse hu_pos hv_pos hvu hε
  have h1_est := H1 uIn hu1 Ω2 r φ hs hdata p hp
  have h2_est := H2 uIn hu2 Ω2 r φ hs hdata p hp
  have h4_est := H4 uIn hu4 Ω2 r φ hs hdata p hp
  have h5_est := H5 uIn hu5 Ω2 r φ hs hdata p hp
  have h7_est := H7 uIn hu7 Ω2 r φ hs hdata p hp
  have h8_est := H8 uIn hu8 Ω2 r φ hs hdata p hp
  have hr_le_u : r p ≤ |p.1| := by
    have hr1 := (hGeo.2 p hp).2.2.2.2.2.1
    linarith only [hr1, hvu, hv_pos]
  -- 1. `|∂_v φ|`
  have out_φ1 : |partialV R φ p| ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by
    have hsub : partialV R (fun q => φ q - garfinklePhi c q) p =
        partialV R φ p - partialV R (garfinklePhi c) p :=
      partialV_sub (hUD p hp) (hφ4.differentiableOn (by norm_num) p hp)
        (hGφ4.differentiableOn (by norm_num) p hp)
    have htri : |partialV R φ p| ≤
        |partialV R (fun q => φ q - garfinklePhi c q) p| + |partialV R (garfinklePhi c) p| := by
      rw [hsub]
      simpa using abs_add_le
        (partialV R φ p - partialV R (garfinklePhi c) p) (partialV R (garfinklePhi c) p)
    have hb5 : |partialV R (fun q => φ q - garfinklePhi c q) p| ≤
        Q1 * (K ^ (-c ^ 2) + 1) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by
      have hsum : |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2) +
          |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c) ≤
          (K ^ (-c ^ 2) + 1) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by
        linarith only [hw_b5, hw_e1]
      calc
        |partialV R (fun q => φ q - garfinklePhi c q) p|
            ≤ Q1 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2) +
                |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c)) := h1_est.2.2.2.2
        _ ≤ Q1 * ((K ^ (-c ^ 2) + 1) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsum hQ1.le
        _ = _ := by ring
    have hC1 : Q1 * (K ^ (-c ^ 2) + 1) + 1 ≤ C := le_max_left _ _
    calc
      |partialV R φ p|
          ≤ Q1 * (K ^ (-c ^ 2) + 1) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) +
              |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)) := by linarith only [htri, hb5, hGp.1]
      _ = (Q1 * (K ^ (-c ^ 2) + 1) + 1) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by gcongr
  -- 2. `|∂_v² φ|`
  have out_φ2 : |partialV R (partialV R φ) p| ≤
      C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) := by
    have hsub : partialV R (partialV R (fun q => φ q - garfinklePhi c q)) p =
        partialV R (partialV R φ) p - partialV R (partialV R (garfinklePhi c)) p :=
      Ria279.ribLapse2_second_sub hUD (hφ4.of_le (by norm_num)) (hGφ4.of_le (by norm_num)) hp
    have htri : |partialV R (partialV R φ) p| ≤
        |partialV R (partialV R (fun q => φ q - garfinklePhi c q)) p| +
          |partialV R (partialV R (garfinklePhi c)) p| := by
      rw [hsub]
      simpa using abs_add_le
        (partialV R (partialV R φ) p - partialV R (partialV R (garfinklePhi c)) p)
        (partialV R (partialV R (garfinklePhi c)) p)
    have hw2 : r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1) ≤
        K ^ (-c ^ 2) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) := by
      have h1 : r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1) ≤
          |p.1| * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1) := by gcongr
      have hu_add : |p.1| * |p.1| ^ (c ^ 2) = |p.1| ^ (c ^ 2 + 1) := by
        rw [Real.rpow_add hu_pos, Real.rpow_one, mul_comm]
      have hv_add : |p.2| ^ (-c ^ 2 - 1) = |p.2| ^ (-c ^ 2) * |p.2| ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hv_pos]; congr 1
      have h2 : |p.1| * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1) =
          (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2)) * |p.2| ^ (-1 : ℝ) := by
        rw [hu_add, hv_add]; ring
      have h3 : (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) * |p.2| ^ (-1 : ℝ) =
          |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hv_pos]; congr 2; norm_num
      calc
        r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)
            ≤ (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2)) * |p.2| ^ (-1 : ℝ) := by linarith only [h1, h2]
        _ ≤ (K ^ (-c ^ 2) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)))) * |p.2| ^ (-1 : ℝ) := by
            gcongr
        _ = K ^ (-c ^ 2) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) := by
            rw [mul_assoc, h3]
    have hC4 : Q4 * K ^ (-c ^ 2) + 1 ≤ C :=
      le_max_of_le_right (le_max_left _ _)
    calc
      |partialV R (partialV R φ) p|
          ≤ Q4 * (r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) +
              |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)) := by
            linarith only [htri, h4_est.2.2.1, hGp.2.1]
      _ ≤ Q4 * (K ^ (-c ^ 2) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)))) +
            |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = (Q4 * K ^ (-c ^ 2) + 1) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) := by ring
      _ ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) := by gcongr
  -- 3. `|∂_v³ φ|`
  have out_φ3 : |partialV R (partialV R (partialV R φ)) p| ≤
      C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ))) := by
    have hsub : partialV R (partialV R (partialV R (fun q => φ q - garfinklePhi c q))) p =
        partialV R (partialV R (partialV R φ)) p -
          partialV R (partialV R (partialV R (garfinklePhi c))) p :=
      Ria279.ribC3lapse_third_sub hUD (hφ4.of_le (by norm_num)) (hGφ4.of_le (by norm_num)) hp
    have htri : |partialV R (partialV R (partialV R φ)) p| ≤
        |partialV R (partialV R (partialV R (fun q => φ q - garfinklePhi c q))) p| +
          |partialV R (partialV R (partialV R (garfinklePhi c))) p| := by
      rw [hsub]
      simpa using abs_add_le
        (partialV R (partialV R (partialV R φ)) p -
          partialV R (partialV R (partialV R (garfinklePhi c))) p)
        (partialV R (partialV R (partialV R (garfinklePhi c))) p)
    have hw3 : |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2) ≤
        K ^ (-c ^ 2) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ))) := by
      have h2 : |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2) =
          (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2)) * |p.2| ^ (-2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hv_pos]; congr 2
      have h3 : (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) * |p.2| ^ (-2 : ℝ) =
          |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hv_pos]; congr 2; norm_num
      calc
        |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)
            = (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2)) * |p.2| ^ (-2 : ℝ) := h2
        _ ≤ (K ^ (-c ^ 2) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)))) * |p.2| ^ (-2 : ℝ) := by
            gcongr
        _ = K ^ (-c ^ 2) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ))) := by
            rw [mul_assoc, h3]
    have hC7 : Q7 * K ^ (-c ^ 2) + 1 ≤ C :=
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    have h7' : |partialV R (partialV R (partialV R (fun q => φ q - garfinklePhi c q))) p| ≤
        Q7 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) := by
      dsimp only [Q7, R]
      simpa only [mul_assoc] using h7_est.2
    have h7'' : |partialV R (partialV R (partialV R φ)) p| ≤
        Q7 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) +
          |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ)) :=
      htri.trans (add_le_add h7' hGp.2.2.1)
    calc
      |partialV R (partialV R (partialV R φ)) p|
          ≤ Q7 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) +
              |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ)) := h7''
      _ ≤ Q7 * (K ^ (-c ^ 2) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ)))) +
            |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ)) := by gcongr
      _ = (Q7 * K ^ (-c ^ 2) + 1) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ))) := by ring
      _ ≤ C * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ))) := by gcongr
  -- 4. `|L|`
  have out_L1 : |L p| ≤ C * |p.2| ^ (-1 : ℝ) := by
    have hc2_pos : 0 < c ^ 2 := by linarith only [hc₁]
    have hsub := (Ria279.mainPropositionRegionI_logError7 hc2_pos hΛ hs p hp).2.1
    have htri : |L p| ≤
        |partialV R (fun q => Real.log (Ω2 q) - Real.log (garfinkleOmega2 c q)) p| +
          |partialV R (fun q => Real.log (garfinkleOmega2 c q)) p| := by
      dsimp only [L]
      rw [hsub]
      simpa using abs_add_le
        (partialV R (fun q => Real.log (Ω2 q)) p -
          partialV R (fun q => Real.log (garfinkleOmega2 c q)) p)
        (partialV R (fun q => Real.log (garfinkleOmega2 c q)) p)
    have hC2 : Q2 + 1 ≤ C :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    have hb6 : Q2 * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c + 1 / 2) *
        |p.2| ^ (-(1 / 2 : ℝ)) ≤ Q2 * |p.2| ^ (-1 : ℝ) := by
      have hdiv : |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c + 1 / 2) *
          |p.2| ^ (-(1 / 2 : ℝ)) =
          |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c + 1 / 2) / |p.2| ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg hv_pos.le, ← div_eq_mul_inv]
      rw [mul_assoc, hdiv]
      exact mul_le_mul_of_nonneg_left hw_b6 hQ2.le
    have h2_raw : |partialV R (fun q => Real.log (Ω2 q) - Real.log (garfinkleOmega2 c q)) p| ≤
        Q2 * |p.1| ^ (1 + alphaC c / (2 * c ^ 2) - alphaC c + 1 / 2) * |p.2| ^ (-(1 / 2 : ℝ)) := by
      dsimp only [Q2, R]
      simpa only [neg_div] using h2_est.1
    have h2' : |partialV R (fun q => Real.log (Ω2 q) - Real.log (garfinkleOmega2 c q)) p| ≤
        Q2 * |p.2| ^ (-1 : ℝ) := h2_raw.trans hb6
    calc
      |L p| ≤ Q2 * |p.2| ^ (-1 : ℝ) + |p.2| ^ (-1 : ℝ) :=
            htri.trans (add_le_add h2' hGp.2.2.2.1)
      _ = (Q2 + 1) * |p.2| ^ (-1 : ℝ) := by ring
      _ ≤ C * |p.2| ^ (-1 : ℝ) := by gcongr
  -- 5. `|L_v|`
  have out_L2 : |partialV R L p| ≤ C * |p.2| ^ (-2 : ℝ) := by
    have htri : |partialV R L p| ≤
        |partialV R L p - partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p + Λ / 2| +
          |partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p| + |Λ / 2| := by
      have h1 := abs_add_le
        (partialV R L p - partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p + Λ / 2)
        (partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p - Λ / 2)
      have h2 := abs_sub
        (partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p) (Λ / 2)
      have heq : partialV R L p =
          (partialV R L p - partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p +
            Λ / 2) +
          (partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p - Λ / 2) := by ring
      calc
        |partialV R L p|
            = |(partialV R L p - partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p +
                Λ / 2) +
              (partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p - Λ / 2)| :=
                congrArg abs heq
        _ ≤ |partialV R L p - partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p +
                Λ / 2| +
              |partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p - Λ / 2| := h1
        _ ≤ |partialV R L p - partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p +
                Λ / 2| +
              (|partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p| + |Λ / 2|) :=
                add_le_add (le_refl _) h2
        _ = _ := by ring
    have hΛ_bound : |Λ / 2| ≤ (1 / 2 : ℝ) * |p.2| ^ (-2 : ℝ) := by
      have hv_U3 : |p.2| ≤ R1fu287.r1fU_U3 Λ hΛ c hc₁ hc₂ := hvu.trans huU3
      have hv2 : |Λ| * |p.2| ^ 2 ≤ 1 := by
        have hp2 : |p.2| ^ 2 ≤ R1fu287.r1fU_U3 Λ hΛ c hc₁ hc₂ ^ 2 :=
          pow_le_pow_left₀ hv_pos.le hv_U3 2
        exact (mul_le_mul_of_nonneg_left hp2 (abs_nonneg Λ)).trans hsp.2.2.1
      have hid : (|Λ| * |p.2| ^ 2) * ((1 / 2 : ℝ) * |p.2| ^ (-2 : ℝ)) = |Λ / 2| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_neg hv_pos.le]
        have : |p.2| ^ (2 : ℝ) = |p.2| ^ 2 := by norm_cast
        rw [this]
        field_simp [hv_pos.ne']
      calc
        |Λ / 2| = (|Λ| * |p.2| ^ 2) * ((1 / 2 : ℝ) * |p.2| ^ (-2 : ℝ)) := hid.symm
        _ ≤ 1 * ((1 / 2 : ℝ) * |p.2| ^ (-2 : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) * |p.2| ^ (-2 : ℝ) := one_mul _
    have hC5 : Q5 * K ^ (-c ^ 2) + 3 / 2 ≤ C :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    have h5' : |partialV R L p - partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p +
        Λ / 2| ≤ Q5 * (K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ)) := by
      have hh := h5_est.2.2.1
      dsimp only [L]
      calc
        |partialV R (partialV R (fun q => Real.log (Ω2 q))) p -
            partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q))) p + Λ / 2|
            ≤ Q5 * (|p.1| / |p.2|) ^ (c ^ 2 + 1) := by
              simpa only [abs_div] using hh
        _ ≤ Q5 * (K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ)) := by gcongr
    calc
      |partialV R L p|
          ≤ Q5 * (K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ)) + |p.2| ^ (-2 : ℝ) +
              (1 / 2 : ℝ) * |p.2| ^ (-2 : ℝ) := by linarith only [htri, h5', hGp.2.2.2.2.1, hΛ_bound]
      _ = (Q5 * K ^ (-c ^ 2) + 3 / 2) * |p.2| ^ (-2 : ℝ) := by ring
      _ ≤ C * |p.2| ^ (-2 : ℝ) := by gcongr
  -- 6. `|L_vv|`
  have out_L3 : |partialV R (partialV R L) p| ≤ C * |p.2| ^ (-3 : ℝ) := by
    have htri : |partialV R (partialV R L) p| ≤
        |partialV R (partialV R L) p -
          partialV R (partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q)))) p| +
        |partialV R (partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q)))) p| := by
      simpa using abs_add_le
        (partialV R (partialV R L) p -
          partialV R (partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q)))) p)
        (partialV R (partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q)))) p)
    have hw3 : |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2) ≤ K ^ (-c ^ 2) * |p.2| ^ (-3 : ℝ) := by
      have hid1 : |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2) =
          (|p.1| / |p.2|) ^ (c ^ 2 + 1) * |p.2| ^ (-1 : ℝ) := by
        rw [Real.div_rpow hu_pos.le hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le,
          mul_assoc, ← Real.rpow_add hv_pos]
        congr 2; ring
      have hid2 : (K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ)) * |p.2| ^ (-1 : ℝ) =
          K ^ (-c ^ 2) * |p.2| ^ (-3 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hv_pos]; congr 2; norm_num
      calc
        |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)
            = (|p.1| / |p.2|) ^ (c ^ 2 + 1) * |p.2| ^ (-1 : ℝ) := hid1
        _ ≤ (K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ)) * |p.2| ^ (-1 : ℝ) := by gcongr
        _ = K ^ (-c ^ 2) * |p.2| ^ (-3 : ℝ) := hid2
    have hC8 : Q8 * K ^ (-c ^ 2) + 2 ≤ C :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))
    have h8' : |partialV R (partialV R L) p -
        partialV R (partialV R (partialV R (fun q => Real.log (garfinkleOmega2 c q)))) p| ≤
        Q8 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) := by
      dsimp only [Q8, L, R]
      simpa only [mul_assoc] using h8_est.2.2
    have h8'' : |partialV R (partialV R L) p| ≤
        Q8 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) + 2 * |p.2| ^ (-3 : ℝ) :=
      htri.trans (add_le_add h8' hGp.2.2.2.2.2)
    calc
      |partialV R (partialV R L) p|
          ≤ Q8 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) + 2 * |p.2| ^ (-3 : ℝ) := h8''
      _ ≤ Q8 * (K ^ (-c ^ 2) * |p.2| ^ (-3 : ℝ)) + 2 * |p.2| ^ (-3 : ℝ) := by gcongr
      _ = (Q8 * K ^ (-c ^ 2) + 2) * |p.2| ^ (-3 : ℝ) := by ring
      _ ≤ C * |p.2| ^ (-3 : ℝ) := by gcongr
  exact ⟨out_φ1, out_φ2, out_φ3, out_L1, out_L2, out_L3⟩

/-!
## Sharp Region I fourth-order radius bound (`R1F-RI4`)
-/

private lemma partialV_const {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} (a : ℝ)
    (hD : UniqueDiffWithinAt ℝ D p) : partialV D (fun _ => a) p = 0 := by
  simp only [partialV, (hasFDerivWithinAt_const a p D).fderivWithin hD]
  simp

private lemma partialV_second_add {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => f q + g q)) p =
      partialV D (partialV D f) p + partialV D (partialV D g) p := by
  have he : EqOn (partialV D (fun q => f q + g q)) (fun q => partialV D f q + partialV D g q) D :=
    fun q hq => partialV_add (hD q hq) (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  rw [partialV_congr he hp, partialV_add (hD p hp)
    (differentiableWithinAt_partialV hf hD hp) (differentiableWithinAt_partialV hg hD hp)]

private lemma partialV_second_neg {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => -f q)) p = -partialV D (partialV D f) p := by
  have he : EqOn (fun q => -f q) (fun q => (-1 : ℝ) * f q) D := fun q _ => neg_eq_neg_one_mul (f q)
  have heV : EqOn (partialV D (fun q => -f q)) (partialV D (fun q => (-1 : ℝ) * f q)) D :=
    fun q hq => partialV_congr he hq
  rw [partialV_congr heV hp, Ria279.ribC3lapse_second_constmul (-1) hD hf hp, neg_one_mul]

private lemma partialV_second_sq {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ 3 g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => g q ^ 2)) p =
      2 * partialV D g p ^ 2 + 2 * g p * partialV D (partialV D g) p := by
  have he : EqOn (partialV D (fun q => g q ^ 2)) (fun q => (2 * g q) * partialV D g q) D := by
    intro q hq
    rw [partialV_sq (hD q hq) (hg.differentiableOn (by norm_num) q hq)]
  have dg : DifferentiableWithinAt ℝ (fun q => 2 * g q) D p :=
    (hg.differentiableOn (by norm_num) p hp).const_mul 2
  have dgv : DifferentiableWithinAt ℝ (partialV D g) D p :=
    differentiableWithinAt_partialV (hg.of_le (by norm_num)) hD hp
  rw [partialV_congr he hp, partialV_mul (hD p hp) dg dgv,
    GT03.partialV_const_mul 2 (hD p hp) (hg.differentiableOn (by norm_num) p hp)]
  ring

/-- `partialV R (partialV R garfinkleR) q = 0` on `R = regionI c Λ uIn`. -/
private lemma garfinkleR_second_partialV {Λ c uIn : ℝ} (hc2 : 0 < c ^ 2) (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ regionI c Λ uIn) :
    partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn) garfinkleR) p = 0 := by
  have he : EqOn (partialV (regionI c Λ uIn) garfinkleR) (fun _ => (1 / 2 : ℝ))
      (regionI c Λ uIn) := fun q hq =>
    (Ria279.mainPropositionRegionI_logError7 hc2 hΛ hs q hq).2.2.2
  rw [partialV_congr he hp]
  exact partialV_const (1 / 2 : ℝ) (hs.2.1 p hp)

/-- Rewritten Raychaudhuri subtraction identity ( L.68–74):
`r_vv = 𝔄 + 𝔅` on `R = regionI c Λ uIn`. -/
private lemma rayV_sub_garfinkle {Λ c uIn : ℝ} (hc2 : 0 < c ^ 2) (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ)
    (hG : IsDoubleNullSolution 2 0 (regionI c Λ uIn) (garfinkleOmega2 c) garfinkleR
      (garfinklePhi c)) :
    let R := regionI c Λ uIn
    let rTilde : ℝ × ℝ → ℝ := fun q => r q - garfinkleR q
    let φTilde : ℝ × ℝ → ℝ := fun q => φ q - garfinklePhi c q
    let L : ℝ × ℝ → ℝ := partialV R (fun q => Real.log (Ω2 q))
    let LG : ℝ × ℝ → ℝ := partialV R (fun q => Real.log (garfinkleOmega2 c q))
    let LTilde : ℝ × ℝ → ℝ := fun q => L q - LG q
    let S : ℝ × ℝ → ℝ := fun q => partialV R φ q + partialV R (garfinklePhi c) q
    EqOn (partialV R (partialV R r))
      (fun q => -(rTilde q * partialV R φ q ^ 2 + garfinkleR q * (partialV R φTilde q * S q)) +
        (partialV R rTilde q * L q + (1 / 2 : ℝ) * LTilde q)) R := by
  intro R rTilde φTilde L LG LTilde S q hq
  have hsol := (BPIds2.gt04_constraints_of_ray hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
    (hs.2.2.1.of_le (by norm_num)) hq (hs.2.2.2.2.2.1 q hq)
    (hs.2.2.2.2.2.2 q hq).2.2.2.1 (hs.2.2.2.2.2.2 q hq).2.2.2.2).2
  have hGsol := (BPIds2.gt04_constraints_of_ray hG.2.1 (hG.2.2.2.1.of_le (by norm_num))
    (hG.2.2.1.of_le (by norm_num)) hq (hG.2.2.2.2.2.1 q hq)
    (hG.2.2.2.2.2.2 q hq).2.2.2.1 (hG.2.2.2.2.2.2 q hq).2.2.2.2).2
  dsimp only [GT03.constraintV] at hsol hGsol
  have hrGv : partialV R garfinkleR q = 1 / 2 :=
    (Ria279.mainPropositionRegionI_logError7 hc2 hΛ hs q hq).2.2.2
  have hrGvv : partialV R (partialV R garfinkleR) q = 0 :=
    garfinkleR_second_partialV hc2 hΛ hs hq
  have hrTv : partialV R rTilde q = partialV R r q - partialV R garfinkleR q :=
    partialV_sub (hs.2.1 q hq) (hs.2.2.2.1.differentiableOn (by norm_num) q hq)
      (hG.2.2.2.1.differentiableOn (by norm_num) q hq)
  have hφTv : partialV R φTilde q = partialV R φ q - partialV R (garfinklePhi c) q :=
    partialV_sub (hs.2.1 q hq) (hs.2.2.2.2.1.differentiableOn (by norm_num) q hq)
      (hG.2.2.2.2.1.differentiableOn (by norm_num) q hq)
  dsimp only [rTilde, LTilde, L, LG, S]
  rw [hrTv, hφTv, hrGv]
  rw [hrGv, hrGvv] at hGsol
  linear_combination hsol - hGsol

/-- Exact expansion of `∂_v^4 r = ∂_v^2 𝔄 + ∂_v^2 𝔅` on `R = regionI c Λ uIn`
( L.74, L.97–106). -/
private lemma rayV_fourth_identity {Λ c uIn : ℝ} (hc2 : 0 < c ^ 2) (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 4 Λ (regionI c Λ uIn) Ω2 r φ)
    (hG : IsDoubleNullSolution 4 0 (regionI c Λ uIn) (garfinkleOmega2 c) garfinkleR
      (garfinklePhi c))
    {p : ℝ × ℝ} (hp : p ∈ regionI c Λ uIn) :
    let R := regionI c Λ uIn
    let rTilde : ℝ × ℝ → ℝ := fun q => r q - garfinkleR q
    let φTilde : ℝ × ℝ → ℝ := fun q => φ q - garfinklePhi c q
    let L : ℝ × ℝ → ℝ := partialV R (fun q => Real.log (Ω2 q))
    let LG : ℝ × ℝ → ℝ := partialV R (fun q => Real.log (garfinkleOmega2 c q))
    let S : ℝ × ℝ → ℝ := fun q => partialV R φ q + partialV R (garfinklePhi c) q
    partialV R (partialV R (partialV R (partialV R r))) p =
      -(partialV R (partialV R r) p * partialV R φ p ^ 2
        + 4 * partialV R rTilde p * partialV R φ p * partialV R (partialV R φ) p
        + rTilde p * (2 * partialV R (partialV R φ) p ^ 2 +
            2 * partialV R φ p * partialV R (partialV R (partialV R φ)) p)
        + (partialV R (partialV R φTilde) p * S p +
            partialV R φTilde p * (partialV R (partialV R φ) p +
              partialV R (partialV R (garfinklePhi c)) p))
        + garfinkleR p * (partialV R (partialV R (partialV R φTilde)) p * S p
            + 2 * partialV R (partialV R φTilde) p *
                (partialV R (partialV R φ) p + partialV R (partialV R (garfinklePhi c)) p)
            + partialV R φTilde p * (partialV R (partialV R (partialV R φ)) p +
                partialV R (partialV R (partialV R (garfinklePhi c))) p)))
      + (partialV R (partialV R (partialV R r)) p * L p
        + 2 * partialV R (partialV R r) p * partialV R L p
        + partialV R rTilde p * partialV R (partialV R L) p
        + (1 / 2 : ℝ) * (partialV R (partialV R L) p - partialV R (partialV R LG) p)) := by
  intro R rTilde φTilde L LG S
  have hUD := hs.2.1
  have hs2 : IsDoubleNullSolution 2 Λ R Ω2 r φ :=
    ⟨by norm_num, hUD, hs.2.2.1.of_le (by norm_num), hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num), hs.2.2.2.2.2⟩
  have hG2 : IsDoubleNullSolution 2 0 R (garfinkleOmega2 c) garfinkleR (garfinklePhi c) :=
    ⟨by norm_num, hUD, hG.2.2.1.of_le (by norm_num), hG.2.2.2.1.of_le (by norm_num),
      hG.2.2.2.2.1.of_le (by norm_num), hG.2.2.2.2.2⟩
  have hr5 : ContDiffOn ℝ 5 r R := hs.2.2.2.1
  have hGr5 : ContDiffOn ℝ 5 garfinkleR R := hG.2.2.2.1
  have hrT5 : ContDiffOn ℝ 5 rTilde R := hr5.sub hGr5
  have hrT2 : ContDiffOn ℝ 2 rTilde R := hrT5.of_le (by norm_num)
  have hrTv2 : ContDiffOn ℝ 2 (partialV R rTilde) R :=
    contDiffOn_partialV (n := 2) (hrT5.of_le (by norm_num)) hUD
  have hφ4 : ContDiffOn ℝ 4 φ R := hs.2.2.2.2.1
  have hGφ4 : ContDiffOn ℝ 4 (garfinklePhi c) R := hG.2.2.2.2.1
  have hφT4 : ContDiffOn ℝ 4 φTilde R := hφ4.sub hGφ4
  have hφv3 : ContDiffOn ℝ 3 (partialV R φ) R := contDiffOn_partialV (n := 3) hφ4 hUD
  have hGφv3 : ContDiffOn ℝ 3 (partialV R (garfinklePhi c)) R :=
    contDiffOn_partialV (n := 3) hGφ4 hUD
  have hφTv3 : ContDiffOn ℝ 3 (partialV R φTilde) R := contDiffOn_partialV (n := 3) hφT4 hUD
  have hS3 : ContDiffOn ℝ 3 S R := hφv3.add hGφv3
  have hlΩ4 : ContDiffOn ℝ 4 (fun q => Real.log (Ω2 q)) R :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlΩG4 : ContDiffOn ℝ 4 (fun q => Real.log (garfinkleOmega2 c q)) R :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  have hL3 : ContDiffOn ℝ 3 L R := contDiffOn_partialV (n := 3) hlΩ4 hUD
  have hLG3 : ContDiffOn ℝ 3 LG R := contDiffOn_partialV (n := 3) hlΩG4 hUD
  have hLT3 : ContDiffOn ℝ 3 (fun q => L q - LG q) R := hL3.sub hLG3
  have hA1_2 : ContDiffOn ℝ 2 (fun q => rTilde q * partialV R φ q ^ 2) R :=
    hrT2.mul ((hφv3.of_le (by norm_num)).pow 2)
  have hA2_2 : ContDiffOn ℝ 2 (fun q => garfinkleR q * (partialV R φTilde q * S q)) R :=
    (hGr5.of_le (by norm_num)).mul
      ((hφTv3.of_le (by norm_num)).mul (hS3.of_le (by norm_num)))
  have hA_2 : ContDiffOn ℝ 2
      (fun q => -(rTilde q * partialV R φ q ^ 2 + garfinkleR q * (partialV R φTilde q * S q))) R :=
    (hA1_2.add hA2_2).neg
  have hB1_2 : ContDiffOn ℝ 2 (fun q => partialV R rTilde q * L q) R :=
    hrTv2.mul (hL3.of_le (by norm_num))
  have hB2_2 : ContDiffOn ℝ 2 (fun q => (1 / 2 : ℝ) * (L q - LG q)) R :=
    contDiffOn_const.mul (hLT3.of_le (by norm_num))
  have hB_2 : ContDiffOn ℝ 2
      (fun q => partialV R rTilde q * L q + (1 / 2 : ℝ) * (L q - LG q)) R :=
    hB1_2.add hB2_2
  have heq := rayV_sub_garfinkle hc2 hΛ hs2 hG2
  have heqV : EqOn (partialV R (partialV R (partialV R r)))
      (partialV R (fun q =>
        -(rTilde q * partialV R φ q ^ 2 + garfinkleR q * (partialV R φTilde q * S q)) +
          (partialV R rTilde q * L q + (1 / 2 : ℝ) * (L q - LG q)))) R :=
    fun q hq => partialV_congr heq hq
  rw [partialV_congr heqV hp, partialV_second_add hUD hA_2 hB_2 hp,
    partialV_second_neg hUD (hA1_2.add hA2_2) hp, partialV_second_add hUD hA1_2 hA2_2 hp,
    partialV_second_add hUD hB1_2 hB2_2 hp]
  -- Expand `𝔄₁`
  have eA1 := Ria279.ribF2_secondProduct hUD hrT2 ((hφv3.of_le (by norm_num)).pow 2) hp
  rw [partialV_sq (hUD p hp) (hφv3.differentiableOn (by norm_num) p hp),
    partialV_second_sq hUD hφv3 hp] at eA1
  have hrTvv : partialV R (partialV R rTilde) p = partialV R (partialV R r) p := by
    rw [Ria279.ribLapse2_second_sub hUD (hr5.of_le (by norm_num)) (hGr5.of_le (by norm_num)) hp,
      garfinkleR_second_partialV hc2 hΛ hs2 hp, sub_zero]
  have hrTvvv : partialV R (partialV R (partialV R rTilde)) p =
      partialV R (partialV R (partialV R r)) p := by
    have heGr0 : EqOn (partialV R (partialV R garfinkleR)) (fun _ => (0 : ℝ)) R :=
      fun q hq => garfinkleR_second_partialV hc2 hΛ hs2 hq
    have hGr3 : partialV R (partialV R (partialV R garfinkleR)) p = 0 := by
      rw [partialV_congr heGr0 hp]
      exact partialV_const 0 (hUD p hp)
    rw [Ria279.ribC3lapse_third_sub hUD (hr5.of_le (by norm_num)) (hGr5.of_le (by norm_num)) hp,
      hGr3, sub_zero]
  rw [hrTvv] at eA1
  -- Expand `𝔄₂`
  have eA2 := Ria279.ribF2_secondProduct hUD (hGr5.of_le (by norm_num))
    ((hφTv3.of_le (by norm_num)).mul (hS3.of_le (by norm_num))) hp
  have hrGv : partialV R garfinkleR p = 1 / 2 :=
    (Ria279.mainPropositionRegionI_logError7 hc2 hΛ hs2 p hp).2.2.2
  have hrGvv : partialV R (partialV R garfinkleR) p = 0 :=
    garfinkleR_second_partialV hc2 hΛ hs2 hp
  have eprod1 : partialV R (fun q => partialV R φTilde q * S q) p =
      partialV R (partialV R φTilde) p * S p + partialV R φTilde p * partialV R S p :=
    partialV_mul (hUD p hp) (hφTv3.differentiableOn (by norm_num) p hp)
      (hS3.differentiableOn (by norm_num) p hp)
  have eprod2 := Ria279.ribF2_secondProduct hUD (hφTv3.of_le (by norm_num)) (hS3.of_le (by norm_num)) hp
  have eS1 : partialV R S p =
      partialV R (partialV R φ) p + partialV R (partialV R (garfinklePhi c)) p :=
    partialV_add (hUD p hp) (hφv3.differentiableOn (by norm_num) p hp)
      (hGφv3.differentiableOn (by norm_num) p hp)
  have eS2 : partialV R (partialV R S) p =
      partialV R (partialV R (partialV R φ)) p +
        partialV R (partialV R (partialV R (garfinklePhi c))) p :=
    partialV_second_add hUD (hφv3.of_le (by norm_num)) (hGφv3.of_le (by norm_num)) hp
  rw [hrGv, hrGvv, eprod1, eprod2, eS1, eS2] at eA2
  -- Expand `𝔅`
  have eB1 := Ria279.ribF2_secondProduct hUD hrTv2 (hL3.of_le (by norm_num)) hp
  rw [hrTvvv, hrTvv] at eB1
  have eB2 : partialV R (partialV R (fun q => (1 / 2 : ℝ) * (L q - LG q))) p =
      (1 / 2 : ℝ) * (partialV R (partialV R L) p - partialV R (partialV R LG) p) := by
    rw [Ria279.ribC3lapse_second_constmul (1 / 2) hUD (hLT3.of_le (by norm_num)) hp,
      Ria279.ribLapse2_second_sub hUD (hL3.of_le (by norm_num)) (hLG3.of_le (by norm_num)) hp]
  rw [eA1, eA2, eB1, eB2]
  ring

/-- Monotonicity of monomials with total degree `-1` along `0 < v ≤ u`:
if `a ≤ c^2 + 2` and `a + b = -1`, then `u^a v^b ≤ u^{c^2+2} v^{-c^2-3}`. -/
lemma weight_compare_T0 {u v a b c : ℝ} (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u)
    (ha : a ≤ c ^ 2 + 2) (hsum : a + b = -1) :
    u ^ a * v ^ b ≤ u ^ (c ^ 2 + 2) * v ^ (-c ^ 2 - 3) := by
  have hk : 0 ≤ (c ^ 2 + 2) - a := by linarith only [ha]
  have hratio : (v / u) ^ ((c ^ 2 + 2) - a) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hv.le hu.le) ((div_le_one hu).mpr hvu) hk
  have hid : u ^ a * v ^ b =
      (v / u) ^ ((c ^ 2 + 2) - a) * (u ^ (c ^ 2 + 2) * v ^ (-c ^ 2 - 3)) := by
    rw [Real.div_rpow hv.le hu.le, div_eq_mul_inv, ← Real.rpow_neg hu.le]
    have hu_eq : u ^ (-((c ^ 2 + 2) - a)) * u ^ (c ^ 2 + 2) = u ^ a := by
      rw [← Real.rpow_add hu]; congr 1; ring
    have hv_eq : v ^ ((c ^ 2 + 2) - a) * v ^ (-c ^ 2 - 3) = v ^ b := by
      rw [← Real.rpow_add hv]; congr 1; linarith only [hsum]
    calc
      u ^ a * v ^ b = (u ^ (-((c ^ 2 + 2) - a)) * u ^ (c ^ 2 + 2)) *
          (v ^ ((c ^ 2 + 2) - a) * v ^ (-c ^ 2 - 3)) := by rw [hu_eq, hv_eq]
      _ = _ := by ring
  rw [hid]
  have hp : 0 ≤ u ^ (c ^ 2 + 2) * v ^ (-c ^ 2 - 3) := by positivity
  exact (mul_le_mul_of_nonneg_right hratio hp).trans_eq (one_mul _)

private lemma bound_prod_T0 {u v c X Y CX CY a₁ b₁ a₂ b₂ : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u)
    (hCX : 0 ≤ CX) (hCY : 0 ≤ CY)
    (hX : |X| ≤ CX * (u ^ a₁ * v ^ b₁))
    (hY : |Y| ≤ CY * (u ^ a₂ * v ^ b₂))
    (ha : a₁ + a₂ ≤ c ^ 2 + 2) (hsum : (a₁ + a₂) + (b₁ + b₂) = -1) :
    |X * Y| ≤ (CX * CY) * (u ^ (c ^ 2 + 2) * v ^ (-c ^ 2 - 3)) := by
  rw [abs_mul]
  have hm := mul_le_mul hX hY (abs_nonneg Y) (by positivity)
  have hid : (CX * (u ^ a₁ * v ^ b₁)) * (CY * (u ^ a₂ * v ^ b₂)) =
      (CX * CY) * (u ^ (a₁ + a₂) * v ^ (b₁ + b₂)) := by
    rw [Real.rpow_add hu, Real.rpow_add hv]; ring
  have hw := weight_compare_T0 hu hv hvu ha hsum
  calc
    |X| * |Y| ≤ (CX * CY) * (u ^ (a₁ + a₂) * v ^ (b₁ + b₂)) := hm.trans hid.le
    _ ≤ (CX * CY) * (u ^ (c ^ 2 + 2) * v ^ (-c ^ 2 - 3)) := by gcongr

private lemma abs_sum12_le {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
    b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : ℝ}
    (h1 : |x1| ≤ b1) (h2 : |x2| ≤ b2) (h3 : |x3| ≤ b3) (h4 : |x4| ≤ b4)
    (h5 : |x5| ≤ b5) (h6 : |x6| ≤ b6) (h7 : |x7| ≤ b7) (h8 : |x8| ≤ b8)
    (h9 : |x9| ≤ b9) (h10 : |x10| ≤ b10) (h11 : |x11| ≤ b11) (h12 : |x12| ≤ b12) :
    |-(x1 + x2 + x3 + (x4 + x5) + (x6 + x7 + x8)) + (x9 + x10 + x11 + x12)| ≤
      (b1 + b2 + b3 + (b4 + b5) + (b6 + b7 + b8)) + (b9 + b10 + b11 + b12) := by
  have ha : |-(x1 + x2 + x3 + (x4 + x5) + (x6 + x7 + x8)) + (x9 + x10 + x11 + x12)| ≤
      |x1 + x2 + x3 + (x4 + x5) + (x6 + x7 + x8)| + |x9 + x10 + x11 + x12| := by
    simpa only [abs_neg] using
      abs_add_le (-(x1 + x2 + x3 + (x4 + x5) + (x6 + x7 + x8))) (x9 + x10 + x11 + x12)
  have hb1 : |x1 + x2 + x3 + (x4 + x5) + (x6 + x7 + x8)| ≤
      b1 + b2 + b3 + (b4 + b5) + (b6 + b7 + b8) := by
    linarith only [abs_add_le (x1 + x2 + x3 + (x4 + x5)) (x6 + x7 + x8),
      abs_add_le (x1 + x2 + x3) (x4 + x5), abs_add_le (x1 + x2) x3, abs_add_le x1 x2,
      abs_add_le x4 x5, abs_add_le (x6 + x7) x8, abs_add_le x6 x7,
      h1, h2, h3, h4, h5, h6, h7, h8]
  have hb2 : |x9 + x10 + x11 + x12| ≤ b9 + b10 + b11 + b12 := by
    linarith only [abs_add_le (x9 + x10 + x11) x12, abs_add_le (x9 + x10) x11, abs_add_le x9 x10,
      h9, h10, h11, h12]
  linarith only [ha, hb1, hb2]

/-- Graph node `R1F-RI4` (proof L.64–115):
under `R1F-U` smallness (`uIn ∈ [-U_F, 0)`), every `C²` centre-data double-null solution on
`regionI c Λ uIn` satisfies `|∂_v^4 r(u, v)| ≤ C |u|^{c² + 2} |v|^{-c² - 3}` everywhere on
`regionI c Λ uIn`, with `C = C(c, |Λ|) > 0` independent of `uIn` and `(u, v)`. Uses `B14`
(proved in `Ria279.mainPropositionRegionI_c1_improvedRWeights`, from `C2PHI-E`). -/
theorem r1fRi4 (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    ∃ C > 0, ∀ uIn ∈ Set.Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω2 r φ →
        HasCenterData R (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R,
          |partialV R (partialV R (partialV R (partialV R r))) p| ≤
            C * |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3) := by
  intro U_F
  obtain ⟨CG, hCG, HG⟩ := r1fRi4c_garfinkleSize Λ hΛ c hc₁ hc₂
  let P2 := Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hc₁ hc₂
  let P3 := Ria279.mainPropositionRegionI_c1_improvedRWeights c Λ hΛ hc₁ hc₂
  let P4 := Ria279.mainPropositionRegionI_c2_phiEstimates c Λ hΛ hc₁ hc₂
  let P6 := Ria279.mainPropositionRegionI_c3_rBound5 c Λ hΛ hc₁ hc₂
  let P7 := Ria279.mainPropositionRegionI_c3_phiEstimates6 c Λ hΛ hc₁ hc₂
  let P8 := Ria279.mainPropositionRegionI_c3_lapseEstimates5 c Λ hΛ hc₁ hc₂
  let Q2 := Classical.choose P2
  let Q3 := Classical.choose P3
  let Q4 := Classical.choose P4
  let Q6 := Classical.choose P6
  let Q7 := Classical.choose P7
  let Q8 := Classical.choose P8
  have hQ2 : 0 < Q2 := (Classical.choose_spec P2).1
  have hQ3 : 0 < Q3 := (Classical.choose_spec P3).1
  have hQ4 : 0 < Q4 := (Classical.choose_spec P4).1
  have hQ6 : 0 < Q6 := (Classical.choose_spec P6).1
  have hQ7 : 0 < Q7 := (Classical.choose_spec P7).1
  have hQ8 : 0 < Q8 := (Classical.choose_spec P8).1
  have H2 := (Classical.choose_spec (Classical.choose_spec P2).2).2
  have H3 := (Classical.choose_spec (Classical.choose_spec P3).2).2
  have H4 := (Classical.choose_spec (Classical.choose_spec P4).2).2
  have H6 := (Classical.choose_spec (Classical.choose_spec P6).2).2
  have H7 := (Classical.choose_spec (Classical.choose_spec P7).2).2
  have H8 := (Classical.choose_spec (Classical.choose_spec P8).2).2
  let RC := radiusConstant Λ (c ^ 2)
  let K := R1fu287.r1fK c |Λ|
  have hK : 0 < K := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
  have hRC : 0 ≤ RC :=
    (riaBc_constants_positive (Λ := Λ) (d := c ^ 2) hK).1.trans' (by norm_num)
  let CS := CG + 1
  let C :=
    (Q2 * CG ^ 2 + 4 * RC * CG ^ 2 + RC * (2 * CG ^ 2 + 2 * CG ^ 2) +
      (Q4 * CS + Q3 * CS) + (Q7 * CS + 2 * Q4 * CS + Q3 * CS)) +
    (Q6 * CG + 2 * Q2 * CG + RC * CG + (1 / 2 : ℝ) * Q8)
  have hC : 0 < C := by dsimp only [C, CS]; positivity
  refine ⟨C, hC, ?_⟩
  intro uIn huIn R Ω2 r φ hs hdata p hp
  have hmem := R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn
  have huB : |uIn| ≤ bootstrapThreshold Λ (c ^ 2) K := hmem.2.2.2.1
  have hu2 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P2) 0 := hmem.2.2.2.2.2.2.1
  have hu3 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P3) 0 := hmem.2.2.2.2.2.2.2.1
  have hu4 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P4) 0 := hmem.2.2.2.2.2.2.2.2.1
  have hu6 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P6) 0 := hmem.2.2.2.2.2.2.2.2.2.2.1
  have hu7 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P7) 0 := hmem.2.2.2.2.2.2.2.2.2.2.2.1
  have hu8 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P8) 0 := hmem.2.2.2.2.2.2.2.2.2.2.2.2
  have hcoords := regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  obtain ⟨hu_neg, hv_neg, hvu, _, _, _, _⟩ := hcoords
  have hu_pos : 0 < |p.1| := abs_pos.mpr hu_neg.ne
  have hv_pos : 0 < |p.2| := abs_pos.mpr hv_neg.ne
  have hc2_pos : 0 < c ^ 2 := by linarith only [hc₁]
  have hGeo := Ria279.mainPropositionRegionI_geometry7 hΛ hc₁ hc₂ huIn.2 huB hs hdata
  have hall := hGeo.1
  have hgarf := garfinkle_bounds_on_regionI hΛ hc₁ hc₂ huIn.2 huB
  obtain ⟨_, hUD, hGsol, hGb⟩ := hgarf
  have hGp := hGb p hp
  have hG4 := HG uIn huIn Ω2 r φ hs hdata p hp
  have h2_est := H2 uIn hu2 Ω2 r φ hs hdata p hp
  have h3_est := H3 uIn hu3 Ω2 r φ hs hdata p hp
  have h4_est := H4 uIn hu4 Ω2 r φ hs hdata p hp
  have h6_est := H6 uIn hu6 Ω2 r φ hs hdata p hp
  have h7_est := H7 uIn hu7 Ω2 r φ hs hdata p hp
  have h8_est := H8 uIn hu8 Ω2 r φ hs hdata p hp
  have hr_nonneg : 0 ≤ r p := (hdata.1 p hp).1
  have hr_le_u : r p ≤ |p.1| := by
    have hr1 := (hGeo.2 p hp).2.2.2.2.2.1
    linarith only [hr1, hvu, hv_pos]
  have hrG_nonneg : 0 ≤ garfinkleR p := by
    change 0 ≤ (p.2 - p.1) / 2
    have huv : p.1 ≤ p.2 := by
      rw [abs_of_neg hu_neg, abs_of_neg hv_neg] at hvu
      linarith only [hvu]
    linarith only [huv]
  have hrG_le_u : garfinkleR p ≤ |p.1| := by
    change (p.2 - p.1) / 2 ≤ |p.1|
    rw [abs_of_neg hu_neg]
    linarith only [hv_neg, hu_neg]
  let rTilde : ℝ × ℝ → ℝ := fun q => r q - garfinkleR q
  let φTilde : ℝ × ℝ → ℝ := fun q => φ q - garfinklePhi c q
  let L : ℝ × ℝ → ℝ := partialV R (fun q => Real.log (Ω2 q))
  let LG : ℝ × ℝ → ℝ := partialV R (fun q => Real.log (garfinkleOmega2 c q))
  let S : ℝ × ℝ → ℝ := fun q => partialV R φ q + partialV R (garfinklePhi c) q
  have hid := rayV_fourth_identity hc2_pos hΛ (hall 4 (by norm_num)) (hGsol 4 (by norm_num)) hp
  change partialV R (partialV R (partialV R (partialV R r))) p =
    -(partialV R (partialV R r) p * partialV R φ p ^ 2
      + 4 * partialV R rTilde p * partialV R φ p * partialV R (partialV R φ) p
      + rTilde p * (2 * partialV R (partialV R φ) p ^ 2 +
          2 * partialV R φ p * partialV R (partialV R (partialV R φ)) p)
      + (partialV R (partialV R φTilde) p * S p +
          partialV R φTilde p * (partialV R (partialV R φ) p +
            partialV R (partialV R (garfinklePhi c)) p))
      + garfinkleR p * (partialV R (partialV R (partialV R φTilde)) p * S p
          + 2 * partialV R (partialV R φTilde) p *
              (partialV R (partialV R φ) p + partialV R (partialV R (garfinklePhi c)) p)
          + partialV R φTilde p * (partialV R (partialV R (partialV R φ)) p +
              partialV R (partialV R (partialV R (garfinklePhi c))) p)))
    + (partialV R (partialV R (partialV R r)) p * L p
      + 2 * partialV R (partialV R r) p * partialV R L p
      + partialV R rTilde p * partialV R (partialV R L) p
      + (1 / 2 : ℝ) * (partialV R (partialV R L) p - partialV R (partialV R LG) p)) at hid
  -- Individual bounds in `|p.1|^a * |p.2|^b` form
  have b_φ1 : |partialV R φ p| ≤ CG * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := hG4.1
  have b_φ2 : |partialV R (partialV R φ) p| ≤
      CG * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) := hG4.2.1
  have b_φ3 : |partialV R (partialV R (partialV R φ)) p| ≤
      CG * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ))) := hG4.2.2.1
  have b_L1 : |L p| ≤ CG * (|p.1| ^ (0 : ℝ) * |p.2| ^ (-1 : ℝ)) := by
    simpa only [Real.rpow_zero, one_mul] using hG4.2.2.2.1
  have b_L2 : |partialV R L p| ≤ CG * (|p.1| ^ (0 : ℝ) * |p.2| ^ (-2 : ℝ)) := by
    simpa only [Real.rpow_zero, one_mul] using hG4.2.2.2.2.1
  have b_L3 : |partialV R (partialV R L) p| ≤ CG * (|p.1| ^ (0 : ℝ) * |p.2| ^ (-3 : ℝ)) := by
    simpa only [Real.rpow_zero, one_mul] using hG4.2.2.2.2.2
  have b_S0 : |S p| ≤ CS * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by
    have htri : |S p| ≤ |partialV R φ p| + |partialV R (garfinklePhi c) p| := abs_add_le _ _
    dsimp only [CS]
    linarith only [htri, add_le_add b_φ1 hGp.1]
  have b_S1 : |partialV R (partialV R φ) p + partialV R (partialV R (garfinklePhi c)) p| ≤
      CS * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) := by
    have htri := abs_add_le (partialV R (partialV R φ) p)
      (partialV R (partialV R (garfinklePhi c)) p)
    dsimp only [CS]
    linarith only [htri, add_le_add b_φ2 hGp.2.1]
  have b_S2 : |partialV R (partialV R (partialV R φ)) p +
      partialV R (partialV R (partialV R (garfinklePhi c))) p| ≤
      CS * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ))) := by
    have htri := abs_add_le (partialV R (partialV R (partialV R φ)) p)
      (partialV R (partialV R (partialV R (garfinklePhi c))) p)
    dsimp only [CS]
    linarith only [htri, add_le_add b_φ3 hGp.2.2.1]
  have b_rT0 : |rTilde p| ≤ RC * (|p.1| ^ (c ^ 2 + 3) * |p.2| ^ (-c ^ 2)) := by
    have hg9 := (hGeo.2 p hp).2.2.2.2.2.2.2.2.2
    have hr3_u : r p ^ 3 ≤ |p.1| ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hr_nonneg hr_le_u 3
    have hmin : min (r p ^ 3 * (|p.1| / |p.2|) ^ (c ^ 2)) (r p ^ 2 * |p.1|) ≤
        |p.1| ^ (c ^ 2 + 3) * |p.2| ^ (-c ^ 2) := by
      calc
        min (r p ^ 3 * (|p.1| / |p.2|) ^ (c ^ 2)) (r p ^ 2 * |p.1|)
            ≤ r p ^ 3 * (|p.1| / |p.2|) ^ (c ^ 2) := min_le_left _ _
        _ ≤ |p.1| ^ (3 : ℝ) * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) := by
            rw [Real.div_rpow hu_pos.le hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le]
            gcongr
        _ = |p.1| ^ (c ^ 2 + 3) * |p.2| ^ (-c ^ 2) := by
            rw [← mul_assoc, ← Real.rpow_add hu_pos, add_comm (3 : ℝ) (c ^ 2)]
    exact hg9.trans (mul_le_mul_of_nonneg_left hmin hRC)
  have b_rTv : |partialV R rTilde p| ≤ RC * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
    have hsub : partialV R rTilde p = partialV R r p - partialV R garfinkleR p :=
      partialV_sub (hUD p hp) ((hall 2 le_rfl).2.2.2.1.differentiableOn (by norm_num) p hp)
        ((hGsol 2 le_rfl).2.2.2.1.differentiableOn (by norm_num) p hp)
    have hrGv : partialV R garfinkleR p = 1 / 2 :=
      (Ria279.mainPropositionRegionI_logError7 hc2_pos hΛ (hall 2 le_rfl) p hp).2.2.2
    have hg6 : |partialV R r p - 1 / 2| ≤ RC * (r p ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) := by
      dsimp only [RC, R]; simpa only [mul_assoc] using (hGeo.2 p hp).2.2.2.2.2.2.1
    rw [hsub, hrGv]
    have hr2_u : r p ^ 2 ≤ |p.1| ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hr_nonneg hr_le_u 2
    calc
      |partialV R r p - 1 / 2|
          ≤ RC * (r p ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) := hg6
      _ ≤ RC * (|p.1| ^ (2 : ℝ) * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2))) := by
          rw [Real.div_rpow hu_pos.le hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le]
          gcongr
      _ = RC * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
          rw [← mul_assoc (|p.1| ^ (2 : ℝ)), ← Real.rpow_add hu_pos, add_comm (2 : ℝ) (c ^ 2)]
  have b_rvv : |partialV R (partialV R r) p| ≤
      Q2 * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)) := by
    dsimp only [Q2, R]
    have h2' := h2_est.2.2.2.2.2.1
    calc
      |partialV R (partialV R r) p|
          ≤ Q2 * r p * (|p.1| / |p.2|) ^ (c ^ 2 + 1) := h2'
      _ = Q2 * (r p * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 1))) := by
          rw [Real.div_rpow hu_pos.le hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le,
            show -(c ^ 2 + 1) = -c ^ 2 - 1 by ring]
          ring
      _ ≤ Q2 * (|p.1| ^ (1 : ℝ) * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 1))) := by
          rw [Real.rpow_one]; gcongr
      _ = Q2 * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)) := by
          rw [← mul_assoc (|p.1| ^ (1 : ℝ)), ← Real.rpow_add hu_pos,
            show (1 : ℝ) + (c ^ 2 + 1) = c ^ 2 + 2 by ring]
  have b_rvvv : |partialV R (partialV R (partialV R r)) p| ≤
      Q6 * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2)) := by
    dsimp only [Q6, R]; simpa only [mul_assoc] using h6_est
  have b_φTv : |partialV R φTilde p| ≤
      Q3 * (|p.1| ^ (c ^ 2 + 3 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) := by
    dsimp only [Q3, φTilde, R]
    have hr2_u : r p ^ 2 ≤ |p.1| ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ hr_nonneg hr_le_u 2
    calc
      |partialV R (fun q => φ q - garfinklePhi c q) p|
          ≤ Q3 * r p ^ 2 * (|p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) := h3_est.2.2.1
      _ ≤ Q3 * |p.1| ^ (2 : ℝ) * (|p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) := by gcongr
      _ = Q3 * (|p.1| ^ (c ^ 2 + 3 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) := by
          rw [mul_assoc, ← mul_assoc (|p.1| ^ (2 : ℝ)), ← Real.rpow_add hu_pos,
            show (2 : ℝ) + (c ^ 2 - 1 / 2) = c ^ 2 + 3 / 2 by ring]
  have b_φTvv : |partialV R (partialV R φTilde) p| ≤
      Q4 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 1)) := by
    dsimp only [Q4, φTilde, R]
    calc
      |partialV R (partialV R (fun q => φ q - garfinklePhi c q)) p|
          ≤ Q4 * r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1) := h4_est.2.2.1
      _ ≤ Q4 * |p.1| ^ (1 : ℝ) * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1) := by
          rw [Real.rpow_one]; gcongr
      _ = Q4 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 1)) := by
          rw [mul_assoc Q4, mul_assoc Q4, ← Real.rpow_add hu_pos, add_comm (1 : ℝ) (c ^ 2)]
  have b_φTvvv : |partialV R (partialV R (partialV R φTilde)) p| ≤
      Q7 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) := by
    dsimp only [Q7, φTilde, R]; simpa only [mul_assoc] using h7_est.2
  have b_LTvv : |partialV R (partialV R L) p - partialV R (partialV R LG) p| ≤
      Q8 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) := by
    dsimp only [Q8, L, LG, R]; simpa only [mul_assoc] using h8_est.2.2
  have b_φ1_sq : |partialV R φ p ^ 2| ≤ CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-1 : ℝ)) := by
    rw [abs_pow]
    have hpow : (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) ^ 2 =
        |p.1| ^ (-1 : ℝ) * |p.2| ^ (-1 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (|p.1| ^ _), ← Real.rpow_mul hu_pos.le,
        ← Real.rpow_natCast (|p.2| ^ _), ← Real.rpow_mul hv_pos.le]; norm_num
    calc
      |partialV R φ p| ^ 2
          ≤ (CG * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) b_φ1 2
      _ = CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-1 : ℝ)) := by rw [mul_pow, hpow]
  have b_φ12 : |partialV R φ p * partialV R (partialV R φ) p| ≤
      CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ)) := by
    rw [abs_mul]
    have hm := mul_le_mul b_φ1 b_φ2 (abs_nonneg _) (by positivity)
    have hu1 : |p.1| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (-(1 / 2 : ℝ)) = |p.1| ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hu_pos]; congr 1; norm_num
    have hv1 : |p.2| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)) = |p.2| ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hv_pos]; congr 1; norm_num
    calc
      _ ≤ CG ^ 2 * ((|p.1| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (-(1 / 2 : ℝ))) *
          (|p.2| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)))) := by
            linarith only [hm]
      _ = CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ)) := by rw [hu1, hv1]
  have b_φ_sq_sum : |2 * partialV R (partialV R φ) p ^ 2 +
      2 * partialV R φ p * partialV R (partialV R (partialV R φ)) p| ≤
      (2 * CG ^ 2 + 2 * CG ^ 2) * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-3 : ℝ)) := by
    have h2sq : |partialV R (partialV R φ) p ^ 2| ≤ CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-3 : ℝ)) := by
      rw [abs_pow]
      have hpow : (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) ^ 2 =
          |p.1| ^ (-1 : ℝ) * |p.2| ^ (-3 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (|p.1| ^ _), ← Real.rpow_mul hu_pos.le,
          ← Real.rpow_natCast (|p.2| ^ _), ← Real.rpow_mul hv_pos.le]; norm_num
      calc
        |partialV R (partialV R φ) p| ^ 2
            ≤ (CG * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)))) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) b_φ2 2
        _ = CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-3 : ℝ)) := by rw [mul_pow, hpow]
    have h13 : |partialV R φ p * partialV R (partialV R (partialV R φ)) p| ≤
        CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-3 : ℝ)) := by
      rw [abs_mul]
      have hm := mul_le_mul b_φ1 b_φ3 (abs_nonneg _) (by positivity)
      have hu1 : |p.1| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (-(1 / 2 : ℝ)) = |p.1| ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hu_pos]; congr 1; norm_num
      have hv1 : |p.2| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ)) = |p.2| ^ (-3 : ℝ) := by
        rw [← Real.rpow_add hv_pos]; congr 1; norm_num
      calc
        _ ≤ CG ^ 2 * ((|p.1| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (-(1 / 2 : ℝ))) *
            (|p.2| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ)))) := by
              linarith only [hm]
        _ = CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-3 : ℝ)) := by rw [hu1, hv1]
    have htri := abs_add_le (2 * partialV R (partialV R φ) p ^ 2)
      (2 * (partialV R φ p * partialV R (partialV R (partialV R φ)) p))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    rw [show 2 * partialV R (partialV R φ) p ^ 2 +
        2 * partialV R φ p * partialV R (partialV R (partialV R φ)) p =
        2 * partialV R (partialV R φ) p ^ 2 +
        2 * (partialV R φ p * partialV R (partialV R (partialV R φ)) p) by ring]
    linarith only [htri, h2sq, h13]
  have b_rG_φTvvv : |garfinkleR p * partialV R (partialV R (partialV R φTilde)) p| ≤
      Q7 * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2)) := by
    rw [abs_mul, abs_of_nonneg hrG_nonneg]
    calc
      garfinkleR p * |partialV R (partialV R (partialV R φTilde)) p|
          ≤ |p.1| ^ (1 : ℝ) * (Q7 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2))) := by
            rw [Real.rpow_one]; exact mul_le_mul hrG_le_u b_φTvvv (abs_nonneg _) hu_pos.le
      _ = Q7 * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2)) := by
          rw [← mul_assoc, mul_comm (|p.1| ^ (1 : ℝ)) Q7, mul_assoc Q7, ← mul_assoc (|p.1| ^ (1 : ℝ)),
            ← Real.rpow_add hu_pos, show 1 + (c ^ 2 + 1) = c ^ 2 + 2 by ring]
  have b_rG_φTvv : |garfinkleR p * partialV R (partialV R φTilde) p| ≤
      Q4 * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)) := by
    rw [abs_mul, abs_of_nonneg hrG_nonneg]
    calc
      garfinkleR p * |partialV R (partialV R φTilde) p|
          ≤ |p.1| ^ (1 : ℝ) * (Q4 * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 1))) := by
            rw [Real.rpow_one]; exact mul_le_mul hrG_le_u b_φTvv (abs_nonneg _) hu_pos.le
      _ = Q4 * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)) := by
          rw [← mul_assoc, mul_comm (|p.1| ^ (1 : ℝ)) Q4, mul_assoc Q4, ← mul_assoc (|p.1| ^ (1 : ℝ)),
            ← Real.rpow_add hu_pos, show 1 + (c ^ 2 + 1) = c ^ 2 + 2 by ring]
  have b_rG_φTv : |garfinkleR p * partialV R φTilde p| ≤
      Q3 * (|p.1| ^ (c ^ 2 + 5 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) := by
    rw [abs_mul, abs_of_nonneg hrG_nonneg]
    calc
      garfinkleR p * |partialV R φTilde p|
          ≤ |p.1| ^ (1 : ℝ) * (Q3 * (|p.1| ^ (c ^ 2 + 3 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2))) := by
            rw [Real.rpow_one]; exact mul_le_mul hrG_le_u b_φTv (abs_nonneg _) hu_pos.le
      _ = Q3 * (|p.1| ^ (c ^ 2 + 5 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) := by
          rw [← mul_assoc, mul_comm (|p.1| ^ (1 : ℝ)) Q3, mul_assoc Q3, ← mul_assoc (|p.1| ^ (1 : ℝ)),
            ← Real.rpow_add hu_pos, show 1 + (c ^ 2 + 3 / 2) = c ^ 2 + 5 / 2 by ring]
  -- Bound all 12 terms via `bound_prod_T0`
  let T0 : ℝ := |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3)
  have term_rvv_φv2 : |partialV R (partialV R r) p * partialV R φ p ^ 2| ≤ (Q2 * CG ^ 2) * T0 :=
    bound_prod_T0 hu_pos hv_pos hvu hQ2.le (sq_nonneg CG) b_rvv b_φ1_sq
      (by linarith only) (by ring)
  have term_rTv_φv_φvv :
      |4 * partialV R rTilde p * partialV R φ p * partialV R (partialV R φ) p| ≤
        (4 * RC * CG ^ 2) * T0 := by
    have h1 := bound_prod_T0 hu_pos hv_pos hvu hRC (sq_nonneg CG) b_rTv b_φ12
      (by linarith only) (by ring)
    rw [show 4 * partialV R rTilde p * partialV R φ p * partialV R (partialV R φ) p =
        4 * (partialV R rTilde p * (partialV R φ p * partialV R (partialV R φ) p)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [h1]
  have term_rT_φ2 :
      |rTilde p * (2 * partialV R (partialV R φ) p ^ 2 +
          2 * partialV R φ p * partialV R (partialV R (partialV R φ)) p)| ≤
        (RC * (2 * CG ^ 2 + 2 * CG ^ 2)) * T0 :=
    bound_prod_T0 hu_pos hv_pos hvu hRC (by positivity) b_rT0 b_φ_sq_sum
      (by linarith only) (by ring)
  have term_φTvvS : |partialV R (partialV R φTilde) p * S p| ≤ (Q4 * CS) * T0 :=
    bound_prod_T0 hu_pos hv_pos hvu hQ4.le (by dsimp [CS]; positivity) b_φTvv b_S0
      (by linarith only) (by ring)
  have term_φTvSv :
      |partialV R φTilde p * (partialV R (partialV R φ) p +
          partialV R (partialV R (garfinklePhi c)) p)| ≤ (Q3 * CS) * T0 :=
    bound_prod_T0 hu_pos hv_pos hvu hQ3.le (by dsimp [CS]; positivity) b_φTv b_S1
      (by linarith only) (by ring)
  have term_rG_φTvvvS :
      |garfinkleR p * (partialV R (partialV R (partialV R φTilde)) p * S p)| ≤ (Q7 * CS) * T0 := by
    rw [← mul_assoc]
    exact bound_prod_T0 hu_pos hv_pos hvu hQ7.le (by dsimp [CS]; positivity) b_rG_φTvvv b_S0
      (by linarith only) (by ring)
  have term_rG_φTvvSv :
      |garfinkleR p * (2 * partialV R (partialV R φTilde) p *
          (partialV R (partialV R φ) p + partialV R (partialV R (garfinklePhi c)) p))| ≤
        (2 * Q4 * CS) * T0 := by
    have h1 := bound_prod_T0 (c := c) hu_pos hv_pos hvu hQ4.le (by dsimp [CS]; positivity) b_rG_φTvv b_S1
      (by linarith only) (by ring)
    rw [show garfinkleR p * (2 * partialV R (partialV R φTilde) p *
          (partialV R (partialV R φ) p + partialV R (partialV R (garfinklePhi c)) p)) =
        2 * (garfinkleR p * partialV R (partialV R φTilde) p *
          (partialV R (partialV R φ) p + partialV R (partialV R (garfinklePhi c)) p)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1]
  have term_rG_φTvSvv :
      |garfinkleR p * (partialV R φTilde p * (partialV R (partialV R (partialV R φ)) p +
          partialV R (partialV R (partialV R (garfinklePhi c))) p))| ≤ (Q3 * CS) * T0 := by
    rw [← mul_assoc]
    exact bound_prod_T0 hu_pos hv_pos hvu hQ3.le (by dsimp [CS]; positivity) b_rG_φTv b_S2
      (by linarith only) (by ring)
  have term_rvvvL : |partialV R (partialV R (partialV R r)) p * L p| ≤ (Q6 * CG) * T0 :=
    bound_prod_T0 hu_pos hv_pos hvu hQ6.le hCG.le b_rvvv b_L1 (by linarith only) (by ring)
  have term_rvvLv : |2 * partialV R (partialV R r) p * partialV R L p| ≤ (2 * Q2 * CG) * T0 := by
    have h1 := bound_prod_T0 (c := c) hu_pos hv_pos hvu hQ2.le hCG.le b_rvv b_L2
      (by linarith only) (by ring)
    rw [mul_assoc 2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h1]
  have term_rTvLvv : |partialV R rTilde p * partialV R (partialV R L) p| ≤ (RC * CG) * T0 :=
    bound_prod_T0 hu_pos hv_pos hvu hRC hCG.le b_rTv b_L3 (by linarith only) (by ring)
  have term_LTvv : |(1 / 2 : ℝ) * (partialV R (partialV R L) p - partialV R (partialV R LG) p)| ≤
      ((1 / 2 : ℝ) * Q8) * T0 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hw := weight_compare_T0 hu_pos hv_pos hvu (a := c ^ 2 + 1) (b := -c ^ 2 - 2)
      (by linarith only) (by ring)
    have hstep := b_LTvv.trans (mul_le_mul_of_nonneg_left hw hQ8.le)
    linarith only [hstep]
  -- Combine all 12 terms
  have hcomb : |partialV R (partialV R (partialV R (partialV R r))) p| ≤ C * T0 := by
    have hid' : partialV R (partialV R (partialV R (partialV R r))) p =
        -(partialV R (partialV R r) p * partialV R φ p ^ 2 +
          4 * partialV R rTilde p * partialV R φ p * partialV R (partialV R φ) p +
          rTilde p * (2 * partialV R (partialV R φ) p ^ 2 +
            2 * partialV R φ p * partialV R (partialV R (partialV R φ)) p) +
          (partialV R (partialV R φTilde) p * S p +
            partialV R φTilde p * (partialV R (partialV R φ) p + partialV R (partialV R (garfinklePhi c)) p)) +
          (garfinkleR p * (partialV R (partialV R (partialV R φTilde)) p * S p) +
            garfinkleR p * (2 * partialV R (partialV R φTilde) p *
              (partialV R (partialV R φ) p + partialV R (partialV R (garfinklePhi c)) p)) +
            garfinkleR p * (partialV R φTilde p * (partialV R (partialV R (partialV R φ)) p +
              partialV R (partialV R (partialV R (garfinklePhi c))) p)))) +
        (partialV R (partialV R (partialV R r)) p * L p +
          2 * partialV R (partialV R r) p * partialV R L p +
          partialV R rTilde p * partialV R (partialV R L) p +
          (1 / 2 : ℝ) * (partialV R (partialV R L) p - partialV R (partialV R LG) p)) := by
      rw [hid]; ring
    rw [hid']
    have h12 := abs_sum12_le term_rvv_φv2 term_rTv_φv_φvv term_rT_φ2 term_φTvvS term_φTvSv
      term_rG_φTvvvS term_rG_φTvvSv term_rG_φTvSvv term_rvvvL term_rvvLv term_rTvLvv term_LTvv
    dsimp only [C]
    linarith only [h12]
  simpa only [T0, mul_assoc] using hcomb

end CriticalCollapse.Ri4293
