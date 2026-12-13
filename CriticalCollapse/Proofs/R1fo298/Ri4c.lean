module

public import CriticalCollapse.Proofs.Ri4293.Main
public import CriticalCollapse.Proofs.R1fu287.Main
public import CriticalCollapse.Proofs.Ria279.OwnerGeometrySeven
public import CriticalCollapse.Proofs.Ria279.F2Products
public import CriticalCollapse.Proofs.Ria279.C3LapseIdentityFive

@[expose] public section
namespace CriticalCollapse.R1fo298

open Set DoubleNull Ri211 Riabc272

/-!
# Crude fourth-order Region I radius bound (`R1F-RI4c`)

Formalizes §2.1a (`R1F-RI4c`, L.121–148):
differentiates the rewritten Raychaudhuri-v equation `r_vv = -r φ_v² + r_v L` twice in `v`
without Garfinkle subtraction and without `B10`–`B15`, yielding `|∂_v^4 r(u,v)| ≤ C |v|^{-3}`
on all of `regionI c Λ uIn` for `uIn ∈ [-U_F, 0)`.
-/

private lemma partialV_second_sub_local {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => f q - g q)) p =
      partialV D (partialV D f) p - partialV D (partialV D g) p :=
  Ria279.ribLapse2_second_sub hD hf hg hp

private lemma partialV_second_add_local {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => f q + g q)) p =
      partialV D (partialV D f) p + partialV D (partialV D g) p := by
  have he : EqOn (partialV D (fun q => f q + g q)) (fun q => partialV D f q + partialV D g q) D :=
    fun q hq => partialV_add (hD q hq) (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  rw [partialV_congr he hp, partialV_add (hD p hp)
    (differentiableWithinAt_partialV hf hD hp) (differentiableWithinAt_partialV hg hD hp)]

private lemma partialV_second_sq_local {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hg : ContDiffOn ℝ 3 g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => g q ^ 2)) p =
      2 * partialV D g p ^ 2 + 2 * g p * partialV D (partialV D g) p := by
  have he : EqOn (partialV D (fun q => g q ^ 2)) (fun q => (2 * g q) * partialV D g q) D :=
    fun q hq => partialV_sq (hD q hq) (hg.differentiableOn (by norm_num) q hq)
  have dg : DifferentiableWithinAt ℝ (fun q => 2 * g q) D p :=
    (hg.differentiableOn (by norm_num) p hp).const_mul 2
  have dgv : DifferentiableWithinAt ℝ (partialV D g) D p :=
    differentiableWithinAt_partialV (hg.of_le (by norm_num)) hD hp
  rw [partialV_congr he hp, partialV_mul (hD p hp) dg dgv,
    GT03.partialV_const_mul 2 (hD p hp) (hg.differentiableOn (by norm_num) p hp)]
  ring

/-- Rewritten Raychaudhuri-v identity differentiated twice in `v` without Garfinkle subtraction
( L.125). -/
private lemma rayV_crude_fourth_identity {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 4 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let L : ℝ × ℝ → ℝ := partialV D (fun q => Real.log (Ω2 q))
    partialV D (partialV D (partialV D (partialV D r))) p =
      -(partialV D (partialV D r) p * partialV D φ p ^ 2
        + 4 * partialV D r p * partialV D φ p * partialV D (partialV D φ) p
        + 2 * r p * partialV D (partialV D φ) p ^ 2
        + 2 * r p * partialV D φ p * partialV D (partialV D (partialV D φ)) p)
      + (partialV D (partialV D (partialV D r)) p * L p
        + 2 * partialV D (partialV D r) p * partialV D L p
        + partialV D r p * partialV D (partialV D L) p) := by
  intro L
  have hUD := hs.2.1
  have hr5 : ContDiffOn ℝ 5 r D := hs.2.2.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hr5.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr5.of_le (by norm_num)
  have hrv2 : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV (n := 2) hr3 hUD
  have hφ4 : ContDiffOn ℝ 4 φ D := hs.2.2.2.2.1
  have hφv3 : ContDiffOn ℝ 3 (partialV D φ) D := contDiffOn_partialV (n := 3) hφ4 hUD
  have hφv2 : ContDiffOn ℝ 2 (partialV D φ) D := hφv3.of_le (by norm_num)
  have hlΩ4 : ContDiffOn ℝ 4 (fun q => Real.log (Ω2 q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hL3 : ContDiffOn ℝ 3 L D := contDiffOn_partialV (n := 3) hlΩ4 hUD
  have hL2 : ContDiffOn ℝ 2 L D := hL3.of_le (by norm_num)
  have he : EqOn (partialV D (partialV D r))
      (fun q => partialV D r q * L q - r q * partialV D φ q ^ 2) D := by
    intro q hq
    have hsol := (BPIds2.gt04_constraints_of_ray hUD hr2 (hs.2.2.1.of_le (by norm_num))
      hq (hs.2.2.2.2.2.1 q hq) (hs.2.2.2.2.2.2 q hq).2.2.2.1
      (hs.2.2.2.2.2.2 q hq).2.2.2.2).2
    dsimp only [GT03.constraintV] at hsol
    dsimp only [L]
    linarith only [hsol]
  have heV : EqOn (partialV D (partialV D (partialV D r)))
      (partialV D (fun q => partialV D r q * L q - r q * partialV D φ q ^ 2)) D :=
    fun q hq => partialV_congr he hq
  have hterm1 : ContDiffOn ℝ 2 (fun q => partialV D r q * L q) D := hrv2.mul hL2
  have hterm2 : ContDiffOn ℝ 2 (fun q => r q * partialV D φ q ^ 2) D := hr2.mul (hφv2.pow 2)
  rw [partialV_congr heV hp, partialV_second_sub_local hUD hterm1 hterm2 hp]
  have e1 := Ria279.ribF2_secondProduct hUD hrv2 hL2 hp
  have e2 := Ria279.ribF2_secondProduct hUD hr2 (hφv2.pow 2) hp
  rw [partialV_sq (hUD p hp) (hφv3.differentiableOn (by norm_num) p hp),
    partialV_second_sq_local hUD hφv3 hp] at e2
  rw [e1, e2]
  ring

private lemma abs_sum7_le {x1 x2 x3 x4 x5 x6 x7 b1 b2 b3 b4 b5 b6 b7 : ℝ}
    (h1 : |x1| ≤ b1) (h2 : |x2| ≤ b2) (h3 : |x3| ≤ b3) (h4 : |x4| ≤ b4)
    (h5 : |x5| ≤ b5) (h6 : |x6| ≤ b6) (h7 : |x7| ≤ b7) :
    |-(x1 + x2 + x3 + x4) + (x5 + x6 + x7)| ≤ b1 + b2 + b3 + b4 + (b5 + b6 + b7) := by
  have ha : |-(x1 + x2 + x3 + x4) + (x5 + x6 + x7)| ≤ |x1 + x2 + x3 + x4| + |x5 + x6 + x7| := by
    simpa only [abs_neg] using abs_add_le (-(x1 + x2 + x3 + x4)) (x5 + x6 + x7)
  have hb1 : |x1 + x2 + x3 + x4| ≤ b1 + b2 + b3 + b4 := by
    linarith only [abs_add_le (x1 + x2 + x3) x4, abs_add_le (x1 + x2) x3, abs_add_le x1 x2,
      h1, h2, h3, h4]
  have hb2 : |x5 + x6 + x7| ≤ b5 + b6 + b7 := by
    linarith only [abs_add_le (x5 + x6) x7, abs_add_le x5 x6, h5, h6, h7]
  linarith only [ha, hb1, hb2]

/-- Graph node `R1F-RI4c`:
under `R1F-U` smallness (`uIn ∈ [-U_F, 0)`), every `C²` centre-data double-null solution on
`regionI c Λ uIn` satisfies `|∂_v^4 r(u, v)| ≤ C(c, |Λ|) |v|^{-3}` everywhere on
`regionI c Λ uIn`, with `C > 0` independent of `uIn` and `(u, v)`. Uses no `B10`–`B15`. -/
theorem r1fRi4c (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    ∃ C > 0, ∀ uIn ∈ Set.Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω2 r φ →
        HasCenterData R (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R,
          |partialV R (partialV R (partialV R (partialV R r))) p| ≤ C * |p.2| ^ (-3 : ℝ) := by
  intro U_F
  obtain ⟨CG, hCG, HG⟩ := Ri4293.r1fRi4c_garfinkleSize Λ hΛ c hc₁ hc₂
  let P2 := Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hc₁ hc₂
  let P6 := Ria279.mainPropositionRegionI_c3_rBound5 c Λ hΛ hc₁ hc₂
  let Q2 := Classical.choose P2
  let Q6 := Classical.choose P6
  have hQ2 : 0 < Q2 := (Classical.choose_spec P2).1
  have hQ6 : 0 < Q6 := (Classical.choose_spec P6).1
  have H2 := (Classical.choose_spec (Classical.choose_spec P2).2).2
  have H6 := (Classical.choose_spec (Classical.choose_spec P6).2).2
  let RC := radiusConstant Λ (c ^ 2)
  let K := R1fu287.r1fK c |Λ|
  have hK : 0 < K := R1fu287.r1fK_pos (abs_pos.mpr hΛ.ne)
  have hRC : 0 ≤ RC :=
    (riaBc_constants_positive (Λ := Λ) (d := c ^ 2) hK).1.trans' (by norm_num)
  let CRv := 1 / 2 + RC * K ^ (-c ^ 2)
  have hCRv : 0 < CRv := by dsimp only [CRv]; positivity
  let C :=
    (Q2 * K ^ (-c ^ 2) * CG ^ 2 + 4 * CRv * CG ^ 2 + 2 * CG ^ 2 + 2 * CG ^ 2) +
    (Q6 * K ^ (-c ^ 2) * CG + 2 * Q2 * K ^ (-c ^ 2) * CG + CRv * CG)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro uIn huIn R Ω2 r φ hs hdata p hp
  have hmem := R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn
  have huB : |uIn| ≤ bootstrapThreshold Λ (c ^ 2) K := hmem.2.2.2.1
  have hu2 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P2) 0 := hmem.2.2.2.2.2.2.1
  have hu6 : uIn ∈ Set.Ico (-R1fu287.extractThreshold P6) 0 := hmem.2.2.2.2.2.2.2.2.2.2.1
  have hcoords := Ri4293.regionI_fourth_coords hΛ hc₁ hc₂ huIn hp
  obtain ⟨hu_neg, hv_neg, hvu, _, _, _, hε⟩ := hcoords
  have hu_pos : 0 < |p.1| := abs_pos.mpr hu_neg.ne
  have hv_pos : 0 < |p.2| := abs_pos.mpr hv_neg.ne
  have hGeo := Ria279.mainPropositionRegionI_geometry7 hΛ hc₁ hc₂ huIn.2 huB hs hdata
  have hall := hGeo.1
  have hG4 := HG uIn huIn Ω2 r φ hs hdata p hp
  have h2_est := H2 uIn hu2 Ω2 r φ hs hdata p hp
  have h6_est := H6 uIn hu6 Ω2 r φ hs hdata p hp
  have hr_nonneg : 0 ≤ r p := (hdata.1 p hp).1
  have hr_le_u : r p ≤ |p.1| := by
    have hr1 := (hGeo.2 p hp).2.2.2.2.2.1
    linarith only [hr1, hvu, hv_pos]
  have hid := rayV_crude_fourth_identity (hall 4 (by norm_num)) hp
  let L : ℝ × ℝ → ℝ := partialV R (fun q => Real.log (Ω2 q))
  have h_u_inv : |p.1| ^ (-1 : ℝ) ≤ |p.2| ^ (-1 : ℝ) := by
    rw [Real.rpow_neg hu_pos.le, Real.rpow_neg hv_pos.le, Real.rpow_one, Real.rpow_one]
    exact inv_anti₀ hv_pos hvu
  have h_u1v2 : |p.1| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ) ≤ |p.2| ^ (-3 : ℝ) := by
    calc
      |p.1| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ)
          ≤ |p.2| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ) := by gcongr
      _ = |p.2| ^ (-3 : ℝ) := by rw [← Real.rpow_add hv_pos]; congr 1; norm_num
  have b_rv : |partialV R r p| ≤ CRv := by
    have hg6 : |partialV R r p - 1 / 2| ≤ RC * (r p ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) := by
      dsimp only [RC, R]; simpa only [mul_assoc] using (hGeo.2 p hp).2.2.2.2.2.2.1
    have hr2_u : r p ^ 2 ≤ |p.1| ^ 2 := pow_le_pow_left₀ hr_nonneg hr_le_u 2
    have hdiff : |partialV R r p - 1 / 2| ≤ RC * K ^ (-c ^ 2) := by
      calc
        |partialV R r p - 1 / 2|
            ≤ RC * (r p ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) := hg6
        _ ≤ RC * (|p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) := by gcongr
        _ ≤ RC * K ^ (-c ^ 2) := by gcongr
    have htri := abs_add_le (partialV R r p - 1 / 2) (1 / 2)
    rw [sub_add_cancel, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    dsimp only [CRv]
    linarith only [htri, hdiff]
  have b_rvv : |partialV R (partialV R r) p| ≤ Q2 * K ^ (-c ^ 2) * |p.2| ^ (-1 : ℝ) := by
    dsimp only [Q2, R]
    have h2' := h2_est.2.2.2.2.2.1
    have hid_pow : |p.1| * (|p.1| / |p.2|) ^ (c ^ 2 + 1) =
        (|p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) * |p.2| ^ (-1 : ℝ) := by
      rw [Real.rpow_add (div_pos hu_pos hv_pos), Real.rpow_one, Real.rpow_neg hv_pos.le,
        Real.rpow_one]
      field_simp [hu_pos.ne', hv_pos.ne']
    calc
      |partialV R (partialV R r) p|
          ≤ Q2 * r p * (|p.1| / |p.2|) ^ (c ^ 2 + 1) := h2'
      _ ≤ Q2 * |p.1| * (|p.1| / |p.2|) ^ (c ^ 2 + 1) := by gcongr
      _ = Q2 * (|p.1| * (|p.1| / |p.2|) ^ (c ^ 2 + 1)) := by ring
      _ = Q2 * ((|p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) * |p.2| ^ (-1 : ℝ)) := by rw [hid_pow]
      _ ≤ Q2 * (K ^ (-c ^ 2) * |p.2| ^ (-1 : ℝ)) := by gcongr
      _ = Q2 * K ^ (-c ^ 2) * |p.2| ^ (-1 : ℝ) := by ring
  have b_rvvv : |partialV R (partialV R (partialV R r)) p| ≤
      Q6 * K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ) := by
    dsimp only [Q6, R]
    have hid_pow : |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) =
        (|p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) * |p.2| ^ (-2 : ℝ) := by
      rw [Real.div_rpow hu_pos.le hv_pos.le, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le,
        show (c ^ 2 + 2 : ℝ) = 2 + c ^ 2 by ring, Real.rpow_add hu_pos, Real.rpow_two,
        show (-c ^ 2 - 2 : ℝ) = -c ^ 2 + (-2 : ℝ) by ring, Real.rpow_add hv_pos]
      ring
    calc
      |partialV R (partialV R (partialV R r)) p|
          ≤ Q6 * |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) := h6_est
      _ = Q6 * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2)) := by ring
      _ = Q6 * ((|p.1| ^ 2 * (|p.1| / |p.2|) ^ (c ^ 2)) * |p.2| ^ (-2 : ℝ)) := by rw [hid_pow]
      _ ≤ Q6 * (K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ)) := by gcongr
      _ = Q6 * K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ) := by ring
  have b_φ1 : |partialV R φ p| ≤ CG * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := hG4.1
  have b_φ2 : |partialV R (partialV R φ) p| ≤
      CG * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ))) := hG4.2.1
  have b_φ3 : |partialV R (partialV R (partialV R φ)) p| ≤
      CG * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ))) := hG4.2.2.1
  have b_L1 : |L p| ≤ CG * |p.2| ^ (-1 : ℝ) := hG4.2.2.2.1
  have b_L2 : |partialV R L p| ≤ CG * |p.2| ^ (-2 : ℝ) := hG4.2.2.2.2.1
  have b_L3 : |partialV R (partialV R L) p| ≤ CG * |p.2| ^ (-3 : ℝ) := hG4.2.2.2.2.2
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
      |partialV R φ p| * |partialV R (partialV R φ) p|
          ≤ CG ^ 2 * ((|p.1| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (-(1 / 2 : ℝ))) *
              (|p.2| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)))) := by linarith only [hm]
      _ = CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ)) := by rw [hu1, hv1]
  have b_φ2_sq : |partialV R (partialV R φ) p ^ 2| ≤
      CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-3 : ℝ)) := by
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
  have b_φ13 : |partialV R φ p * partialV R (partialV R (partialV R φ)) p| ≤
      CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-3 : ℝ)) := by
    rw [abs_mul]
    have hm := mul_le_mul b_φ1 b_φ3 (abs_nonneg _) (by positivity)
    have hu1 : |p.1| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (-(1 / 2 : ℝ)) = |p.1| ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hu_pos]; congr 1; norm_num
    have hv1 : |p.2| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ)) = |p.2| ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hv_pos]; congr 1; norm_num
    calc
      |partialV R φ p| * |partialV R (partialV R (partialV R φ)) p|
          ≤ CG ^ 2 * ((|p.1| ^ (-(1 / 2 : ℝ)) * |p.1| ^ (-(1 / 2 : ℝ))) *
              (|p.2| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(5 / 2 : ℝ)))) := by linarith only [hm]
      _ = CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-3 : ℝ)) := by rw [hu1, hv1]
  have t1 : |partialV R (partialV R r) p * partialV R φ p ^ 2| ≤
      (Q2 * K ^ (-c ^ 2) * CG ^ 2) * |p.2| ^ (-3 : ℝ) := by
    rw [abs_mul]
    have hm := mul_le_mul b_rvv b_φ1_sq (abs_nonneg _) (by positivity)
    have hv12 : |p.2| ^ (-1 : ℝ) * |p.2| ^ (-1 : ℝ) = |p.2| ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hv_pos]; congr 1; norm_num
    calc
      |partialV R (partialV R r) p| * |partialV R φ p ^ 2|
          ≤ (Q2 * K ^ (-c ^ 2) * CG ^ 2) * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ)) := by
            calc
              _ ≤ (Q2 * K ^ (-c ^ 2) * |p.2| ^ (-1 : ℝ)) *
                    (CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-1 : ℝ))) := hm
              _ = (Q2 * K ^ (-c ^ 2) * CG ^ 2) *
                    (|p.1| ^ (-1 : ℝ) * (|p.2| ^ (-1 : ℝ) * |p.2| ^ (-1 : ℝ))) := by ring
              _ = (Q2 * K ^ (-c ^ 2) * CG ^ 2) * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ)) := by
                    rw [hv12]
      _ ≤ (Q2 * K ^ (-c ^ 2) * CG ^ 2) * |p.2| ^ (-3 : ℝ) := by gcongr
  have t2 : |4 * partialV R r p * partialV R φ p * partialV R (partialV R φ) p| ≤
      (4 * CRv * CG ^ 2) * |p.2| ^ (-3 : ℝ) := by
    rw [show 4 * partialV R r p * partialV R φ p * partialV R (partialV R φ) p =
        4 * (partialV R r p * (partialV R φ p * partialV R (partialV R φ) p)) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hm := mul_le_mul b_rv b_φ12 (abs_nonneg _) hCRv.le
    calc
      4 * (|partialV R r p| * |partialV R φ p * partialV R (partialV R φ) p|)
          ≤ 4 * (CRv * (CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ)))) := by gcongr
      _ = (4 * CRv * CG ^ 2) * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ)) := by ring
      _ ≤ (4 * CRv * CG ^ 2) * |p.2| ^ (-3 : ℝ) := by gcongr
  have hu_cancel : |p.1| * |p.1| ^ (-1 : ℝ) = 1 := by
    rw [Real.rpow_neg hu_pos.le, Real.rpow_one, mul_inv_cancel₀ hu_pos.ne']
  have t3 : |2 * r p * partialV R (partialV R φ) p ^ 2| ≤ (2 * CG ^ 2) * |p.2| ^ (-3 : ℝ) := by
    rw [show 2 * r p * partialV R (partialV R φ) p ^ 2 =
        2 * (r p * partialV R (partialV R φ) p ^ 2) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hr_nonneg]
    have hm := mul_le_mul hr_le_u b_φ2_sq (abs_nonneg _) hu_pos.le
    calc
      2 * (r p * |partialV R (partialV R φ) p ^ 2|)
          ≤ 2 * (|p.1| * (CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-3 : ℝ)))) := by gcongr
      _ = (2 * CG ^ 2) * ((|p.1| * |p.1| ^ (-1 : ℝ)) * |p.2| ^ (-3 : ℝ)) := by ring
      _ = (2 * CG ^ 2) * |p.2| ^ (-3 : ℝ) := by rw [hu_cancel, one_mul]
  have t4 : |2 * r p * partialV R φ p * partialV R (partialV R (partialV R φ)) p| ≤
      (2 * CG ^ 2) * |p.2| ^ (-3 : ℝ) := by
    rw [show 2 * r p * partialV R φ p * partialV R (partialV R (partialV R φ)) p =
        2 * (r p * (partialV R φ p * partialV R (partialV R (partialV R φ)) p)) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hr_nonneg]
    have hm := mul_le_mul hr_le_u b_φ13 (abs_nonneg _) hu_pos.le
    calc
      2 * (r p * |partialV R φ p * partialV R (partialV R (partialV R φ)) p|)
          ≤ 2 * (|p.1| * (CG ^ 2 * (|p.1| ^ (-1 : ℝ) * |p.2| ^ (-3 : ℝ)))) := by gcongr
      _ = (2 * CG ^ 2) * ((|p.1| * |p.1| ^ (-1 : ℝ)) * |p.2| ^ (-3 : ℝ)) := by ring
      _ = (2 * CG ^ 2) * |p.2| ^ (-3 : ℝ) := by rw [hu_cancel, one_mul]
  have t5 : |partialV R (partialV R (partialV R r)) p * L p| ≤
      (Q6 * K ^ (-c ^ 2) * CG) * |p.2| ^ (-3 : ℝ) := by
    rw [abs_mul]
    have hm := mul_le_mul b_rvvv b_L1 (abs_nonneg _) (by positivity)
    have hv21 : |p.2| ^ (-2 : ℝ) * |p.2| ^ (-1 : ℝ) = |p.2| ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hv_pos]; congr 1; norm_num
    calc
      |partialV R (partialV R (partialV R r)) p| * |L p|
          ≤ (Q6 * K ^ (-c ^ 2) * |p.2| ^ (-2 : ℝ)) * (CG * |p.2| ^ (-1 : ℝ)) := hm
      _ = (Q6 * K ^ (-c ^ 2) * CG) * (|p.2| ^ (-2 : ℝ) * |p.2| ^ (-1 : ℝ)) := by ring
      _ = (Q6 * K ^ (-c ^ 2) * CG) * |p.2| ^ (-3 : ℝ) := by rw [hv21]
  have t6 : |2 * partialV R (partialV R r) p * partialV R L p| ≤
      (2 * Q2 * K ^ (-c ^ 2) * CG) * |p.2| ^ (-3 : ℝ) := by
    rw [show 2 * partialV R (partialV R r) p * partialV R L p =
        2 * (partialV R (partialV R r) p * partialV R L p) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm := mul_le_mul b_rvv b_L2 (abs_nonneg _) (by positivity)
    have hv12 : |p.2| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ) = |p.2| ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hv_pos]; congr 1; norm_num
    calc
      2 * (|partialV R (partialV R r) p| * |partialV R L p|)
          ≤ 2 * ((Q2 * K ^ (-c ^ 2) * |p.2| ^ (-1 : ℝ)) * (CG * |p.2| ^ (-2 : ℝ))) := by gcongr
      _ = (2 * Q2 * K ^ (-c ^ 2) * CG) * (|p.2| ^ (-1 : ℝ) * |p.2| ^ (-2 : ℝ)) := by ring
      _ = (2 * Q2 * K ^ (-c ^ 2) * CG) * |p.2| ^ (-3 : ℝ) := by rw [hv12]
  have t7 : |partialV R r p * partialV R (partialV R L) p| ≤ (CRv * CG) * |p.2| ^ (-3 : ℝ) := by
    rw [abs_mul]
    have hm := mul_le_mul b_rv b_L3 (abs_nonneg _) hCRv.le
    calc
      |partialV R r p| * |partialV R (partialV R L) p|
          ≤ CRv * (CG * |p.2| ^ (-3 : ℝ)) := hm
      _ = (CRv * CG) * |p.2| ^ (-3 : ℝ) := by ring
  rw [hid]
  have h7 := abs_sum7_le t1 t2 t3 t4 t5 t6 t7
  dsimp only [C]
  linarith only [h7]

end CriticalCollapse.R1fo298
