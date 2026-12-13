module

public import CriticalCollapse.Proofs.EpsChainB.RealApproximateGamma
public import CriticalCollapse.Proofs.EpsChainB.FirstStripApproximateScalar
public import CriticalCollapse.Proofs.Phias301.FaCancellation
public import CriticalCollapse.Proofs.Duphia302.Regularity

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData DoubleNull

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.1 (T4), source L.1463–1468: the actual approximate scalar
satisfies the leading cancellation and mixed derivative bound at every
real perturbed parameter. The cutoff and coefficient precede epsilon;
only regular matching traces and their numerical theta bound are inputs. -/
theorem firstStrip_approximateScalarCancellation_uniform
    (c Λ T : ℝ) (hc1 : c^2 < 1) (hΛ : Λ < 0) (hT : 0 ≤ T) :
    ∃ U > 0, ∃ B > 0, ∀ eps ∈ Icc (0:ℝ) 1,
      let ce := cEps c eps
      3/4 ≤ ce^2 → ∀ uIn ∈ Ico (-U) 0, ∀ θC φC : ℝ → ℝ,
      ContDiffOn ℝ 1 θC (Ico (vCurve ce Λ uIn) 0) →
      ContDiffOn ℝ 2 φC (Ico uIn 0) →
      (∀ v ∈ Ico (vCurve ce Λ uIn) 0, |θC v| ≤ T * |v|^(-(1/2):ℝ)) →
      let R := regionII ce Λ uIn
      let Φ := phiA ce Λ θC φC
      ∀ p ∈ R,
        |2 * partialU R (partialV R Φ) p +
          (-p.1/2)⁻¹ * (-(1/2)) * partialV R Φ p| ≤
            B * (|p.1|^(1-alphaC ce) * |partialV R Φ p|) ∧
        |partialV R (partialU R Φ) p| ≤
          B * (|p.1|^(-(3/2):ℝ) * |p.2|^(-(1/2):ℝ)) := by
  obtain ⟨UG,hUG,C,hC,HG⟩ := firstStrip_approximateGamma_uniform c Λ hc1 hΛ
  obtain ⟨P,hP,HP⟩ := firstStrip_approximateScalarPhysical_uniform c Λ T hc1 hΛ hT
  let U := min UG 1
  let K := 6 * C
  let B := K+(K+1) * P+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨U,lt_min hUG one_pos,B,hB,?_⟩
  intro eps heps ce ha uIn huIn θC φC hθ hφ hdata R Φ p hp
  have hce : |ce| ≤ |c| := by
    change |(1-eps) * c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr heps.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith [heps.1])
  have hac : ce^2 ≤ c^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ce) (abs_nonneg c)).mpr hce
  have ha1 := hac.trans_lt hc1
  have hc : ce ≠ 0 := by intro hz; simp [hz] at ha; norm_num at ha
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,min_le_left UG 1],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,min_le_right UG 1],huIn.2⟩
  have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hupos : 0 < -p.1/2 := by linarith [hp.2.1]
  have hX : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hX1 : |p.1| ≤ 1 := by rw [abs_of_neg hp.2.1]; linarith [hp.1,hu1.1]
  obtain ⟨e,he,hγe⟩ := HG eps heps ha uIn huG p hp
  let D := (4:ℝ)^(2 * ce^2-1/2) * |p.2|^(ce^2) * |p.1|^(-ce^2) +
    |Λ|/(4 * (ce^2+2)) * |p.1|^2
  have hV : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨hvc,hR,hφa,hθa,hra⟩ := Phia285.approximation_square_parameter
    (c := |ce|) (d := ce) (Λ := Λ) (uIn := uIn) (sq_abs ce) θC φC
  have hγabs : gammaA |ce| Λ = gammaA ce Λ := by
    funext q
    simp only [gammaA,uCurve,alphaC,zC,sq_abs]
  have hθ' : ContDiffOn ℝ 1 θC (Ico (vCurve |ce| Λ uIn) 0) := by rwa [hvc]
  obtain ⟨hθreg,_,hθtr⟩ := Rii295.thetaA_contDiffOn_and_transport_arbitraryC
    (abs_pos.mpr hc) ((sq_abs ce).trans_lt ha1) hΛ θC hθ'
  rw [hR,hθa] at hθreg
  rw [hR,hθa,hγabs] at hθtr
  obtain ⟨_,hdv⟩ := Rii295.phiA_contDiffOn_and_partialV_arbitraryC
    (abs_pos.mpr hc) ((sq_abs ce).trans_lt ha1) hΛ huIn.2 θC φC hθ' (hφ.of_le (by norm_num))
  change (∀ q ∈ regionII |ce| Λ uIn,
    partialV (regionII |ce| Λ uIn) (phiA |ce| Λ θC φC) q =
      thetaA |ce| Λ θC q * dvRA |ce| Λ q / Real.sqrt (-q.1/2)) at hdv
  rw [hR,hφa,hθa,hra] at hdv
  have hid := Phias301.dvPhiALeadingAsymptotic_faCancellation_identity hc hΛ hθreg hθtr hdv hp
  have hlog := Phias301.partialU_log_dvRA hc hΛ hp
  have hdiff : |Λ| * gammaA ce Λ p * (-p.1/2) +
      2 * partialU R (fun q => Real.log (dvRA ce Λ q)) p =
      |Λ| * (-p.1/2) * D⁻¹ * e := by
    rw [hlog]
    change |Λ| * gammaA ce Λ p * (-p.1/2) + -(|Λ| * (-p.1/2)/D) = _
    rw [hγe]
    ring
  have hDlo : |Λ|/(4 * (ce^2+2)) * |p.1|^2 ≤ D :=
    le_add_of_nonneg_left (by positivity)
  have hterm : 0 < |Λ|/(4 * (ce^2+2)) * |p.1|^2 := by positivity
  have hcoef : |Λ| * (-p.1/2) * D⁻¹ ≤ 6 * |p.1|⁻¹ := by
    have hh := mul_le_mul_of_nonneg_left (inv_anti₀ hterm hDlo)
      (show 0 ≤ |Λ| * (-p.1/2) by positivity)
    have heq : |Λ| * (-p.1/2) * (|Λ|/(4 * (ce^2+2)) * |p.1|^2)⁻¹ =
        2 * (ce^2+2) * |p.1|⁻¹ := by
      rw [show -p.1 = |p.1| by rw [abs_of_neg hp.2.1]]
      field_simp [hX.ne',abs_ne_zero.mpr hΛ.ne]
      ring
    rw [heq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hpow : |p.1|⁻¹ * |p.1|^(2-alphaC ce) = |p.1|^(1-alphaC ce) := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hX]
    congr 1
    ring
  have hcancel : |2 * partialU R (partialV R Φ) p +
        (-p.1/2)⁻¹ * (-(1/2)) * partialV R Φ p| ≤
      K * (|p.1|^(1-alphaC ce) * |partialV R Φ p|) := by
    rw [hid,hdiff,abs_mul,abs_mul,
      abs_of_nonneg (show 0 ≤ |Λ| * (-p.1/2) * D⁻¹ by positivity)]
    calc
      _ ≤ |partialV R Φ p| * ((6 * |p.1|⁻¹) * (C * |p.1|^(2-alphaC ce))) := by gcongr
      _ = _ := by dsimp [K]; rw [← hpow]; ring
  refine ⟨hcancel.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; nlinarith [mul_pos (show 0<K+1 by linarith) hP]) (by positivity)),?_⟩
  have hsym := Duphia302.phiA_mixed_partial_comm hc ha1 hΛ huIn.2 θC φC hθ hφ hp
  have hdvb := (HP eps heps ha uIn hu1 θC φC hθ (hφ.of_le (by norm_num)) hdata).2 p hp
  have hβ : 0 < 2-alphaC ce := by
    unfold alphaC
    nlinarith only [mul_pos (sub_pos.mpr ha1) (show 0 < ce^2+2 by positivity)]
  have hweak : |p.1|^(1-alphaC ce) ≤ |p.1|⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hX hX1 (by linarith)
  have hlin : (-p.1/2)⁻¹ * (-(1/2):ℝ) = -(|p.1|⁻¹) := by
    rw [abs_of_neg hp.2.1]
    field_simp [hp.2.1.ne]
  have htri := abs_sub (2 * partialU R (partialV R Φ) p +
      (-p.1/2)⁻¹ * (-(1/2)) * partialV R Φ p)
      ((-p.1/2)⁻¹ * (-(1/2)) * partialV R Φ p)
  have habs : |(-p.1/2)⁻¹ * (-(1/2)) * partialV R Φ p| = |p.1|⁻¹ * |partialV R Φ p| := by
    rw [hlin,abs_mul,abs_neg,abs_of_nonneg (by positivity)]
  have htwo : 2 * |partialU R (partialV R Φ) p| ≤ (K+1) * |p.1|⁻¹ * |partialV R Φ p| := by
    rw [add_sub_cancel_right,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),habs] at htri
    have hw := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hweak (abs_nonneg (partialV R Φ p))) hK.le
    linarith only [htri,hcancel,hw]
  have hpow2 : |p.1|⁻¹ * |p.1|^(-(1/2):ℝ) = |p.1|^(-(3/2):ℝ) := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hX]
    congr 1
    ring
  rw [hsym]
  calc
    _ ≤ (K+1) * |p.1|⁻¹ * |partialV R Φ p| := by
      nlinarith only [htwo,abs_nonneg (partialU R (partialV R Φ) p)]
    _ ≤ (K+1) * |p.1|⁻¹ * (P * (|p.1|^(-(1/2):ℝ) * |p.2|^(-(1/2):ℝ))) :=
      mul_le_mul_of_nonneg_left hdvb (by positivity)
    _ = ((K+1) * P) * (|p.1|^(-(3/2):ℝ) * |p.2|^(-(1/2):ℝ)) := by rw [← hpow2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)

end CriticalCollapse.EpsChainB
