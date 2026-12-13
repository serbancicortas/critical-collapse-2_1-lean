module

public import CriticalCollapse.Proofs.GtChain176.GeometryBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b GtChain176

/-- Graph node C3-UPG(iv), geometry transport low-order remainder
control (619–622): both top geometry transport
remainders have uniform value bounds using only second lapse/scalar,
third radius and first scalar-forcing jets. No third log-lapse, third
scalar or fourth radius cap enters the constant. -/
theorem c3Upg_geometryForcing_low_uniform (K J F : ℝ)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hF : 0 ≤ F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Λ : ℝ) (Q : Set (ℝ × ℝ)), |Λ| ≤ K → UniqueDiffOn ℝ Q →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 3 Ω Q → ContDiffOn ℝ 4 r Q → ContDiffOn ℝ 3 φ Q →
      (∀ p ∈ Q, 0 < Ω p) → (∀ p ∈ Q, 0 < r p) →
      JetDist 2 Q Ω (fun _ => 0) J → JetDist 3 Q r (fun _ => 0) K →
      JetDist 2 Q φ (fun _ => 0) K → JetDist 2 Q (fun p => Real.log (Ω p)) (fun _ => 0) K →
      JetDist 1 Q (phiForcing Q r φ) (fun _ => 0) F →
      JetDist 2 Q (radiusForcing Λ Ω r) (fun _ => 0) B ∧
      ∀ d : Bool, JetDist 0 Q (omegaRemainder3 Λ Q d Ω r φ) (fun _ => 0) B ∧
        JetDist 0 Q (radiusRemainder3 Λ Q d Ω r) (fun _ => 0) B := by
  let R := K*((2^2)*J*K)
  let W2 := (2^1)*K*F+K*J
  let W3 := F*K+W2
  let R2 := (2^1)*R*K+R
  let R3 := R*K+R2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hW2 : 0 ≤ W2 := by dsimp [W2]; positivity
  have hW3 : 0 ≤ W3 := by dsimp [W3]; positivity
  have hR2 : 0 ≤ R2 := by dsimp [R2]; positivity
  have hR3 : 0 ≤ R3 := by dsimp [R3]; positivity
  let B := R+W3+R3
  have hRB : R ≤ B := by dsimp [B]; linarith
  have hWB : W3 ≤ B := by dsimp [B]; linarith
  have hR3B : R3 ≤ B := by dsimp [B]; linarith
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro Λ Q hΛ hQ Ω r φ cΩ cr cp hΩ hr bΩ br bp bw bF
  have hΛ2 : |Λ/2| ≤ K := by rw [abs_div]; norm_num; linarith [abs_nonneg Λ]
  have cw := cΩ.log (fun p hp => (hΩ p hp).ne')
  have cφ (d : Bool) : ContDiffOn ℝ 1 (pd Q d φ) Q := pd_contDiffOn hQ (cp.of_le (by norm_num)) d
  have cω (d : Bool) : ContDiffOn ℝ 1 (pd Q d (fun p => Real.log (Ω p))) Q :=
    pd_contDiffOn hQ (cw.of_le (by norm_num)) d
  have creg := c3Hol_geometry_regular (Λ := Λ) hQ cΩ cr cp hΩ hr
  have cf := (c3Hol_scalarRemainders_regular hQ cr cp hr).1
  have bR : JetDist 2 Q (radiusForcing Λ Ω r) (fun _ => 0) R := by
    have bm := jetBound_mul hQ hJ hK (cΩ.of_le (by norm_num)) (cr.of_le (by norm_num)) bΩ br.lower
    have bs := c3Hol_jet_scale hQ (by positivity : 0 ≤ (2^2)*J*K) hΛ2
      ((cΩ.of_le (by norm_num)).mul (cr.of_le (by norm_num))) bm
    apply bs.congr (fun p _ => ?_) (fun _ _ => rfl)
    unfold radiusForcing; ring
  refine ⟨bR.mono hRB,?_⟩
  intro d
  have bW2 : JetDist 1 Q (omegaRemainder2 Λ Q d Ω r φ) (fun _ => 0) W2 := by
    have bm := jetBound_mul hQ hK hF (cφ d) (cf.of_le (by norm_num)) (bp.pd_zero d) bF
    have bn := jetDist_neg hQ ((cφ d).mul (cf.of_le (by norm_num))) contDiffOn_const bm
    exact c3Hol_jet_add hQ ((cφ d).mul (cf.of_le (by norm_num))).neg
      (contDiffOn_const.mul (pd_contDiffOn hQ (cΩ.of_le (by norm_num)) d))
      (by simpa only [neg_zero] using bn)
      (c3Hol_jet_scale hQ hJ hΛ2 (pd_contDiffOn hQ (cΩ.of_le (by norm_num)) d) (bΩ.pd_zero d))
  have bW3 : JetDist 0 Q (omegaRemainder3 Λ Q d Ω r φ) (fun _ => 0) W3 := by
    have cdd : ContDiffOn ℝ 0 (pd Q d (pd Q d φ)) Q := pd_contDiffOn hQ (cφ d) d
    have bm := jetBound_mul hQ hF hK (cf.of_le (by norm_num)) cdd bF.lower ((bp.pd_zero d).pd_zero d)
    have bn := jetDist_neg hQ ((cf.of_le (by norm_num)).mul cdd) contDiffOn_const bm
    exact c3Hol_jet_add hQ ((cf.of_le (by norm_num)).mul cdd).neg
      (pd_contDiffOn hQ ((creg.2.2 d).1.of_le (by norm_num)) d)
      (by simpa only [neg_zero,pow_zero,one_mul] using bn) (bW2.pd_zero d)
  have cT : ContDiffOn ℝ 2 (fun p => Λ/2*Ω p*pd Q d r p) Q :=
    (contDiffOn_const.mul (cΩ.of_le (by norm_num))).mul (pd_contDiffOn hQ (cr.of_le (by norm_num)) d)
  have bT : JetDist 2 Q (fun p => Λ/2*Ω p*pd Q d r p) (fun _ => 0) R := by
    have bm := jetBound_mul hQ hJ hK (cΩ.of_le (by norm_num))
      (pd_contDiffOn hQ (cr.of_le (by norm_num)) d) bΩ (br.pd_zero d)
    have bs := c3Hol_jet_scale hQ (by positivity : 0 ≤ (2^2)*J*K) hΛ2
      ((cΩ.of_le (by norm_num)).mul (pd_contDiffOn hQ (cr.of_le (by norm_num)) d)) bm
    apply bs.congr (fun p _ => ?_) (fun _ _ => rfl)
    ring
  have cRd : ContDiffOn ℝ 1 (pd Q d (radiusForcing Λ Ω r)) Q :=
    pd_contDiffOn hQ (creg.2.1.of_le (by norm_num)) d
  have bR2 : JetDist 1 Q (radiusRemainder2 Λ Q d Ω r) (fun _ => 0) R2 :=
    c3Hol_jet_add hQ (cRd.mul (cω d))
      (pd_contDiffOn hQ cT d)
      (jetBound_mul hQ hR hK cRd
        (cω d) (bR.pd_zero d) (bw.pd_zero d)) (bT.pd_zero d)
  have bR3 : JetDist 0 Q (radiusRemainder3 Λ Q d Ω r) (fun _ => 0) R3 := by
    have bm := jetBound_mul hQ hR hK (cRd.of_le (by norm_num))
      (pd_contDiffOn hQ (cω d) d) (bR.pd_zero d).lower ((bw.pd_zero d).pd_zero d)
    exact c3Hol_jet_add hQ
      ((cRd.of_le (by norm_num)).mul (pd_contDiffOn hQ (cω d) d))
      (pd_contDiffOn hQ ((creg.2.2 d).2.2.1.of_le (by norm_num)) d)
      (by simpa only [pow_zero,one_mul] using bm) (bR2.pd_zero d)
  exact ⟨bW3.mono hWB,bR3.mono hR3B⟩

end CriticalCollapse.Upg277
