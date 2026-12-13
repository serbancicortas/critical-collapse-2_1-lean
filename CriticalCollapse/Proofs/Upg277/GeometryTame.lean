module

public import CriticalCollapse.Proofs.Upg277.GeometryLowForcing
public import CriticalCollapse.Proofs.Upg277.TameJetProduct

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b GtChain176

/-- Graph node C3-UPG(iv), tame geometry remainders (619–622): the actual C1 top-transport remainders are
affine in the high jet cap T. Coefficients are fixed using only the
low radius, lapse, scalar and scalar-forcing caps. The high inputs
are explicit: C3 lapse/log-lapse/scalar, C4 radius and C2 scalar
forcing; they enter linearly and are not hidden in the coefficient. -/
theorem c3Upg_geometryRemainder_tame_uniform (K J F : ℝ)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hF : 0 ≤ F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Λ : ℝ) (Q : Set (ℝ × ℝ)), |Λ| ≤ K → UniqueDiffOn ℝ Q →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 3 Ω Q → ContDiffOn ℝ 4 r Q → ContDiffOn ℝ 3 φ Q →
      (∀ p ∈ Q, 0 < Ω p) → (∀ p ∈ Q, 0 < r p) →
      JetDist 2 Q Ω (fun _ => 0) J → JetDist 3 Q r (fun _ => 0) K →
      JetDist 2 Q φ (fun _ => 0) K → JetDist 2 Q (fun p => Real.log (Ω p)) (fun _ => 0) K →
      JetDist 1 Q (phiForcing Q r φ) (fun _ => 0) F →
      ∀ T : ℝ, 0 ≤ T → JetDist 3 Q Ω (fun _ => 0) T →
      JetDist 4 Q r (fun _ => 0) T → JetDist 3 Q φ (fun _ => 0) T →
      JetDist 3 Q (fun p => Real.log (Ω p)) (fun _ => 0) T →
      JetDist 2 Q (phiForcing Q r φ) (fun _ => 0) T →
      ∀ d : Bool, JetDist 1 Q (omegaRemainder3 Λ Q d Ω r φ) (fun _ => 0) (B*(1+T)) ∧
        JetDist 1 Q (radiusRemainder3 Λ Q d Ω r) (fun _ => 0) (B*(1+T)) := by
  obtain ⟨R,hR,hlow⟩ := c3Upg_geometryForcing_low_uniform K J F hK hJ hF
  let C0 := K*F+R*K+K*J*K
  let C1 := 4*F+3*K+4*R+16*K^3+4*K^2+4*K*J
  let B := C0+C1
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro Λ Q hΛ hQ Ω r φ cΩ cr cp hΩ hr bΩ br bp bw bF T hT bTΩ bTr bTp bTw bTF d
  have hΛ2 : |Λ/2| ≤ K := by rw [abs_div]; norm_num; linarith [abs_nonneg Λ]
  have cw := cΩ.log (fun p hp => (hΩ p hp).ne')
  have cφ (e : Bool) : ContDiffOn ℝ 2 (pd Q e φ) Q := pd_contDiffOn hQ cp e
  have cω (e : Bool) : ContDiffOn ℝ 2 (pd Q e (fun p => Real.log (Ω p))) Q := pd_contDiffOn hQ cw e
  have creg := c3Hol_geometry_regular (Λ := Λ) hQ cΩ cr cp hΩ hr
  have cf := (c3Hol_scalarRemainders_regular hQ cr cp hr).1
  have bR := (hlow Λ Q hΛ hQ Ω r φ cΩ cr cp hΩ hr bΩ br bp bw bF).1
  have bRH : JetDist 3 Q (radiusForcing Λ Ω r) (fun _ => 0) (K*(8*T*K)) := by
    have bm := jetBound_mul hQ hT hK cΩ (cr.of_le (by norm_num)) bTΩ br
    have bs := c3Hol_jet_scale hQ (by positivity : 0 ≤ 2^3*T*K) hΛ2 (cΩ.mul (cr.of_le (by norm_num))) bm
    have bs' : JetDist 3 Q (fun p => (Λ/2)*(Ω p*r p)) (fun _ => 0) (K*(8*T*K)) := by
      simpa only [show (2:ℝ)^3=8 by norm_num] using bs
    exact bs'.congr (fun p _ => by unfold radiusForcing; ring) (fun _ _ => rfl)
  let W2 := K*F+2*(T*F+K*T)+K*T
  let W3 := 2*F*T+W2
  let TH := K*(J*K+4*(T*K+J*T))
  let R2 := R*K+2*((K*(8*T*K))*K+R*T)+TH
  let R3 := 2*R*T+R2
  have hW3 : 0 ≤ W3 := by dsimp [W3,W2]; positivity
  have hR3 : 0 ≤ R3 := by dsimp [R3,R2,TH]; positivity
  have bW2 : JetDist 2 Q (omegaRemainder2 Λ Q d Ω r φ) (fun _ => 0) W2 := by
    have bm := c3Upg_jet_product_tame hQ 1 hK hF hT hT (cφ d) cf
      (bp.pd_zero d) bF (bTp.pd_zero d) bTF
    have bn := jetDist_neg hQ ((cφ d).mul cf) contDiffOn_const bm
    have bs := c3Hol_jet_scale hQ hT hΛ2 (pd_contDiffOn hQ cΩ d) (bTΩ.pd_zero d)
    have hh := c3Hol_jet_add hQ ((cφ d).mul cf).neg
      (contDiffOn_const.mul (pd_contDiffOn hQ cΩ d))
      (by simpa only [neg_zero] using bn) bs
    have hh' : JetDist 2 Q (omegaRemainder2 Λ Q d Ω r φ) (fun _ => 0)
        (K*F+2^1*(T*F+K*T)+K*T) :=
      hh.congr (fun p _ => rfl) (fun _ _ => rfl)
    simpa only [pow_one,W2] using hh'
  have bW3 : JetDist 1 Q (omegaRemainder3 Λ Q d Ω r φ) (fun _ => 0) W3 := by
    have cdd : ContDiffOn ℝ 1 (pd Q d (pd Q d φ)) Q := pd_contDiffOn hQ (cφ d) d
    have bm := jetBound_mul hQ hF hT (cf.of_le (by norm_num)) cdd bF ((bTp.pd_zero d).pd_zero d)
    have bn := jetDist_neg hQ ((cf.of_le (by norm_num)).mul cdd) contDiffOn_const bm
    have hh := c3Hol_jet_add hQ ((cf.of_le (by norm_num)).mul cdd).neg
      (pd_contDiffOn hQ (creg.2.2 d).1 d)
      (by simpa only [neg_zero] using bn) (bW2.pd_zero d)
    have hh' : JetDist 1 Q (omegaRemainder3 Λ Q d Ω r φ) (fun _ => 0) (2^1*F*T+W2) :=
      hh.congr (fun p _ => rfl) (fun _ _ => rfl)
    simpa only [pow_one,W3] using hh'
  have bTH : JetDist 3 Q (fun p => Λ/2*Ω p*pd Q d r p) (fun _ => 0) TH := by
    have bm := c3Upg_jet_product_tame hQ 2 hJ hK hT hT cΩ (pd_contDiffOn hQ cr d)
      bΩ (br.pd_zero d) bTΩ (bTr.pd_zero d)
    have bs := c3Hol_jet_scale hQ (by positivity : 0 ≤ J*K+2^2*(T*K+J*T)) hΛ2
      (cΩ.mul (pd_contDiffOn hQ cr d)) bm
    have bs' : JetDist 3 Q (fun p => Λ/2*(Ω p*pd Q d r p)) (fun _ => 0) TH := by
      simpa only [show (2:ℝ)^2=4 by norm_num,TH] using bs
    exact bs'.congr (fun p _ => by ring) (fun _ _ => rfl)
  have cRd : ContDiffOn ℝ 2 (pd Q d (radiusForcing Λ Ω r)) Q := pd_contDiffOn hQ creg.2.1 d
  have bR2 : JetDist 2 Q (radiusRemainder2 Λ Q d Ω r) (fun _ => 0) R2 := by
    have bm := c3Upg_jet_product_tame hQ 1 hR hK (by positivity) hT cRd (cω d)
      (bR.pd_zero d) (bw.pd_zero d) (bRH.pd_zero d) (bTw.pd_zero d)
    have hh := c3Hol_jet_add hQ (cRd.mul (cω d))
      (pd_contDiffOn hQ ((contDiffOn_const.mul cΩ).mul (pd_contDiffOn hQ cr d)) d)
      bm (bTH.pd_zero d)
    have hh' : JetDist 2 Q (radiusRemainder2 Λ Q d Ω r) (fun _ => 0)
        (R*K+2^1*((K*(8*T*K))*K+R*T)+TH) :=
      hh.congr (fun p _ => rfl) (fun _ _ => rfl)
    simpa only [pow_one,R2] using hh'
  have bR3 : JetDist 1 Q (radiusRemainder3 Λ Q d Ω r) (fun _ => 0) R3 := by
    have bm := jetBound_mul hQ hR hT (cRd.of_le (by norm_num))
      (pd_contDiffOn hQ (cω d) d) (bR.pd_zero d) ((bTw.pd_zero d).pd_zero d)
    have hh := c3Hol_jet_add hQ ((cRd.of_le (by norm_num)).mul (pd_contDiffOn hQ (cω d) d))
      (pd_contDiffOn hQ (creg.2.2 d).2.2.1 d) bm (bR2.pd_zero d)
    have hh' : JetDist 1 Q (radiusRemainder3 Λ Q d Ω r) (fun _ => 0) (2^1*R*T+R2) :=
      hh.congr (fun p _ => rfl) (fun _ _ => rfl)
    simpa only [pow_one,R3] using hh'
  have hbound : W3+R3 ≤ B*(1+T) := by
    have heq : W3+R3=C0+C1*T := by dsimp [W3,W2,R3,R2,TH,C0,C1]; ring
    rw [heq]
    dsimp [B]
    nlinarith [mul_nonneg hC0 hT]
  exact ⟨bW3.mono ((le_add_of_nonneg_right hR3).trans hbound),
    bR3.mono ((le_add_of_nonneg_left hW3).trans hbound)⟩

end CriticalCollapse.Upg277
