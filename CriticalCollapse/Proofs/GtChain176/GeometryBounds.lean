module

public import CriticalCollapse.Proofs.GtChain176.Geometry
public import CriticalCollapse.Proofs.GtChain176.JetTools

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b

/-- Graph node C3-HOL: a scalar multiplier bounded
by A scales a bounded classical jet by at most A. -/
theorem c3Hol_jet_scale {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q) {n : ℕ}
    {f : ℝ × ℝ → ℝ} {A B c : ℝ} (hB : 0 ≤ B) (hc : |c| ≤ A)
    (cf : ContDiffOn ℝ n f Q) (bf : JetDist n Q f (fun _ => 0) B) :
    JetDist n Q (fun p => c*f p) (fun _ => 0) (A*B) := by
  have h := jetDist_const_mul hQ cf contDiffOn_const bf c
  have h' : JetDist n Q (fun p => c*f p) (fun _ => 0) (|c| * B) := by
    simpa only [mul_zero] using h
  exact h'.mono (mul_le_mul_of_nonneg_right hc hB)

/-- Graph node C3-HOL: uniform bounds on the
geometry forcing jets and the C¹ remainders in both pure directions.
K controls the classical C³ field jets, J the lapse jets, and F the scalar
forcing jets; these are numerical controls derived from the source C³ sup
norms and radius gap. Every constant precedes every field and domain. -/
theorem c3Hol_geometry_uniform (K J F : ℝ) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hF : 0 ≤ F) :
    ∃ B ≥ 0, ∀ (Λ : ℝ) (Q : Set (ℝ × ℝ)), |Λ| ≤ K → UniqueDiffOn ℝ Q →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 3 Ω Q → ContDiffOn ℝ 4 r Q → ContDiffOn ℝ 3 φ Q →
      (∀ p ∈ Q, 0 < Ω p) → (∀ p ∈ Q, 0 < r p) →
      JetDist 3 Q Ω (fun _ => 0) J → JetDist 4 Q r (fun _ => 0) K →
      JetDist 3 Q φ (fun _ => 0) K →
      JetDist 3 Q (fun q => Real.log (Ω q)) (fun _ => 0) K →
      JetDist 2 Q (phiForcing Q r φ) (fun _ => 0) F →
      JetDist 2 Q (omegaForcing Λ Q Ω φ) (fun _ => 0) B ∧
      JetDist 3 Q (radiusForcing Λ Ω r) (fun _ => 0) B ∧
      ∀ d : Bool, JetDist 1 Q (omegaRemainder3 Λ Q d Ω r φ) (fun _ => 0) B ∧
        JetDist 1 Q (radiusRemainder3 Λ Q d Ω r) (fun _ => 0) B := by
  let W := (2^2)*K*K+K*J
  let R := K*((2^3)*J*K)
  let W₂ := (2^2)*K*F+K*J
  let W₃ := (2^1)*F*K+W₂
  let R₂ := (2^2)*R*K+R
  let R₃ := (2^1)*R*K+R₂
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hW₂ : 0 ≤ W₂ := by dsimp [W₂]; positivity
  have hW₃ : 0 ≤ W₃ := by dsimp [W₃]; positivity
  have hR₂ : 0 ≤ R₂ := by dsimp [R₂]; positivity
  have hR₃ : 0 ≤ R₃ := by dsimp [R₃]; positivity
  let B := 1+W+R+W₃+R₃
  have hWB : W ≤ B := by dsimp [B]; linarith
  have hRB : R ≤ B := by dsimp [B]; linarith
  have hW₃B : W₃ ≤ B := by dsimp [B]; linarith
  have hR₃B : R₃ ≤ B := by dsimp [B]; linarith
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro Λ Q hΛ hQ Ω r φ cΩ cr cp hΩ hr bΩ br bp bw bF
  have hΛ2 : |Λ/2| ≤ K := by rw [abs_div]; norm_num; linarith [abs_nonneg Λ]
  have cw : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) Q := cΩ.log (fun p hp => (hΩ p hp).ne')
  have cφ (d : Bool) := pd_contDiffOn hQ cp d
  have cω (d : Bool) := pd_contDiffOn hQ cw d
  have hreg := c3Hol_geometry_regular (Λ := Λ) hQ cΩ cr cp hΩ hr
  have cf := (c3Hol_scalarRemainders_regular hQ cr cp hr).1
  have bW : JetDist 2 Q (omegaForcing Λ Q Ω φ) (fun _ => 0) W := by
    have b1 := jetBound_mul hQ hK hK (cφ true) (cφ false) (bp.pd_zero true) (bp.pd_zero false)
    have bn : JetDist 2 Q (fun p => -(pd Q true φ p*pd Q false φ p)) (fun _ => 0) ((2^2)*K*K) := by
      simpa only [neg_zero] using jetDist_neg hQ ((cφ true).mul (cφ false)) contDiffOn_const b1
    have b2 := c3Hol_jet_scale hQ hJ hΛ2 (cΩ.of_le (by norm_num)) bΩ.lower
    exact c3Hol_jet_add hQ ((cφ true).mul (cφ false)).neg
      (contDiffOn_const.mul (cΩ.of_le (by norm_num))) bn b2
  have bR : JetDist 3 Q (radiusForcing Λ Ω r) (fun _ => 0) R := by
    have hm := jetBound_mul hQ hJ hK cΩ (cr.of_le (by norm_num)) bΩ br.lower
    have hs := c3Hol_jet_scale hQ (by positivity : 0 ≤ (2^3)*J*K) hΛ2
      (cΩ.mul (cr.of_le (by norm_num))) hm
    apply hs.congr (fun p _ => ?_) (fun _ _ => rfl)
    unfold radiusForcing; ring
  refine ⟨bW.mono hWB,bR.mono hRB,fun d => ?_⟩
  have bW2 : JetDist 2 Q (omegaRemainder2 Λ Q d Ω r φ) (fun _ => 0) W₂ := by
    have b1 := jetBound_mul hQ hK hF (cφ d) cf (bp.pd_zero d) bF
    have bn : JetDist 2 Q (fun p => -(pd Q d φ p*phiForcing Q r φ p)) (fun _ => 0) ((2^2)*K*F) := by
      simpa only [neg_zero] using jetDist_neg hQ ((cφ d).mul cf) contDiffOn_const b1
    exact c3Hol_jet_add hQ ((cφ d).mul cf).neg (contDiffOn_const.mul (pd_contDiffOn hQ cΩ d)) bn
      (c3Hol_jet_scale hQ hJ hΛ2 (pd_contDiffOn hQ cΩ d) (bΩ.pd_zero d))
  have bW3 : JetDist 1 Q (omegaRemainder3 Λ Q d Ω r φ) (fun _ => 0) W₃ := by
    have bm := jetBound_mul hQ hF hK (cf.of_le (by norm_num)) (pd_contDiffOn hQ (cφ d) d)
      bF.lower ((bp.pd_zero d).pd_zero d)
    have bn : JetDist 1 Q (fun p => -(phiForcing Q r φ p*pd Q d (pd Q d φ) p)) (fun _ => 0) ((2^1)*F*K) := by
      simpa only [neg_zero] using jetDist_neg hQ
        ((cf.of_le (by norm_num)).mul (pd_contDiffOn hQ (cφ d) d)) contDiffOn_const bm
    exact c3Hol_jet_add hQ ((cf.of_le (by norm_num)).mul (pd_contDiffOn hQ (cφ d) d)).neg
      (pd_contDiffOn hQ (hreg.2.2 d).1 d) bn (bW2.pd_zero d)
  have cT : ContDiffOn ℝ 3 (fun p => Λ/2*Ω p*pd Q d r p) Q :=
    (contDiffOn_const.mul cΩ).mul (pd_contDiffOn hQ cr d)
  have bT : JetDist 3 Q (fun p => Λ/2*Ω p*pd Q d r p) (fun _ => 0) R := by
    have bm := jetBound_mul hQ hJ hK cΩ (pd_contDiffOn hQ cr d) bΩ (br.pd_zero d)
    have bs := c3Hol_jet_scale hQ (by positivity : 0 ≤ (2^3)*J*K) hΛ2
      (cΩ.mul (pd_contDiffOn hQ cr d)) bm
    apply bs.congr (fun p _ => ?_) (fun _ _ => rfl)
    ring
  have bR2 : JetDist 2 Q (radiusRemainder2 Λ Q d Ω r) (fun _ => 0) R₂ :=
    c3Hol_jet_add hQ ((pd_contDiffOn hQ hreg.2.1 d).mul (cω d))
      (pd_contDiffOn hQ cT d)
      (jetBound_mul hQ hR hK (pd_contDiffOn hQ hreg.2.1 d) (cω d) (bR.pd_zero d) (bw.pd_zero d))
      (bT.pd_zero d)
  have bR3 : JetDist 1 Q (radiusRemainder3 Λ Q d Ω r) (fun _ => 0) R₃ :=
    c3Hol_jet_add hQ (((pd_contDiffOn hQ hreg.2.1 d).of_le (by norm_num)).mul (pd_contDiffOn hQ (cω d) d))
      (pd_contDiffOn hQ (hreg.2.2 d).2.2.1 d)
      (jetBound_mul hQ hR hK ((pd_contDiffOn hQ hreg.2.1 d).of_le (by norm_num))
        (pd_contDiffOn hQ (cω d) d) (bR.pd_zero d).lower ((bw.pd_zero d).pd_zero d))
      (bR2.pd_zero d)
  exact ⟨bW3.mono hW₃B,bR3.mono hR₃B⟩

end CriticalCollapse.GtChain176
