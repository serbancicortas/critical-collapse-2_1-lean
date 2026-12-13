module

public import CriticalCollapse.Proofs.Upg277.ScalarLowForcing
public import CriticalCollapse.Proofs.Upg277.TameJetProduct

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b GtChain176

/-- Graph node C3-UPG(iv), tame scalar coefficient (619–622): only the fourth radius jet enters the third
coefficient jet, and it enters affinely. The inverse-radius jets use
only the fixed radius C3 cap and the positive radius gap. -/
theorem c3Upg_scalarCoeff_tame_uniform (r0 K : ℝ) (hr0 : 0 < r0) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Q : Set (ℝ × ℝ)), UniqueDiffOn ℝ Q →
      ∀ r : ℝ × ℝ → ℝ, ContDiffOn ℝ 4 r Q →
      JetDist 3 Q r (fun _ => 0) K → (∀ p ∈ Q, r0 ≤ r p) →
      ∀ T : ℝ, 0 ≤ T → JetDist 4 Q r (fun _ => 0) T →
      ∀ d : Bool, JetDist 3 Q (scalarCoeff Q d r) (fun _ => 0) (B*(1+T)) := by
  obtain ⟨I,hI,hi⟩ := gt22_inverseJets_uniform 3 r0 K hr0 hK
  let B := |(-1/2:ℝ)| *(K*I+4*I+4*K*I)
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro Q hQ r cr br hr T hT bT d
  have cr3 : ContDiffOn ℝ 3 r Q := cr.of_le (by norm_num)
  have ci := cr3.inv (fun p hp => (hr0.trans_le (hr p hp)).ne')
  have bi : JetDist 3 Q (fun p => (r p)⁻¹) (fun _ => 0) I := hi Q hQ r cr3 br hr
  have bm := c3Upg_jet_product_tame hQ 2 hK hI hT hI
    (pd_contDiffOn hQ cr (!d)) ci (br.pd_zero (!d)) bi.lower (bT.pd_zero (!d)) bi
  have bs := jetDist_const_mul hQ ((pd_contDiffOn hQ cr (!d)).mul ci) contDiffOn_const bm (-1/2)
  have hbound : |(-1/2:ℝ)| *(K*I+2^2*(T*I+K*I)) ≤ B*(1+T) := by
    dsimp [B]
    norm_num
    nlinarith [mul_nonneg (by positivity : 0 ≤ K*I+4*K*I) hT, mul_nonneg hK hI]
  apply (bs.mono hbound).congr (fun p hp => ?_) (fun _ _ => by simp)
  dsimp only [scalarCoeff,Pi.inv_apply]
  field_simp [(hr0.trans_le (hr p hp)).ne']

/-- Graph node C3-UPG(iv), tame actual scalar remainder
(619–622): the C1 remainder cap is affine in the
top C4 radius and C3 scalar caps. All coefficients are chosen using
only the radius gap and the lower C3 radius/C2 scalar cap. Thus its
ordinary Holder cap can be obtained without a nonlinear high cap. -/
theorem c3Upg_scalarRemainder_tame_uniform (r0 K : ℝ) (hr0 : 0 < r0) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Q : Set (ℝ × ℝ)), UniqueDiffOn ℝ Q →
      ∀ r φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 4 r Q → ContDiffOn ℝ 3 φ Q →
      JetDist 3 Q r (fun _ => 0) K → JetDist 2 Q φ (fun _ => 0) K →
      (∀ p ∈ Q, r0 ≤ r p) → ∀ T : ℝ, 0 ≤ T →
      JetDist 4 Q r (fun _ => 0) T → JetDist 3 Q φ (fun _ => 0) T →
      ∀ d : Bool, JetDist 1 Q (scalarRemainder3 Q d r φ) (fun _ => 0) (B*(1+T)) := by
  obtain ⟨A,hA,hcoef⟩ := c3Hol_scalarCoeff_uniform 2 r0 K hr0 hK
  obtain ⟨J,hJ,hhigh⟩ := c3Upg_scalarCoeff_tame_uniform r0 K hr0 hK
  let C0 := 2*A*K+4*J*K
  let C1 := 2*A+4*J*K+4*A+32*A*A
  let B := C0+C1
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro Q hQ r φ cr cp br bp hr T hT bTr bTp d
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr0.trans_le (hr p hp)
  have ca (e : Bool) : ContDiffOn ℝ 3 (scalarCoeff Q e r) Q := c3Hol_scalarCoeff_regular hQ cr hrad e
  have cφ (e : Bool) : ContDiffOn ℝ 2 (pd Q e φ) Q := pd_contDiffOn hQ cp e
  have ba (e : Bool) : JetDist 2 Q (scalarCoeff Q e r) (fun _ => 0) A :=
    hcoef Q hQ r (cr.of_le (by norm_num)) br hr e
  have bta (e : Bool) : JetDist 3 Q (scalarCoeff Q e r) (fun _ => 0) (J*(1+T)) :=
    hhigh Q hQ r cr br hr T hT bTr e
  have hreg := c3Hol_scalarRemainders_regular hQ cr cp hrad
  have bf : JetDist 2 Q (phiForcing Q r φ) (fun _ => 0) (8*A*T) := by
    have b1 := jetBound_mul hQ hA hT ((ca d).of_le (by norm_num)) (cφ d) (ba d) (bTp.pd_zero d)
    have b2 := jetBound_mul hQ hA hT ((ca (!d)).of_le (by norm_num)) (cφ (!d)) (ba (!d)) (bTp.pd_zero (!d))
    have hh := c3Hol_jet_add hQ (((ca d).of_le (by norm_num)).mul (cφ d))
      (((ca (!d)).of_le (by norm_num)).mul (cφ (!d))) b1 b2
    have hh' : JetDist 2 Q (fun p => scalarCoeff Q d r p*pd Q d φ p+
        scalarCoeff Q (!d) r p*pd Q (!d) φ p) (fun _ => 0) (8*A*T) := by
      convert hh using 1
      ring
    exact hh'.congr (fun p _ => (c3Hol_scalarForcing_eq Q d r φ p).symm) (fun _ _ => rfl)
  let P := A*K+2*(J*(1+T)*K+A*T)
  have bprod (e : Bool) : JetDist 2 Q
      (fun p => pd Q d (scalarCoeff Q e r) p*pd Q e φ p) (fun _ => 0) P := by
    simpa only [pow_one,P] using c3Upg_jet_product_tame hQ 1 hA hK (by positivity) hT
      (pd_contDiffOn hQ (ca e) d) (cφ e) ((ba e).pd_zero d) (bp.pd_zero e)
      ((bta e).pd_zero d) (bTp.pd_zero e)
  have br2 : JetDist 2 Q (scalarRemainder2 Q d r φ) (fun _ => 0) (P+P+4*A*(8*A*T)) := by
    exact c3Hol_jet_add hQ
      (((pd_contDiffOn hQ (ca d) d).mul (cφ d)).add ((pd_contDiffOn hQ (ca (!d)) d).mul (cφ (!d))))
      (((ca (!d)).of_le (by norm_num)).mul hreg.1)
      (c3Hol_jet_add hQ ((pd_contDiffOn hQ (ca d) d).mul (cφ d))
        ((pd_contDiffOn hQ (ca (!d)) d).mul (cφ (!d))) (bprod d) (bprod (!d)))
      (by simpa only [show (2:ℝ)^2=4 by norm_num] using
        (jetBound_mul hQ hA (by positivity : 0 ≤ 8*A*T)
          ((ca (!d)).of_le (by norm_num)) hreg.1 (ba (!d)) bf))
  have br3 : JetDist 1 Q (scalarRemainder3 Q d r φ) (fun _ => 0)
      (2^1*A*T+(P+P+4*A*(8*A*T))) := c3Hol_jet_add hQ
    (((pd_contDiffOn hQ (ca d) d).of_le (by norm_num)).mul (pd_contDiffOn hQ (cφ d) d))
    (pd_contDiffOn hQ (hreg.2 d).1 d)
    (jetBound_mul hQ hA hT ((pd_contDiffOn hQ (ca d) d).of_le (by norm_num))
      (pd_contDiffOn hQ (cφ d) d) ((ba d).pd_zero d) ((bTp.pd_zero d).pd_zero d))
    (br2.pd_zero d)
  have hbound : 2^1*A*T+(P+P+4*A*(8*A*T)) ≤ B*(1+T) := by
    have heq : 2^1*A*T+(P+P+4*A*(8*A*T))=C0+C1*T := by dsimp [P,C0,C1]; ring
    rw [heq]
    dsimp [B]
    nlinarith [mul_nonneg hC0 hT]
  exact br3.mono hbound

end CriticalCollapse.Upg277
