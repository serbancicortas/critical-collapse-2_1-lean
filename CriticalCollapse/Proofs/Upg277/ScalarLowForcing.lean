module

public import CriticalCollapse.Proofs.GtChain176.ScalarBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b GtChain176

/-- Graph node C3-UPG(iv), low-order coefficient control for the
far-rectangle scalar transport (619–622): the
coefficient through order two and the value of the third scalar
remainder use only radius jets through order three and scalar jets
through order two. The constant precedes the fields and domain; no
high-jet supremum enters it. -/
theorem c3Upg_scalarForcing_low_uniform (r0 K : ℝ) (hr0 : 0 < r0) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Q : Set (ℝ × ℝ)), UniqueDiffOn ℝ Q →
      ∀ r φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 4 r Q → ContDiffOn ℝ 3 φ Q →
      JetDist 3 Q r (fun _ => 0) K → JetDist 2 Q φ (fun _ => 0) K →
      (∀ p ∈ Q, r0 ≤ r p) → ∀ d : Bool,
        JetDist 2 Q (scalarCoeff Q d r) (fun _ => 0) B ∧
        JetDist 0 Q (scalarRemainder3 Q d r φ) (fun _ => 0) B := by
  obtain ⟨A,hA,hcoef⟩ := c3Hol_scalarCoeff_uniform 2 r0 K hr0 hK
  let F := (2^1)*A*K+(2^1)*A*K
  let R2 := ((2^1)*A*K+(2^1)*A*K)+(2^1)*A*F
  let R3 := A*K+R2
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hR2 : 0 ≤ R2 := by dsimp [R2]; positivity
  have hR3 : 0 ≤ R3 := by dsimp [R3]; positivity
  refine ⟨A+R3,by positivity,?_⟩
  intro Q hQ r φ cr cp br bp hr d
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr0.trans_le (hr p hp)
  have ca (b : Bool) : ContDiffOn ℝ 2 (scalarCoeff Q b r) Q :=
    c3Hol_scalarCoeff_regular hQ (cr.of_le (by norm_num)) hrad b
  have cφ (b : Bool) : ContDiffOn ℝ 1 (pd Q b φ) Q :=
    pd_contDiffOn hQ (cp.of_le (by norm_num)) b
  have ba (b : Bool) : JetDist 2 Q (scalarCoeff Q b r) (fun _ => 0) A :=
    hcoef Q hQ r (cr.of_le (by norm_num)) br hr b
  have hreg := c3Hol_scalarRemainders_regular hQ cr cp hrad
  have bf : JetDist 1 Q (phiForcing Q r φ) (fun _ => 0) F := by
    have b1 := jetBound_mul hQ hA hK ((ca d).of_le (by norm_num)) (cφ d)
      (ba d).lower (bp.pd_zero d)
    have b2 := jetBound_mul hQ hA hK ((ca (!d)).of_le (by norm_num)) (cφ (!d))
      (ba (!d)).lower (bp.pd_zero (!d))
    have hh := c3Hol_jet_add hQ (((ca d).of_le (by norm_num)).mul (cφ d))
      (((ca (!d)).of_le (by norm_num)).mul (cφ (!d))) b1 b2
    apply hh.congr (fun p _ => (c3Hol_scalarForcing_eq Q d r φ p).symm) (fun _ _ => rfl)
  have br2 : JetDist 1 Q (scalarRemainder2 Q d r φ) (fun _ => 0) R2 := by
    have b1 := jetBound_mul hQ hA hK (pd_contDiffOn hQ (ca d) d) (cφ d)
      ((ba d).pd_zero d) (bp.pd_zero d)
    have b2 := jetBound_mul hQ hA hK (pd_contDiffOn hQ (ca (!d)) d) (cφ (!d))
      ((ba (!d)).pd_zero d) (bp.pd_zero (!d))
    have b3 := jetBound_mul hQ hA hF ((ca (!d)).of_le (by norm_num))
      (hreg.1.of_le (by norm_num)) (ba (!d)).lower bf
    exact c3Hol_jet_add hQ
      (((pd_contDiffOn hQ (ca d) d).mul (cφ d)).add ((pd_contDiffOn hQ (ca (!d)) d).mul (cφ (!d))))
      (((ca (!d)).of_le (by norm_num)).mul (hreg.1.of_le (by norm_num)))
      (c3Hol_jet_add hQ ((pd_contDiffOn hQ (ca d) d).mul (cφ d))
        ((pd_contDiffOn hQ (ca (!d)) d).mul (cφ (!d))) b1 b2) b3
  have br3 : JetDist 0 Q (scalarRemainder3 Q d r φ) (fun _ => 0) R3 := by
    have cdd : ContDiffOn ℝ 0 (pd Q d (pd Q d φ)) Q :=
      pd_contDiffOn hQ (cφ d) d
    have bm := jetBound_mul hQ hA hK ((pd_contDiffOn hQ (ca d) d).of_le (by norm_num)) cdd
      ((ba d).pd_zero d).lower ((bp.pd_zero d).pd_zero d)
    have bm' : JetDist 0 Q
        (fun p => pd Q d (scalarCoeff Q d r) p*pd Q d (pd Q d φ) p) (fun _ => 0) (A*K) := by
      simpa only [pow_zero,one_mul] using bm
    exact c3Hol_jet_add hQ
      (((pd_contDiffOn hQ (ca d) d).of_le (by norm_num)).mul cdd)
      (pd_contDiffOn hQ ((hreg.2 d).1.of_le (by norm_num)) d) bm' (br2.pd_zero d)
  exact ⟨(ba d).mono (by linarith),br3.mono (by linarith)⟩

end CriticalCollapse.Upg277
