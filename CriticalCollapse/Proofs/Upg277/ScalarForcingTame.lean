module

public import CriticalCollapse.Proofs.Upg277.ScalarTame

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b GtChain176

/-- Graph node C3-UPG(iv), low and tame scalar wave forcing
(619–622): the actual C1 wave forcing has a cap
fixed by the lower jets, and its C2 cap is affine in the top scalar
sup. This discharges the low-forcing premise in the geometry sup
step and the high-forcing input in the tame geometry remainder. -/
theorem c3Upg_scalarWaveForcing_tame_uniform (r0 K : ℝ) (hr0 : 0 < r0) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (Q : Set (ℝ × ℝ)), UniqueDiffOn ℝ Q →
      ∀ r φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 4 r Q → ContDiffOn ℝ 3 φ Q →
      JetDist 3 Q r (fun _ => 0) K → JetDist 2 Q φ (fun _ => 0) K →
      (∀ p ∈ Q, r0 ≤ r p) →
      JetDist 1 Q (phiForcing Q r φ) (fun _ => 0) B ∧
      ∀ T : ℝ, 0 ≤ T → JetDist 3 Q φ (fun _ => 0) T →
        JetDist 2 Q (phiForcing Q r φ) (fun _ => 0) (B*(1+T)) := by
  obtain ⟨A,hA,hcoef⟩ := c3Hol_scalarCoeff_uniform 2 r0 K hr0 hK
  let B := 4*A*K+8*A
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro Q hQ r φ cr cp br bp hr
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr0.trans_le (hr p hp)
  have ca (d : Bool) : ContDiffOn ℝ 2 (scalarCoeff Q d r) Q :=
    c3Hol_scalarCoeff_regular hQ (cr.of_le (by norm_num)) hrad d
  have cφ (d : Bool) : ContDiffOn ℝ 2 (pd Q d φ) Q := pd_contDiffOn hQ cp d
  have ba (d : Bool) : JetDist 2 Q (scalarCoeff Q d r) (fun _ => 0) A :=
    hcoef Q hQ r (cr.of_le (by norm_num)) br hr d
  constructor
  · have b1 := jetBound_mul hQ hA hK ((ca true).of_le (by norm_num)) ((cφ true).of_le (by norm_num))
      (ba true).lower (bp.pd_zero true)
    have b2 := jetBound_mul hQ hA hK ((ca false).of_le (by norm_num)) ((cφ false).of_le (by norm_num))
      (ba false).lower (bp.pd_zero false)
    have hh := c3Hol_jet_add hQ (((ca true).of_le (by norm_num)).mul ((cφ true).of_le (by norm_num)))
      (((ca false).of_le (by norm_num)).mul ((cφ false).of_le (by norm_num))) b1 b2
    have hb : 2^1*A*K+2^1*A*K ≤ B := by dsimp [B]; nlinarith
    exact (hh.mono hb).congr (fun p _ => (c3Hol_scalarForcing_eq Q true r φ p).symm) (fun _ _ => rfl)
  · intro T hT bTp
    have b1 := jetBound_mul hQ hA hT (ca true) (cφ true) (ba true) (bTp.pd_zero true)
    have b2 := jetBound_mul hQ hA hT (ca false) (cφ false) (ba false) (bTp.pd_zero false)
    have hh := c3Hol_jet_add hQ ((ca true).mul (cφ true)) ((ca false).mul (cφ false)) b1 b2
    have hb : 2^2*A*T+2^2*A*T ≤ B*(1+T) := by
      dsimp [B]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 4*A*K) hT]
    exact (hh.mono hb).congr (fun p _ => (c3Hol_scalarForcing_eq Q true r φ p).symm) (fun _ _ => rfl)

end CriticalCollapse.Upg277
