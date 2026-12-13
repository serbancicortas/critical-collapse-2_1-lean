module

public import CriticalCollapse.Proofs.GtChain176.JetTools
public import CriticalCollapse.Proofs.GtCore148.HigherAlgebra

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 Loc4b GtChain176

/-- Graph node C3-UPG(iv), tame coefficient algebra
: the next product jet is affine in the two next
jet caps when all lower jets are fixed. This prevents multiplying two
unknown top norms in the far-rectangle and gauge estimates. Every
partial is taken within the original uniquely differentiable domain. -/
theorem c3Upg_jet_product_tame {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (m : ℕ) {f g : ℝ × ℝ → ℝ} {Lf Lg Tf Tg : ℝ}
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg) (hTf : 0 ≤ Tf) (hTg : 0 ≤ Tg)
    (cf : ContDiffOn ℝ (m+1 : ℕ) f Q) (cg : ContDiffOn ℝ (m+1 : ℕ) g Q)
    (bf : JetDist m Q f (fun _ => 0) Lf) (bg : JetDist m Q g (fun _ => 0) Lg)
    (bTf : JetDist (m+1) Q f (fun _ => 0) Tf) (bTg : JetDist (m+1) Q g (fun _ => 0) Tg) :
    JetDist (m+1) Q (fun p => f p*g p) (fun _ => 0)
      (Lf*Lg+2^m*(Tf*Lg+Lf*Tg)) := by
  let C := Lf*Lg+2^m*(Tf*Lg+Lf*Tg)
  have hprod : 0 ≤ 2^m*(Tf*Lg+Lf*Tg) := by positivity
  have hzero : Lf*Lg ≤ C := by dsimp [C]; linarith
  have hder : 2^m*Tf*Lg+2^m*Lf*Tg ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hLf hLg]
  have cf0 := cf.differentiableOn (by norm_cast)
  have cg0 := cg.differentiableOn (by norm_cast)
  rw [jetDist_zero_succ]
  have hpartial (d : Bool) : JetDist m Q (pd Q d (fun p => f p*g p)) (fun _ => 0) C := by
    have ca := (pd_contDiffOn hQ cf d).mul (cg.of_le (by exact_mod_cast (Nat.le_succ m)))
    have cb := (cf.of_le (by exact_mod_cast (Nat.le_succ m))).mul (pd_contDiffOn hQ cg d)
    have ba := jetBound_mul hQ hTf hLg (pd_contDiffOn hQ cf d) (cg.of_le (by exact_mod_cast (Nat.le_succ m)))
      (bTf.pd_zero d) bg
    have bb := jetBound_mul hQ hLf hTg (cf.of_le (by exact_mod_cast (Nat.le_succ m))) (pd_contDiffOn hQ cg d)
      bf (bTg.pd_zero d)
    have hh := (c3Hol_jet_add hQ ca cb ba bb).mono hder
    apply hh.congr (fun p hp => ?_) (fun _ _ => rfl)
    exact (pd_mul hQ cf0 cg0 d hp).symm
  refine ⟨?_,hpartial true,hpartial false⟩
  intro p hp
  have hf0 : |f p| ≤ Lf := by simpa only [sub_zero] using bf.zero p hp
  have hg0 : |g p| ≤ Lg := by simpa only [sub_zero] using bg.zero p hp
  simpa only [sub_zero,abs_mul] using (mul_le_mul hf0 hg0 (abs_nonneg _) hLf).trans hzero

/-- Graph node C3-UPG(iv), tame exponential jet
: a fixed order-m exponential cap and the next
logarithm cap give an affine next exponential cap. Its coefficient
uses only the lower exponential cap. -/
theorem c3Upg_exp_next_jet_tame {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    (m : ℕ) {f : ℝ × ℝ → ℝ} {J H L : ℝ}
    (hJ : 0 ≤ J) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (cf : ContDiffOn ℝ (m+1 : ℕ) f Q)
    (bE : JetDist m Q (fun p => Real.exp (f p)) (fun _ => 0) J)
    (bF : JetDist (m+1) Q f (fun _ => 0) H)
    (hb : ∀ p ∈ Q, Real.exp (f p) ≤ L) :
    JetDist (m+1) Q (fun p => Real.exp (f p)) (fun _ => 0) (L+2^m*J*H) := by
  have hcap : 0 ≤ 2^m*J*H := by positivity
  have he : ∀ d : Bool, JetDist m Q (pd Q d (fun p => Real.exp (f p)))
      (fun _ => 0) (L+2^m*J*H) := by
    intro d
    have ce : ContDiffOn ℝ m (fun p => Real.exp (f p)) Q := (cf.of_le (by exact_mod_cast (Nat.le_succ m))).exp
    have cd := pd_contDiffOn hQ cf d
    have hh := (jetBound_mul hQ hJ hH ce cd bE (bF.pd_zero d)).mono
      (le_add_of_nonneg_left hL)
    apply hh.congr (fun p hp => ?_) (fun _ _ => rfl)
    exact (pd_exp hQ (cf.differentiableOn (by norm_cast)) d hp).symm
  rw [jetDist_zero_succ]
  refine ⟨?_,he true,he false⟩
  intro p hp
  simpa only [sub_zero,abs_of_pos (Real.exp_pos _)] using (hb p hp).trans (le_add_of_nonneg_right hcap)

end CriticalCollapse.Upg277
