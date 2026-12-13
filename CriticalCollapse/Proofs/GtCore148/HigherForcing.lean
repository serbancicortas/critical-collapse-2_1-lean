module

public import CriticalCollapse.Proofs.GtCore148.HigherAlgebra
public import CriticalCollapse.Proofs.CtxHol.System

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtCt14 Loc4b CtxHol

/-- Graph node GT-22#higher-order-induction:
the three wave forcings have uniformly bounded jets of every finite order
from the lower scalar/lapse/radius jets and the radius gap. The numerical
bound precedes the domain and fields and depends only on n, |Lambda|, r₀
and C. This is the coefficient-algebra part of the general mixed-order step;
it does not assume a bound for any next-order pure derivative. -/
theorem gt22_forcingJets_uniform (n : ℕ) (Λ r₀ C : ℝ) (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ B ≥ 0, ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D →
      ∀ r ω φ : ℝ × ℝ → ℝ,
        ContDiffOn ℝ (n+1 : ℕ) r D → ContDiffOn ℝ n ω D →
        ContDiffOn ℝ (n+1 : ℕ) φ D →
        JetDist (n+1) D r (fun _ => 0) C → JetDist n D ω (fun _ => 0) C →
        JetDist (n+1) D φ (fun _ => 0) C →
        (∀ p ∈ D, r₀ ≤ r p) → (∀ p ∈ D, Real.exp (ω p) ≤ C) →
        JetDist n D (phiForcing D r φ) (fun _ => 0) B ∧
        JetDist n D (omegaForcing Λ D (fun p => Real.exp (ω p)) φ) (fun _ => 0) B ∧
        JetDist n D (radiusForcing Λ (fun p => Real.exp (ω p)) r) (fun _ => 0) B := by
  obtain ⟨Bi,hBi,hi⟩ := gt22_inverseJets_uniform n r₀ C hr₀ hC
  obtain ⟨Be,hBe,he⟩ := gt22_expJets_uniform n C C hC hC
  let A := 2^n*C*C
  let S := |(-1/2 : ℝ)| *(A+A)
  let P := 2^n*Bi*S
  let W := A+|Λ/2| *Be
  let R := |Λ/2| *(2^n*Be*C)
  let B := P+W+R
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hPB : P ≤ B := by dsimp [B]; linarith
  have hWB : W ≤ B := by dsimp [B]; linarith
  have hRB : R ≤ B := by dsimp [B]; linarith
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro D hD r ω φ cr cw cp br bw bp hrad hexp
  have crN : ContDiffOn ℝ n r D := cr.of_le (by norm_cast; omega)
  have cri := crN.inv (fun p hp => (hr₀.trans_le (hrad p hp)).ne')
  have bInv := hi D hD r crN br.lower hrad
  have bExp := he D hD ω cw bw hexp
  have ce := cw.exp
  have cU := pd_contDiffOn hD cr true
  have cV := pd_contDiffOn hD cr false
  have pU := pd_contDiffOn hD cp true
  have pV := pd_contDiffOn hD cp false
  have bU := br.pd_zero true
  have bV := br.pd_zero false
  have bpU := bp.pd_zero true
  have bpV := bp.pd_zero false
  have b1 := jetBound_mul hD hC hC cU pV bU bpV
  have b2 := jetBound_mul hD hC hC cV pU bV bpU
  have cn := (cU.mul pV).add (cV.mul pU)
  have bn : JetDist n D (fun p => pd D true r p*pd D false φ p+
      pd D false r p*pd D true φ p) (fun _ => 0) (A+A) := by
    simpa only [zero_add] using jetDist_add hD (cU.mul pV) contDiffOn_const
      (cV.mul pU) contDiffOn_const b1 b2
  have bns : JetDist n D (fun p => (-1/2 : ℝ)*(pd D true r p*pd D false φ p+
      pd D false r p*pd D true φ p)) (fun _ => 0) S := by
    simpa only [mul_zero] using jetDist_const_mul hD cn contDiffOn_const bn (-1/2)
  have cns : ContDiffOn ℝ n (fun p => (-1/2 : ℝ)*(pd D true r p*pd D false φ p+
      pd D false r p*pd D true φ p)) D := contDiffOn_const.mul cn
  have bPhi : JetDist n D (phiForcing D r φ) (fun _ => 0) P := by
    apply (jetBound_mul hD hBi hS cri cns bInv bns).congr (fun p hp => ?_) (fun _ _ => rfl)
    simp only [phiForcing,pd,ite_true,ite_false,Bool.false_eq_true,Pi.inv_apply]
    field_simp [(hr₀.trans_le (hrad p hp)).ne']
  have bpp := jetBound_mul hD hC hC pU pV bpU bpV
  have cpp := pU.mul pV
  have bppn : JetDist n D (fun p => -(pd D true φ p*pd D false φ p)) (fun _ => 0) A := by
    simpa only [neg_zero] using jetDist_neg hD cpp contDiffOn_const bpp
  have beΛ : JetDist n D (fun p => (Λ/2)*Real.exp (ω p)) (fun _ => 0) (|Λ/2| *Be) := by
    simpa only [mul_zero] using jetDist_const_mul hD ce contDiffOn_const bExp (Λ/2)
  have bOmega : JetDist n D (omegaForcing Λ D (fun p => Real.exp (ω p)) φ) (fun _ => 0) W := by
    have hh := jetDist_add hD cpp.neg contDiffOn_const (contDiffOn_const.mul ce)
      contDiffOn_const bppn beΛ
    have hh' : JetDist n D (fun p => -(pd D true φ p*pd D false φ p)+Λ/2*Real.exp (ω p)) (fun _ => 0) W := by
      simpa only [zero_add] using hh
    exact hh'.congr (fun _ _ => rfl) (fun _ _ => rfl)
  have ber := jetBound_mul hD hBe hC ce crN bExp br.lower
  have bRadius : JetDist n D (radiusForcing Λ (fun p => Real.exp (ω p)) r) (fun _ => 0) R := by
    have hh := jetDist_const_mul hD (ce.mul crN) contDiffOn_const ber (Λ/2)
    apply hh.congr (fun p _ => ?_) (fun _ _ => by simp)
    unfold radiusForcing
    ring
  exact ⟨bPhi.mono hPB,bOmega.mono hWB,bRadius.mono hRB⟩

end CriticalCollapse.GtCore148
