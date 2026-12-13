module

public import CriticalCollapse.Proofs.GtCore148.HigherAlgebra
public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtCt14 Loc4b GtMisc

/-- Graph node GT-22#higher-order-induction:
all finite jets of the two pure radius second derivatives are controlled by
one more scalar, logarithmic lapse and radius jet. This is the general
Raychaudhuri closure algebra, with an explicit coefficient selected before
the development. It uses only within-domain classical regularity. -/
theorem gt22_rayJets_uniform (n : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      IsDoubleNullSolution k Λ D Ω r φ →
      ContDiffOn ℝ (n+1 : ℕ) r D →
      ContDiffOn ℝ (n+1 : ℕ) (fun p => Real.log (Ω p)) D →
      ContDiffOn ℝ (n+1 : ℕ) φ D →
      JetDist (n+1) D r (fun _ => 0) C →
      JetDist (n+1) D (fun p => Real.log (Ω p)) (fun _ => 0) C →
      JetDist (n+1) D φ (fun _ => 0) C →
      JetDist n D (partialU D (partialU D r)) (fun _ => 0)
        (2^n*C*C+2^n*C*(2^n*C*C)) ∧
      JetDist n D (partialV D (partialV D r)) (fun _ => 0)
        (2^n*C*C+2^n*C*(2^n*C*C)) := by
  intro k Λ D Ω r φ hs cr cw cp br bw bp
  have hD := hs.2.1
  have crN : ContDiffOn ℝ n r D := cr.of_le (by norm_cast; omega)
  have hdir : ∀ d : Bool,
      JetDist n D (fun p => pd D d (fun q => Real.log (Ω q)) p*pd D d r p-
        r p*(pd D d φ p)^2) (fun _ => 0) (2^n*C*C+2^n*C*(2^n*C*C)) := by
    intro d
    have cR := pd_contDiffOn hD cr d
    have cW := pd_contDiffOn hD cw d
    have cP := pd_contDiffOn hD cp d
    have b1 := jetBound_mul hD hC hC cW cR (bw.pd_zero d) (br.pd_zero d)
    have b2 := jetBound_mul hD hC hC cP cP (bp.pd_zero d) (bp.pd_zero d)
    have hA : 0 ≤ (2:ℝ)^n*C*C := by positivity
    have b3 := jetBound_mul hD hC hA crN (cP.mul cP) br.lower b2
    have bn := jetDist_neg hD (crN.mul (cP.mul cP)) contDiffOn_const b3
    have hh := jetDist_add hD (cW.mul cR) contDiffOn_const
      (crN.mul (cP.mul cP)).neg contDiffOn_const b1 bn
    apply hh.congr (fun p _ => ?_) (fun _ _ => by simp)
    ring
  constructor
  · apply (hdir true).congr (fun p hp => ?_) (fun _ _ => rfl)
    exact (gt22_pureRadius_equations hs hp).1.symm
  · apply (hdir false).congr (fun p hp => ?_) (fun _ _ => rfl)
    exact (gt22_pureRadius_equations hs hp).2.symm

end CriticalCollapse.GtCore148
