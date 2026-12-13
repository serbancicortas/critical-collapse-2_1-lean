module

public import CriticalCollapse.Proofs.C3Fwd.JetForcingDifferences
public import CriticalCollapse.Proofs.GtCore148.HigherRay

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 Loc4b

/-- Graph node P53G-CONV, extra radius error order
(P52-GAPS L261–266): the two Raychaudhuri equations convert current
scalar/log/radius jet errors into the next pure radius errors, at ALL
finite orders. No next radius jet is assumed bounded or close. -/
theorem p53gConv_ray_jet_difference (n : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K ≥ 0, ∀ {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
      {Ω r φ Ω₀ s ψ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution k Λ D Ω r φ → IsDoubleNullSolution k Λ D Ω₀ s ψ →
    ContDiffOn ℝ (n+1:ℕ) r D → ContDiffOn ℝ (n+1:ℕ) s D →
    ContDiffOn ℝ (n+1:ℕ) (fun p => Real.log (Ω p)) D →
    ContDiffOn ℝ (n+1:ℕ) (fun p => Real.log (Ω₀ p)) D →
    ContDiffOn ℝ (n+1:ℕ) φ D → ContDiffOn ℝ (n+1:ℕ) ψ D →
    JetDist (n+1) D r (fun _ => 0) C → JetDist (n+1) D s (fun _ => 0) C →
    JetDist (n+1) D (fun p => Real.log (Ω p)) (fun _ => 0) C →
    JetDist (n+1) D (fun p => Real.log (Ω₀ p)) (fun _ => 0) C →
    JetDist (n+1) D φ (fun _ => 0) C → JetDist (n+1) D ψ (fun _ => 0) C →
    ∀ ρ ≥ 0, JetDist (n+1) D r s (C*ρ) →
    JetDist (n+1) D (fun p => Real.log (Ω p)) (fun p => Real.log (Ω₀ p)) (C*ρ) →
    JetDist (n+1) D φ ψ (C*ρ) →
    JetDist n D (partialU D (partialU D r)) (partialU D (partialU D s)) (K*ρ) ∧
    JetDist n D (partialV D (partialV D r)) (partialV D (partialV D s)) (K*ρ) := by
  let A := (2:ℝ)^n*C*C
  let B := (2:ℝ)^n*(C*C+C*C)
  let K := B+(2:ℝ)^n*(C*B+A*C)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro k Λ D Ω r φ Ω₀ s ψ hs ht cr cs cl cm cp cq br bs bl bm bp bq ρ hρ dr dl dp
  have hD := hs.2.1
  have hc (d : Bool) := (pd_contDiffOn hD cl d).mul (pd_contDiffOn hD cr d)
  have hd (d : Bool) := (pd_contDiffOn hD cm d).mul (pd_contDiffOn hD cs d)
  have herr (d : Bool) : JetDist n D
      (fun p => pd D d (fun q => Real.log (Ω q)) p*pd D d r p-r p*(pd D d φ p)^2)
      (fun p => pd D d (fun q => Real.log (Ω₀ q)) p*pd D d s p-s p*(pd D d ψ p)^2) (K*ρ) := by
    have h1 := p53gConv_product_jet_difference hD hC hC hρ
      (pd_contDiffOn hD cl d) (pd_contDiffOn hD cm d)
      (pd_contDiffOn hD cr d) (pd_contDiffOn hD cs d)
      (bl.pd_zero d) (bs.pd_zero d) (dl.pd d) (dr.pd d)
    have h2 := p53gConv_product_jet_difference hD hC hC hρ
      (pd_contDiffOn hD cp d) (pd_contDiffOn hD cq d)
      (pd_contDiffOn hD cp d) (pd_contDiffOn hD cq d)
      (bp.pd_zero d) (bq.pd_zero d) (dp.pd d) (dp.pd d)
    have b2 := jetBound_mul hD hC hC (pd_contDiffOn hD cq d) (pd_contDiffOn hD cq d)
      (bq.pd_zero d) (bq.pd_zero d)
    have h3 := p53gConv_product_jet_difference hD hC hB hρ
      (cr.of_le (by norm_cast; omega)) (cs.of_le (by norm_cast; omega))
      ((pd_contDiffOn hD cp d).mul (pd_contDiffOn hD cp d))
      ((pd_contDiffOn hD cq d).mul (pd_contDiffOn hD cq d))
      br.lower b2 dr.lower h2
    have h4 := jetDist_subtract hD (hc d) (hd d)
      ((cr.of_le (by norm_cast; omega)).mul ((pd_contDiffOn hD cp d).mul (pd_contDiffOn hD cp d)))
      ((cs.of_le (by norm_cast; omega)).mul ((pd_contDiffOn hD cq d).mul (pd_contDiffOn hD cq d))) h1 h3
    convert h4 using 1 <;> first
    | (funext p; ring)
    | (simp only [K,A,B]; ring)
  constructor
  · exact (herr true).congr
      (fun p hp => (GtMisc.gt22_pureRadius_equations hs hp).1.symm)
      (fun p hp => (GtMisc.gt22_pureRadius_equations ht hp).1.symm)
  · exact (herr false).congr
      (fun p hp => (GtMisc.gt22_pureRadius_equations hs hp).2.symm)
      (fun p hp => (GtMisc.gt22_pureRadius_equations ht hp).2.symm)

end CriticalCollapse.C3Fwd
