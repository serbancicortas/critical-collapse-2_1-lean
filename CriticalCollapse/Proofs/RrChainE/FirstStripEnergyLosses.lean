module

public import CriticalCollapse.Proofs.Rrx294.SmallCutoff
public import CriticalCollapse.Proofs.RrChainE.EnergyExponent

@[expose] public section
namespace CriticalCollapse.RrChainE
open Elem

/-- RR-64-C1 (P63-65-RERUNS §4.3): a single epsilon cutoff absorbs
the endpoint-size flux into the weakened energy weight at every
admissible incoming coordinate. Eta is fixed before the cutoff.
This is the numerical absorption used in the original formulation. -/
theorem rr64c1_absorbEpsilonEndpoint {eta : ℝ} (hEta : 0 < eta) :
    ∃ eps0 > 0, ∀ eps : ℝ, 0 < eps → eps ≤ eps0 →
      |uEps eps|^(2*eta) ≤ eps^2 ∧
      ∀ u d C : ℝ, u ≤ uEps eps → 0 ≤ d-2*eta → 0 ≤ C →
        C*|uEps eps|^d ≤ C*eps^2*|u|^(d-2*eta) := by
  obtain ⟨eps0,hEps0,H⟩ := Rrx294.rrP_cutoffPower_threshold hEta
  refine ⟨eps0,hEps0,?_⟩
  intro eps hEps hCut
  have hCorner := uEps_neg hEps
  have hPos := abs_pos.mpr hCorner.ne
  have hPower : |uEps eps|^(2*eta) ≤ eps^2 := by
    rw [show 2*eta = eta*(2 : ℕ) by push_cast; ring,Real.rpow_mul_natCast hPos.le]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hPos.le eta) (H eps hEps hCut) 2
  refine ⟨hPower,?_⟩
  intro u d C hu hd hC
  have hAbs : |uEps eps| ≤ |u| := by
    rw [abs_of_neg hCorner,abs_of_neg (hu.trans_lt hCorner)]
    exact neg_le_neg hu
  exact (rr64c1_boundaryAbsorption hPos hC hPower).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hPos.le hAbs hd) (by positivity))

/-- RR-64-C1 (RR-63D-64C1 §§2.7–2.8): the mixed energy terms (b2)
and (q1) have the stated positive power gaps relative to d1 and d2.
This keeps the source loss theta = eta/(40n) in both energies. -/
theorem rr64c1_couplingMargins {n : ℕ} (hn : 4 ≤ n) {eta : ℝ}
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) :
    let a : ℝ := 1-1/(2*(n : ℝ))
    let theta := eta/(40*(n : ℝ))
    let d₁ := a^2+2*a-1-4*theta
    let d₂ := (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*theta
    0 < d₂ ∧
    1 ≤ (d₁+d₂+(a+1)^2)/2-d₁ ∧
    (7/10 : ℝ) < (d₁+d₂+1-a^2)/2-d₂ := by
  intro a theta d₁ d₂
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have ha : (7/8 : ℝ) ≤ a := by
    dsimp only [a]
    have h := (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))).2
      (show (1 : ℝ) ≤ (1/8)*(2*(n : ℝ)) by linarith)
    linarith
  have hTheta : 0 ≤ theta := div_nonneg hEta.le (by positivity)
  have hThetaUpper : theta ≤ (1/160 : ℝ) := by
    change eta/(40*(n : ℝ)) ≤ 1/160
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hScaledTheta : 4*theta ≤ 1/(10*(n : ℝ)) := by
    calc
      _ ≤ 4*(1/(40*(n : ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hEta1 (by positivity)) (by norm_num)
      _ = _ := by ring
  have h2Lower : 1/(n : ℝ) ≤ (5*(n : ℝ)-1)/(4*(n : ℝ)^2) := by
    rw [div_le_div_iff₀ hn0 (by positivity)]
    nlinarith only [mul_nonneg hn0.le (show 0 ≤ (n : ℝ)-1 by linarith)]
  have hInv : 1/(10*(n : ℝ)) < 1/(n : ℝ) :=
    one_div_lt_one_div_of_lt hn0 (by linarith)
  have hd2 : 0 < d₂ := by
    dsimp only [d₂]
    linarith only [h2Lower,hInv,hScaledTheta]
  have hd2Upper : d₂ ≤ 5/16 := by
    have hRatio : (5*(n : ℝ)-1)/(4*(n : ℝ)^2) ≤ 5/16 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [mul_nonneg hn0.le (show 0 ≤ (n : ℝ)-4 by linarith)]
    dsimp only [d₂]
    linarith only [hRatio,hTheta]
  refine ⟨hd2,?_,?_⟩
  · dsimp only [d₁]
    nlinarith only [hd2,hTheta]
  · dsimp only [d₁]
    nlinarith only [ha,hThetaUpper,hd2Upper]

end CriticalCollapse.RrChainE
