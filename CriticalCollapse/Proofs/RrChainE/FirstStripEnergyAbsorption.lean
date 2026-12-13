module

public import CriticalCollapse.Proofs.RrChainE.FirstStripBulkPowers
public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyLosses

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8).
All the drift, coupling and forcing contributions gain at least half
an incoming power over their corresponding energy weights. -/
theorem rr64c1_bulkMargins {n : ℕ} (hn : 4 ≤ n) {eta : ℝ}
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) :
    let a : ℝ := 1-1/(2*(n:ℝ))
    let theta := eta/(40*(n:ℝ))
    let d₁ := a^2+2*a-1-4*theta
    let d₂ := (5*(n:ℝ)-1)/(4*(n:ℝ)^2)-4*theta
    (1/2 : ℝ) ≤ a+1-theta ∧
    (1/2 : ℝ) ≤ (d₁+d₂+(a+1)^2)/2-d₁ ∧
    (1/2 : ℝ) ≤ (d₁+d₂+1-a^2)/2-d₂ ∧
    (1/2 : ℝ) ≤ (3*a+1)/2-(a+3)*theta-d₂/2 ∧
    (1/2 : ℝ) ≤ a-(a+3)*theta-d₂/2 := by
  intro a theta d₁ d₂
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < (n:ℝ) := by linarith
  have haLo : 7/8 ≤ a := by
    have hInv : 1/(2*(n:ℝ)) ≤ 1/8 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    dsimp [a]
    linarith
  have haHi : a ≤ 1 := by dsimp [a]; exact sub_le_self _ (by positivity)
  have hTheta : 0 ≤ theta := by dsimp [theta]; positivity
  have hThetaHi : theta ≤ 1/160 :=
    (div_le_iff₀ (by positivity : 0 < 40*(n:ℝ))).mpr (by linarith)
  have hd₂ : d₂ ≤ 5/16 := by
    have hRatio : (5*(n:ℝ)-1)/(4*(n:ℝ)^2) ≤ 5/16 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_nonneg hN.le (show 0 ≤ (n:ℝ)-4 by linarith)]
    dsimp only [d₂]
    linarith
  have hLoss : (a+3)*theta ≤ 1/40 := calc
    _ ≤ 4*theta := mul_le_mul_of_nonneg_right (by linarith) hTheta
    _ ≤ _ := by linarith
  have ⟨_,hMixed₁,hMixed₂⟩ := rr64c1_couplingMargins hn hEta hEta1
  exact ⟨by linarith, (by norm_num : (1/2 : ℝ) ≤ 1).trans hMixed₁,
    (by norm_num : (1/2 : ℝ) ≤ 7/10).trans hMixed₂.le,
    by linarith, by linarith⟩

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.9).
The two boundary coefficients determine M₁ and M₂. Once all six
bulk coefficients have been fixed, one incoming threshold gives both
energy improvements simultaneously. -/
theorem rr64c1_closeEnergyInequalities {n : ℕ} (hn : 4 ≤ n) {eta : ℝ}
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) :
    let a : ℝ := 1-1/(2*(n:ℝ))
    let theta := eta/(40*(n:ℝ))
    let d₁ := a^2+2*a-1-4*theta
    let d₂ := (5*(n:ℝ)-1)/(4*(n:ℝ)^2)-4*theta
    let M₁ := 8*B₁
    let M₂ := 4*B₂
    ∀ Kb₁ Kb₂ Kb₃ Kq₁ Kq₂ Kq₃ : ℝ,
    0 ≤ Kb₁ → 0 ≤ Kb₂ → 0 ≤ Kb₃ → 0 ≤ Kq₁ → 0 ≤ Kq₂ → 0 ≤ Kq₃ →
    ∃ U₀ ∈ Ioc (0:ℝ) 1, ∀ {U eps E₁ E₂ : ℝ}, U ∈ Ioc 0 U₀ →
      E₁ ≤ B₁*eps^2*U^d₁+
        Kb₁*eps^2*U^(d₁+a+1-theta)+
        Kb₂*eps^2*U^((d₁+d₂+(a+1)^2)/2)+
        Kb₃*eps^2*U^(d₁+1/2) →
      E₂ ≤ B₂*eps^2*U^d₂+
        Kq₁*eps^2*U^((d₁+d₂+1-a^2)/2)+
        Kq₂*eps^2*U^(d₂/2+(3*a+1)/2-(a+3)*theta)+
        Kq₃*eps^2*U^(d₂/2+a-(a+3)*theta) →
      E₁ ≤ (M₁/2)*eps^2*U^d₁ ∧ E₂ ≤ (M₂/2)*eps^2*U^d₂ := by
  intro a theta d₁ d₂ M₁ M₂ Kb₁ Kb₂ Kb₃ Kq₁ Kq₂ Kq₃ hb₁ hb₂ hb₃ hq₁ hq₂ hq₃
  obtain ⟨hDrift,hB,hQ,hSource₂,hSource₃⟩ := rr64c1_bulkMargins hn hEta hEta1
  obtain ⟨U₀,hU₀,H⟩ := rr64c1_bulkAbsorption hB₁ hB₂
    (show 0 ≤ Kb₁+Kb₂+Kb₃ by positivity) (show 0 ≤ Kq₁+Kq₂+Kq₃ by positivity)
  refine ⟨U₀,hU₀,?_⟩
  intro U eps E₁ E₂ hU hE₁ hE₂
  have hU1 : U ≤ 1 := hU.2.trans hU₀.2
  have hTerm {C d e : ℝ} (hC : 0 ≤ C) (he : d+1/2 ≤ e) :
      C*eps^2*U^e ≤ C*(eps^2*U^d)*U^(1/2 : ℝ) := by
    calc
      _ ≤ C*eps^2*U^(d+1/2) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU.1 hU1 he) (by positivity)
      _ = _ := by rw [Real.rpow_add hU.1]; ring
  change (1/2 : ℝ) ≤ a+1-theta at hDrift
  change (1/2 : ℝ) ≤ (d₁+d₂+(a+1)^2)/2-d₁ at hB
  change (1/2 : ℝ) ≤ (d₁+d₂+1-a^2)/2-d₂ at hQ
  change (1/2 : ℝ) ≤ (3*a+1)/2-(a+3)*theta-d₂/2 at hSource₂
  change (1/2 : ℝ) ≤ a-(a+3)*theta-d₂/2 at hSource₃
  have hb₁' := hTerm (d := d₁) (e := d₁+a+1-theta) hb₁ (by linarith)
  have hb₂' := hTerm (d := d₁) (e := (d₁+d₂+(a+1)^2)/2) hb₂ (by linarith)
  have hb₃' := hTerm (d := d₁) (e := d₁+1/2) hb₃ le_rfl
  have hq₁' := hTerm (d := d₂) (e := (d₁+d₂+1-a^2)/2) hq₁ (by linarith)
  have hq₂' := hTerm (d := d₂) (e := d₂/2+(3*a+1)/2-(a+3)*theta) hq₂ (by linarith)
  have hq₃' := hTerm (d := d₂) (e := d₂/2+a-(a+3)*theta) hq₃ (by linarith)
  have hFirst : E₁ ≤ B₁*(eps^2*U^d₁)+(Kb₁+Kb₂+Kb₃)*(eps^2*U^d₁)*U^(1/2 : ℝ) := by
    linarith only [hE₁,hb₁',hb₂',hb₃']
  have hSecond : E₂ ≤ B₂*(eps^2*U^d₂)+(Kq₁+Kq₂+Kq₃)*(eps^2*U^d₂)*U^(1/2 : ℝ) := by
    linarith only [hE₂,hq₁',hq₂',hq₃']
  obtain ⟨h₁,h₂⟩ := H hU (mul_nonneg (sq_nonneg eps) (Real.rpow_nonneg hU.1.le d₁))
    (mul_nonneg (sq_nonneg eps) (Real.rpow_nonneg hU.1.le d₂)) le_rfl le_rfl hFirst hSecond
  exact ⟨h₁.trans_eq (by dsimp [M₁]; ring),h₂.trans_eq (by dsimp [M₂]; ring)⟩

/-- Graph node RR-64-C1 (P63-65-RERUNS §4.3 and RR-63D-64C1 §2.1).
The improved energies at the reviewed exponents also satisfy the printed
eta-loss estimates, including the sharper RR-A1 denominator. -/
theorem rr64c1_printedEnergyWeights {n : ℕ} (hn : 4 ≤ n) {c eta U : ℝ}
    (hc : c^2 = 1-1/(2*(n:ℝ))) (hEta : 0 ≤ eta) (hU : U ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    let d₁ := c^4+2*c^2-1-4*theta
    let d₂ := (5*(n:ℝ)-1)/(4*(n:ℝ)^2)-4*theta
    U^d₁ ≤ U^(2-(8*(n:ℝ)-1)/(4*(n:ℝ)^2)-2*eta) ∧
    U^d₂ ≤ U^((5*(n:ℝ)-1)/(4*(n:ℝ)^2)-2*eta) := by
  intro theta d₁ d₂
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hLoss : 4*theta ≤ 2*eta := by
    change 4*(eta/(40*(n:ℝ))) ≤ 2*eta
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 40*(n:ℝ))]
    nlinarith only [mul_nonneg hEta (show 0 ≤ (n:ℝ)-4 by linarith),hEta]
  have hA := rr64c1_exponent (eta := eta) hn hc
  refine ⟨Real.rpow_le_rpow_of_exponent_ge hU.1 hU.2 ?_,
    Real.rpow_le_rpow_of_exponent_ge hU.1 hU.2 ?_⟩
  · rw [← hA]
    dsimp only [d₁]
    nlinarith only [hLoss]
  · dsimp only [d₂]
    linarith only [hLoss]

end CriticalCollapse.RrChainE
