module

public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM section 3.1): exact
real power identities behind the two composed anomaly weights. -/
theorem rrF1ChDef_powerAnomalyIdentities {x q t s : ℝ}
    (hx : 0 < x) (hq : q*(1-t) = 1) :
    (x^(q-1))*(x^q)^(-s-1) = (x^q)^(t-s)/(x^q) ∧
    x*(q*x^(q-1)) = q*x^q ∧
    x*(q*(q-1)*x^(q-2)) = (q-1)*(q*x^(q-1)) := by
  constructor
  · simp_rw [← Real.rpow_mul hx.le]
    rw [← Real.rpow_add hx,← Real.rpow_sub hx]
    congr 1
    nlinarith only [hq]
  constructor
  · calc
      _ = q*(x^(1 : ℝ)*x^(q-1)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring_nf
  · calc
      _ = (q*(q-1))*(x^(1 : ℝ)*x^(q-2)) := by rw [Real.rpow_one]; ring
      _ = (q*(q-1))*x^(q-1) := by
        rw [← Real.rpow_add hx]
        congr 1
        ring_nf
      _ = _ := by ring

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM section 3.1):
the full second chain-rule term, including v-double-prime h1, obeys
the required weighted bound. The power-shift and source h1/h2 bounds
are explicit analytic inputs here; their source application is separate. -/
theorem rrF1ChDef_composedAnomalyMajorant {x q t s N C eps A W h1 h2 : ℝ}
    (hx : 0 < x) (hq1 : 1 ≤ q) (hqN : q ≤ N)
    (hq : q*(1-t) = 1) (hC : 0 ≤ C) (he : 0 ≤ eps) (hA : 0 ≤ A)
    (hW : 0 ≤ W) (hshift : (x^q)^(t-s) ≤ W)
    (hh1 : |h1| ≤ C*eps*A*(x^q)^(-s-1))
    (hh2 : |h2| ≤ C*eps*A*(x^q)^(-s-2)) :
    let j := q*x^(q-1)
    let j2 := -q*(q-1)*x^(q-2)
    |j*h1| ≤ (N*C*W)*eps*A/(x^q) ∧
    x*|j2*h1+j^2*h2| ≤ (2*N^2*C*W)*eps*A/(x^q) := by
  intro j j2
  have hq0 : 0 ≤ q := by linarith only [hq1]
  have hN : 0 ≤ N := hq0.trans hqN
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hY : 0 < x^q := Real.rpow_pos_of_pos hx _
  obtain ⟨w1,w2,w3⟩ := rrF1ChDef_powerAnomalyIdentities (s := s) hx hq
  have hj2 : |j2| = q*(q-1)*x^(q-2) := by
    change |-q*(q-1)*x^(q-2)| = _
    rw [show -q*(q-1)*x^(q-2) = -(q*(q-1)*x^(q-2)) by ring,abs_neg,
      abs_of_nonneg (by positivity)]
  have hxj2 : x*|j2| = (q-1)*j := by rw [hj2]; exact w3
  have base : |j*h1| ≤ q*C*eps*A*W/(x^q) := by
    rw [abs_mul,abs_of_nonneg hj]
    calc
      _ ≤ j*(C*eps*A*(x^q)^(-s-1)) := mul_le_mul_of_nonneg_left hh1 hj
      _ = (q*C*eps*A)*((x^q)^(t-s)/(x^q)) := by
        dsimp only [j]
        rw [show q*x^(q-1)*(C*eps*A*(x^q)^(-s-1)) =
          (q*C*eps*A)*(x^(q-1)*(x^q)^(-s-1)) by ring,w1]
      _ ≤ _ := by
        simpa only [mul_div_assoc] using div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hshift (show 0 ≤ q*C*eps*A by positivity)) hY.le
  have term2 : x*j^2*|h2| ≤ q^2*C*eps*A*W/(x^q) := by
    calc
      _ ≤ x*j^2*(C*eps*A*(x^q)^(-s-2)) := by gcongr
      _ = (q^2*C*eps*A)*((x^q)^(t-s)/(x^q)) := by
        have wy : (x^q)*(x^q)^(-s-2) = (x^q)^(-s-1) := by
          nth_rw 1 [← Real.rpow_one (x^q)]
          rw [← Real.rpow_add hY]
          congr 1
          ring
        calc
          _ = (q*C*eps*A)*(j*((x^q)*(x^q)^(-s-2))) := by
            have wx : x*j = q*x^q := w2
            nlinarith only [congrArg (fun z => z*j*(C*eps*A*(x^q)^(-s-2))) wx]
          _ = (q*C*eps*A)*(j*(x^q)^(-s-1)) := by rw [wy]
          _ = _ := by
            dsimp only [j]
            rw [show (q*C*eps*A)*(q*x^(q-1)*(x^q)^(-s-1)) =
              (q^2*C*eps*A)*(x^(q-1)*(x^q)^(-s-1)) by ring,w1]
      _ ≤ _ := by
        simpa only [mul_div_assoc] using div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hshift (show 0 ≤ q^2*C*eps*A by positivity)) hY.le
  constructor
  · calc
      _ ≤ q*C*eps*A*W/(x^q) := base
      _ ≤ N*C*eps*A*W/(x^q) := by gcongr
      _ = _ := by ring
  · have tri := abs_add_le (j2*h1) (j^2*h2)
    simp only [abs_mul,abs_pow,abs_of_nonneg hj] at tri
    have H := mul_le_mul_of_nonneg_left tri hx.le
    have first : x*(|j2| *|h1|) ≤ q*(q*C*eps*A*W/(x^q)) := by
      calc
        _ = (q-1)*|j*h1| := by rw [abs_mul j h1,abs_of_nonneg hj]; nlinarith only [congrArg (fun z => z*|h1| ) hxj2]
        _ ≤ (q-1)*(q*C*eps*A*W/(x^q)) := mul_le_mul_of_nonneg_left base (by linarith only [hq1])
        _ ≤ _ := by gcongr; linarith
    have sum : x*|j2*h1+j^2*h2| ≤ 2*q^2*C*eps*A*W/(x^q) := by
      calc
        _ ≤ x*(|j2| *|h1|)+x*j^2*|h2| := by nlinarith only [H]
        _ ≤ q*(q*C*eps*A*W/(x^q))+q^2*C*eps*A*W/(x^q) := add_le_add first term2
        _ = _ := by ring
    calc
      _ ≤ 2*q^2*C*eps*A*W/(x^q) := sum
      _ ≤ 2*N^2*C*eps*A*W/(x^q) := by gcongr
      _ = _ := by ring

end CriticalCollapse.RrChainB
