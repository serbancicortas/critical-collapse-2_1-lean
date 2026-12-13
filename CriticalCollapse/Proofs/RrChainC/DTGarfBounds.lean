module

public import CriticalCollapse.Proofs.RrChainC.DTGarfPower
public import CriticalCollapse.Proofs.RrChainC.DTLogBounds

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set

/-- Graph node STRIP2-DT (source L.1013,L.1242): the actual
Garfinkle scalar has all three required power-chart bounds on negative
cone segments. A single coefficient precedes u,c,domain and point;
it works for both signs of the canonical parameter. -/
theorem strip2Dt_garfPowerBounds (n : ℕ) (hn : 4 ≤ n) :
    ∃ C > 0, ∀ c : ℝ, |c| ≤ 1 → ∀ u : ℝ, u < 0 →
      ∀ S : Set ℝ, UniqueDiffOn ℝ S → (∀ x ∈ S, x < 0) →
      ∀ V ∈ S,
        |iteratedDerivWithin 1 (fun x => garfinklePhi c (u,-|x|^(2*(n : ℝ)))) S V| ≤
          C*|V|^((n : ℝ)-1)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 2 (fun x => garfinklePhi c (u,-|x|^(2*(n : ℝ)))) S V| ≤
          C*|V|^((n : ℝ)-2)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 3 (fun x => garfinklePhi c (u,-|x|^(2*(n : ℝ)))) S V| ≤
          C*|V|^((n : ℝ)-3)*|u|^(-(1 : ℝ)/2) := by
  let m : ℝ := n
  let B1 := m
  let B2 := m*(m-1)+m^2
  let B3 := m*(m-1)*(m-2)+3*m^2*(m-1)+2*m^3
  let B := B1+B2+B3
  have hm : 4 ≤ m := by dsimp only [m]; exact_mod_cast hn
  have hm0 : 0 < m := by linarith only [hm]
  have hm1 : 0 ≤ m-1 := by linarith only [hm]
  have hm2 : 0 ≤ m-2 := by linarith only [hm]
  have hB1 : 0 < B1 := hm0
  have hB2 : 0 ≤ B2 := by dsimp [B2]; positivity
  have hB3 : 0 ≤ B3 := by dsimp [B3]; positivity
  have hB : 0 < B := by dsimp only [B]; linarith only [hB1,hB2,hB3]
  refine ⟨2*B,by positivity,?_⟩
  intro c hc u hu S hS hneg V hV
  let Q := |u|^(-(1 : ℝ)/2)
  let W := |V|
  let X := W^m*Q
  let Y1 := W^(m-1)*Q
  let Y2 := W^(m-2)*Q
  let Y3 := W^(m-3)*Q
  have hW : 0 < W := abs_pos.mpr (hneg V hV).ne
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have h2pow : (W^(m-1))^2 = W^(m-2)*W^m := by
    rw [← Real.rpow_mul_natCast hW.le,← Real.rpow_add hW]
    congr 1
    norm_num
    ring
  have h12pow : W^(m-1)*W^(m-2) = W^(m-3)*W^m := by
    rw [← Real.rpow_add hW,← Real.rpow_add hW]
    congr 1
    ring
  have h3pow : (W^(m-1))^3 = W^(m-3)*(W^m)^2 := by
    rw [← Real.rpow_mul_natCast hW.le,← Real.rpow_mul_natCast hW.le,← Real.rpow_add hW]
    congr 1
    norm_num
    ring
  have h2 : Y1^2 = Y2*X := by dsimp [Y1,Y2,X]; rw [mul_pow,h2pow]; ring
  have h12 : Y1*Y2 = Y3*X := by
    dsimp [Y1,Y2,Y3,X]
    calc
      _ = (W^(m-1)*W^(m-2))*Q^2 := by ring
      _ = _ := by rw [h12pow]; ring
  have h3 : Y1^3 = Y3*X^2 := by dsimp [Y1,Y3,X]; rw [mul_pow,h3pow]; ring
  obtain ⟨b1,b2,b3⟩ := strip2Dt_logJetMajorants (by linarith only [hm] : 3 ≤ m)
    (by dsimp [X]; positivity) (by dsimp [Y1]; positivity)
    (by dsimp [Y2]; positivity) (by dsimp [Y3]; positivity) h2 h12 h3
  have gj := strip2Dt_garfLogJets n (by omega : 3 ≤ n) hQ hS hneg V hV
  have logbounds :
      |derivWithin (fun x => Real.log (1+|x|^m*Q)) S V| ≤ B*Y1 ∧
      |derivWithin (derivWithin (fun x => Real.log (1+|x|^m*Q)) S) S V| ≤ B*Y2 ∧
      |derivWithin (derivWithin (derivWithin (fun x => Real.log (1+|x|^m*Q)) S) S) S V| ≤ B*Y3 := by
    rw [gj.1,gj.2.1,gj.2.2]
    have lift {x b y : ℝ} (hy : 0 ≤ y) (hb : b ≤ B) (hx : |x| ≤ b*y) :
        |x| ≤ B*y := hx.trans (mul_le_mul_of_nonneg_right hb hy)
    have hb1 : B1 ≤ B := by dsimp only [B]; linarith only [hB2,hB3]
    have hb2 : B2 ≤ B := by dsimp only [B]; linarith only [hB1,hB3]
    have hb3 : B3 ≤ B := by dsimp only [B]; linarith only [hB1,hB2]
    have e1 := lift (show 0 ≤ Y1 by positivity) hb1 b1
    have e2 := lift (show 0 ≤ Y2 by positivity) hb2 b2
    have e3 := lift (show 0 ≤ Y3 by positivity) hb3 b3
    refine ⟨?_,?_,?_⟩
    · simpa only [Y1,X,m,W,mul_assoc] using e1
    · simpa only [Y1,Y2,X,m,W,mul_assoc] using e2
    · convert e3 using 2
      dsimp only [Y1,Y2,Y3,X,m,W]
      ring
  have scale {k : ℕ} (hk : 0 < k) {y : ℝ}
      (hb : |iteratedDerivWithin k (fun x => Real.log (1+|x|^m*Q)) S V| ≤ B*y) :
      |iteratedDerivWithin k (fun x => garfinklePhi c (u,-|x|^(2*m))) S V| ≤ 2*B*y := by
    rw [rrF1T2_garfinkleLeadingJets hu S hk,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have H := mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) hb
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2*1)
    simpa only [mul_one,mul_assoc] using H
  refine ⟨?_,?_,?_⟩
  · simpa only [Y1,mul_assoc,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
      scale (by norm_num : 0 < (1 : ℕ)) (by
        simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using logbounds.1)
  · simpa only [Y2,mul_assoc,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
      scale (by norm_num : 0 < (2 : ℕ)) (by
        simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using logbounds.2.1)
  · simpa only [Y3,mul_assoc,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
      scale (by norm_num : 0 < (3 : ℕ)) (by
        simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using logbounds.2.2)

end CriticalCollapse.RrChainC
