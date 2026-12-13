module

public import CriticalCollapse.Proofs.Skel.RR_64_B2
public import CriticalCollapse.Proofs.GarfEight.Chart

@[expose] public section

namespace CriticalCollapse.Cond

open Set GarfEight NCData Elem EpsChainB GammaCe Ri211 Rrx294 RrChainB RrChainC

/-- The exact C23 cancellation of the third outgoing logarithmic terms.
The incoming coordinate is held fixed during differentiation. -/
theorem rr64B2_garfinkleCancellation {d m s V : ℝ} (hs : s < 0) (hV : V < 0)
    (H : ℝ) :
    let M := fun W : ℝ => Real.log (1 + |W|^m * |s|^(-(1/2):ℝ))
    Real.exp (-3*H)*(4*d^2*iteratedDerivWithin 3 M (Iio 0) V) +
      Real.exp (-3*H)*(2*d*iteratedDerivWithin 3 (chartPhi d m s) (Iio 0) V) = 0 := by
  intro M
  let a := Real.sqrt (-s)
  have ha : 0 < a := Real.sqrt_pos.2 (neg_pos.2 hs)
  have hEq : EqOn (chartPhi d m s)
      (fun W => -2*d*Real.log (a/2) + (-2*d)*M W) (Iio 0) := by
    intro W hW
    have hW' : W < 0 := hW
    have haInv : a⁻¹ = |s|^(-(1/2):ℝ) := by
      dsimp [a]
      rw [abs_of_neg hs, Real.sqrt_eq_rpow, Real.rpow_neg (neg_pos.2 hs).le]
    have hRoot : Real.sqrt (-chartV m W) = |W|^m := by
      rw [chartV, neg_neg, abs_of_neg hW', Real.sqrt_eq_rpow,
        ← Real.rpow_mul (neg_pos.2 hW').le, show 2*m*(1/2:ℝ) = m by ring]
    have hFactor : (a + |W|^m)/2 = (a/2)*(1 + |W|^m*|s|^(-(1/2):ℝ)) := by
      rw [← haInv]
      field_simp
    change -2*d*Real.log ((a + Real.sqrt (-chartV m W))/2) = _
    rw [hRoot, hFactor, Real.log_mul (by positivity) (by positivity)]
    dsimp only [M]
    ring
  rw [iteratedDerivWithin_congr hEq hV,
    iteratedDerivWithin_const_add (by decide : 0 < 3), iteratedDerivWithin_const_mul_field]
  ring

/-- Final clause of the audited RR-64-B2 statement, in its original power chart. -/
theorem rr64B2_firstStripCancellation {c Λ uIn eps : ℝ} (hΛ : Λ < 0)
    (heps : 0 < eps) (hd : cEps c eps ≠ 0) (H : ℝ → ℝ) :
    let d := cEps c eps
    let b := 1-d^2
    let m := 1/(2*b)
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let β := 2-alphaC d
    let K := (curveCoeffEps c Λ eps)^b
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    ∀ q ∈ P '' firstStrip c Λ uIn eps,
      let s := uC q.2
      let M := fun V : ℝ => Real.log (1+|V|^m*|s|^(-(1/2):ℝ))
      Real.exp (-3*H q.2)*(4*d^2*iteratedDerivWithin 3 M (Iio 0) q.2) +
        Real.exp (-3*H q.2)*(2*d*iteratedDerivWithin 3 (chartPhi d m s) (Iio 0) q.2) = 0 := by
  intro d b m P β K uC q hq s M
  obtain ⟨p, hp, rfl⟩ := hq
  have hv : p.2 < 0 :=
    hp.2.trans_lt (vCurveEps_neg c Λ eps (uEps eps) hΛ hd (uEps_neg heps))
  have hV : (P p).2 < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.2 hv) _)
  have hK : 0 < K := by
    apply Real.rpow_pos_of_pos
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.2 hΛ.ne) _)
  have hs : s < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (div_pos (abs_pos.2 hV.ne) hK) _)
  exact rr64B2_garfinkleCancellation hs hV (H (P p).2)

end CriticalCollapse.Cond
