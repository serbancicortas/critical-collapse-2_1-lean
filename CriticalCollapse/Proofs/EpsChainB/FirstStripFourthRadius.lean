module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripFourthRadiusWeights
public import CriticalCollapse.Proofs.RiiOwnerC.RadialPolynomialBounds
public import CriticalCollapse.Proofs.RrChainD.RaychaudhuriJets

@[expose] public section

namespace CriticalCollapse.EpsChainB

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.4 (source L.1816–1822).
On a smooth corrected chart side the lower-order radius, scalar and
lapse rows imply C4-r. The coefficient uses their common bound, the
radius lower bound and the matching-curve weight. It is independent of
the distance to the seam and does not require a fourth scalar jet. -/
theorem firstStrip_fourthRadiusOutgoing {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ U W T a m C κ K : ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hp : p ∈ D)
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hT : 0 < T) (hTU : T ≤ U) (ha : 0 ≤ a) (hm : 3 ≤ m)
    (hC : 1 ≤ C) (hκ : 0 < κ) (hK : 0 ≤ K) (hCurve : W^m ≤ K*T) :
    let V := partialV D
    let L := fun q => Real.log (Ω q)
    κ*U ≤ r p →
    |r p| ≤ C*U →
    |V r p| ≤ C*(U^(a+2)+W^(2*m-1)) →
    |V (V r) p| ≤ C*(U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) →
    |V (V (V r)) p| ≤ C*(U^(3*a+4)+U^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(2*m-3)) →
    |Real.sqrt (r p)*V φ p| ≤ C*(U^(a+3/2)+W^(m-1)) →
    |Real.sqrt (r p)*V (V φ) p| ≤ C*(U^(2*a+5/2)+W^(m-2)) →
    |Real.sqrt (r p)*V (V (V φ)) p| ≤
      C*(U^(3*a+7/2)+W^(m-3)+U^(a+3/2)*W^(m-2)*T^(-(1/2):ℝ)) →
    |V L p| ≤ C*(U^(a+1)+W^(m-1)*T^(-(1/2):ℝ)) →
    |V (V L) p| ≤ C*(U^(2*a+2)+W^(m-2)*T^(-(1/2):ℝ)) →
    |V (V (V L)) p| ≤ C*(U^(3*a+3)+W^(m-2)*T^(-(1/2):ℝ)+W^(m-3)*U^(-(1/2):ℝ)) →
    |V (V (V (V r))) p| ≤
      (C*max 1 (κ^(-(1/2):ℝ)))^3*(40+40*K+2*K^2)*
        (U^(4*a+5)+U^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(m-3)) := by
  intro V L hLower hr hr₁ hr₂ hr₃ hφ₁ hφ₂ hφ₃ hL₁ hL₂ hL₃
  let B := C*max 1 (κ^(-(1/2):ℝ))
  have hC₀ := zero_le_one.trans hC
  have hCB : C ≤ B := le_mul_of_one_le_right hC₀ (le_max_left _ _)
  have hB : 1 ≤ B := hC.trans hCB
  have hScale : C*κ^(-(1/2):ℝ) ≤ B :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hC₀
  have enlarge {z w : ℝ} (hw : 0 ≤ w) (hz : z ≤ C*w) : z ≤ B*w :=
    hz.trans (mul_le_mul_of_nonneg_right hCB hw)
  have unweight {z x : ℝ} (hx : 0 ≤ U^(-(1/2):ℝ)*x)
      (hz : |Real.sqrt (r p)*z| ≤ C*x) :
      |z| ≤ B*(U^(-(1/2):ℝ)*x) := by
    calc
      |z| ≤ κ^(-(1/2):ℝ)*U^(-(1/2):ℝ)*(C*x) := by
        simpa only [neg_div] using RiiOwnerC.unweight_sqrt_bound hU hκ hLower hz
      _ = (C*κ^(-(1/2):ℝ))*(U^(-(1/2):ℝ)*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hScale hx
  have weight (b : ℝ) : U^(-(1/2):ℝ)*U^b = U^(b-1/2) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have hφ₁' : |V φ p| ≤ B*(U^(a+1)+W^(m-1)*U^(-(1/2):ℝ)) := by
    have H := unweight (by positivity) hφ₁
    rw [mul_add,weight,show a+3/2-1/2 = a+1 by ring] at H
    simpa only [mul_comm (U^(-(1/2):ℝ)) (W^(m-1))] using H
  have hφ₂' : |V (V φ) p| ≤ B*(U^(2*a+2)+W^(m-2)*U^(-(1/2):ℝ)) := by
    have H := unweight (by positivity) hφ₂
    rw [mul_add,weight,show 2*a+5/2-1/2 = 2*a+2 by ring] at H
    simpa only [mul_comm (U^(-(1/2):ℝ)) (W^(m-2))] using H
  have hφ₃' : |V (V (V φ)) p| ≤
      B*(U^(3*a+3)+W^(m-3)*U^(-(1/2):ℝ)+U^(a+1)*W^(m-2)*T^(-(1/2):ℝ)) := by
    have H := unweight (by positivity) hφ₃
    refine H.trans_eq (congrArg (B * ·) ?_)
    calc
      _ = (U^(-(1/2):ℝ)*U^(3*a+7/2))+W^(m-3)*U^(-(1/2):ℝ)+
          (U^(-(1/2):ℝ)*U^(a+3/2))*W^(m-2)*T^(-(1/2):ℝ) := by ring
      _ = _ := by
        rw [weight,weight,show 3*a+7/2-1/2 = 3*a+3 by ring,show a+3/2-1/2 = a+1 by ring]
  have hPoly := RiiOwnerC.radiusFourth_polynomial_bound hB hU.le
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (enlarge hU.le hr) (enlarge (by positivity) hr₁) (enlarge (by positivity) hr₂)
    (enlarge (by positivity) hr₃) hφ₁' hφ₂' hφ₃'
    (enlarge (by positivity) hL₁) (enlarge (by positivity) hL₂) (enlarge (by positivity) hL₃)
  have hRay := RrChainD.strip2J_radiusFourth hSol hp
  change V (V (V (V r))) p =
    V (V (V r)) p*V L p+2*V (V r) p*V (V L) p+V r p*V (V (V L)) p -
    V (V r) p*(V φ p)^2-4*V r p*V φ p*V (V φ) p-
    2*r p*(V (V φ) p)^2-2*r p*V φ p*V (V (V φ)) p at hRay
  have hReorder :
      V (V (V r)) p*V L p+2*V (V r) p*V (V L) p+V r p*V (V (V L)) p =
      V (V (V L)) p*V r p+2*V (V L) p*V (V r) p+V L p*V (V (V r)) p := by ring
  rw [hReorder] at hRay
  rw [hRay]
  have hw := firstStrip_fourthRadiusWeights hU hU₁ hW hW₁ hT hTU ha hm hK hCurve
  apply hPoly.trans
  apply (mul_le_mul_of_nonneg_left hw (pow_nonneg (zero_le_one.trans hB) 3)).trans_eq
  change B^3*(_*_) = B^3*_*_
  ring

end CriticalCollapse.EpsChainB
