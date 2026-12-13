module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdTransport
public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdLapseCancellation

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set GarfEight

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.3 (source L.1784–1814).
On a smooth corrected side the third-lapse estimate follows from the
matching trace error and the integrated bulk after removal of the
Garfinkle scalar term. The leading term is evaluated and cancelled
internally using the actual frozen C3 transport identity. -/
theorem firstStrip_thirdLapseEstimate {D : Set (ℝ × ℝ)} {Λ a b w W c m N H J C₁ C₂ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D))
    (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (t,w) ∈ D)
    (hrect : ∀ t ∈ Ico a b, ∃ l r : ℝ,
      l < r ∧ w ∈ Icc l r ∧ Icc a t ×ˢ Icc l r ⊆ D)
    (hb : b < 0) (hW : W < 0) (hm : 3 ≤ m) (hmN : m ≤ N)
    (hc : 2*m*c^2 = 2*m-1) (hc₁ : |c| ≤ 1)
    (hJ : Real.exp (-3*H) ≤ J) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    let U := partialU D
    let V := partialV D
    let L := fun p => Real.log (Ω p)
    let A := Real.exp (-3*H)*iteratedDerivWithin 3
      (fun v => Real.log (chartLapse c m b v)) (Iio 0) W
    let B := Real.exp (-3*H)*iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) W
    let G := fun t => (Λ/2)*V (V Ω) (t,w) -
      U (V (V φ)) (t,w)*V φ (t,w) -
      2*U (V φ) (t,w)*V (V φ) (t,w) -
      U φ (t,w)*V (V (V φ)) (t,w)
    |V (V (V L)) (b,w)-A| ≤ C₁*(|W|^(m-2)*|b|^(-(1/2):ℝ)) →
    |(∫ t in a..b, G t)+(c*B*|b|^(1/2:ℝ))*(∫ t in a..b, |t|^(-(3/2):ℝ))| ≤
      C₂*(|a|^(3*c^2+3)+|W|^(m-2)*|b|^(-(1/2):ℝ)) →
    |V (V (V L)) (a,w)| ≤ (C₁+C₂+24*J*N^3)*
      (|a|^(3*c^2+3)+|W|^(m-2)*|b|^(-(1/2):ℝ)+|W|^(m-3)*|a|^(-(1/2):ℝ)) := by
  intro U V L A B G hTrace hBulk
  have hTransport := firstStrip_thirdLapseTransport hSol hcl hab hseg hrect
  change V (V (V L)) (a,w)=V (V (V L)) (b,w)-(∫ t in a..b, G t) at hTransport
  have hLeading := firstStrip_thirdLapseLeadingCancellation (H := H) hab hb hW
    (show 0 < m by linarith only [hm]) hc
  change A + (c*B*|b|^(1/2:ℝ))*(∫ t in a..b, |t|^(-(3/2):ℝ)) =
    -2*c*B*|b|^(1/2:ℝ)*|a|^(-(1/2):ℝ) at hLeading
  have hEnd := firstStrip_thirdLapseEndpointBound (a := a) hm hmN hc₁ hb hW hJ
  change |-2*c*B*|b|^(1/2:ℝ)*|a|^(-(1/2):ℝ)| ≤
    24*J*N^3*|W|^(m-3)*|a|^(-(1/2):ℝ) at hEnd
  let P := |a|^(3*c^2+3)
  let Q := |W|^(m-2)*|b|^(-(1/2):ℝ)
  let R := |W|^(m-3)*|a|^(-(1/2):ℝ)
  let eTrace := V (V (V L)) (b,w)-A
  let eBulk := (∫ t in a..b, G t)+(c*B*|b|^(1/2:ℝ))*(∫ t in a..b, |t|^(-(3/2):ℝ))
  let leading := -2*c*B*|b|^(1/2:ℝ)*|a|^(-(1/2):ℝ)
  have hEq : V (V (V L)) (a,w) = eTrace - eBulk + leading := by
    dsimp [eTrace,eBulk,leading]
    linarith only [hTransport,hLeading]
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hJ₀ := (Real.exp_pos (-3*H)).le.trans hJ
  have hN₀ : 0 ≤ N := by linarith only [hm,hmN]
  have hK : 0 ≤ 24*J*N^3 := by positivity
  change |eTrace| ≤ C₁*Q at hTrace
  change |eBulk| ≤ C₂*(P+Q) at hBulk
  have hEndpoint : |leading| ≤ 24*J*N^3*R := by
    simpa only [leading, R, mul_assoc] using hEnd
  rw [hEq]
  calc
    _ ≤ |eTrace|+|eBulk|+|leading| := (abs_add_le _ _).trans
      (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ C₁*Q+C₂*(P+Q)+24*J*N^3*R := add_le_add (add_le_add hTrace hBulk) hEndpoint
    _ ≤ (C₁+C₂+24*J*N^3)*(P+Q+R) := by
      simp only [add_mul]
      apply add_le_add
      · apply add_le_add
        · exact mul_le_mul_of_nonneg_left (by linarith only [hP,hR]) hC₁
        · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR) hC₂
      · exact mul_le_mul_of_nonneg_left (by linarith only [hP,hQ]) hK
    _ = _ := rfl

end CriticalCollapse.EpsChainB
