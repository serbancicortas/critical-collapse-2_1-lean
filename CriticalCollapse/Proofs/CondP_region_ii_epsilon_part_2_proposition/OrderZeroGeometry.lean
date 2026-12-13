module

public import CriticalCollapse.Proofs.Prio10.CoveredPairBounds
public import CriticalCollapse.Proofs.Prio10.StandingBackgroundSlopes
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity
public import CriticalCollapse.Proofs.BdFam.SourceRegularity

@[expose] public section

namespace CriticalCollapse.Cond

open Set Gt36 BdFam

private theorem sliceVariation {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u a b M : ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D) (hab : a ≤ b)
    (dom : ∀ y ∈ Icc a b, (u,y) ∈ D)
    (der : ∀ y ∈ Icc a b, |partialV D f (u,y)| ≤ M) :
    |f (u,b)-f (u,a)| ≤ (b-a)*M := by
  have H := Source.chart_slice_REG hab hD dom hf
  exact (variation_le_integral hab H.1 H.2.1 H.2.2).trans (integral_abs_le_length hab H.2.2 der)

/-- The radius, its incoming derivative and the outgoing derivative of the barred
lapse on every outgoing segment follow from their values at its left endpoint
and the Step 4 bounds. The factor of width in the radius integral supplies the
full power 2n needed at the terminal corner. -/
theorem regionIIEpsilonPart2_orderZeroGeometry {n : ℕ} (hn : 1 ≤ n)
    {D : Set (ℝ × ℝ)} {O r φ : ℝ × ℝ → ℝ} {Λ A B K a u W : ℝ}
    (hs : IsDoubleNullSolution 3 Λ D O r φ)
    (dom : ∀ z ∈ Icc W 0, (u,z) ∈ D ∩ closure (interior D))
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hx : 0 < |u|) (hx1 : |u| ≤ 1)
    (hW : W ≤ 0) (hW1 : |W| ≤ 1) (hpow : |W|^(2*n) ≤ K*|u|^(a+2))
    (hseam : |u|/4 ≤ r (u,W) ∧ r (u,W) ≤ |u| ∧ |partialU D r (u,W)| ≤ B)
    (jets : ∀ z ∈ Icc W 0, 0 < partialV D r (u,z) ∧
      partialV D r (u,z) ≤ A*(|u|^(a+2)+|z|^(2*n-1:ℕ)) ∧ O (u,z) ≤ A*|u|^a) :
    let Cr := 1+A*(1+K)
    let G := |Λ| * A*Cr
    ∀ z ∈ Icc W 0, |u|/4 ≤ r (u,z) ∧ r (u,z) ≤ Cr*|u| ∧
      |partialU D r (u,z)| ≤ B+G ∧ |partialV D (bondiGammabar D r) (u,z)| ≤ G*|u|^(a+1) := by
  intro Cr G
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((pow_nonneg (abs_nonneg W) _).trans hpow)
    (Real.rpow_pos_of_pos hx _)
  have hCr : 0 ≤ Cr := by dsimp [Cr]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let X := |u|^(a+2)
  have hX : X ≤ |u| := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge hx hx1 (show 1 ≤ a+2 by linarith))
  have hX0 : 0 ≤ X := Real.rpow_nonneg hx.le _
  have rad z (hz : z ∈ Icc W 0) : |u|/4 ≤ r (u,z) ∧ r (u,z) ≤ Cr*|u| := by
    have seg y (hy : y ∈ Icc W z) := dom y ⟨hy.1,hy.2.trans hz.2⟩
    have hf : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
    have hinc := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hz.1
      (fun y (hy : y ∈ Icc W z) => (jets y ⟨hy.1,hy.2.trans hz.2⟩).1.le)
    rw [Energy2.integral_partialV_segment hs.2.1 hf
      (fun y hy => (seg y (uIcc_of_le hz.1 ▸ hy)).1)] at hinc
    have huv (y : ℝ) (hy : y ∈ Icc W z) : |partialV D r (u,y)| ≤ A*(X+|W|^(2*n-1:ℕ)) := by
      have hy' : y ∈ Icc W 0 := ⟨hy.1,hy.2.trans hz.2⟩
      rw [abs_of_pos (jets y hy').1]
      exact (jets y hy').2.1.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
        (pow_le_pow_left₀ (abs_nonneg _) (abs_le_abs_of_nonpos hy'.2 hy'.1) _)) hA)
    have changeR := le_of_abs_le (sliceVariation hs.2.1 hf hz.1 (fun y hy => (seg y hy).1) huv)
    have len : z-W ≤ |W| := by rw [abs_of_nonpos hW]; linarith only [hz.2]
    have hpoly : |W| * |W|^(2*n-1:ℕ) ≤ K*X := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ 2*n)]
      exact hpow
    have hxterm := mul_le_of_le_one_left hX0 hW1
    have hgain := (mul_le_mul_of_nonneg_right len (by positivity : 0 ≤ A*(X+|W|^(2*n-1:ℕ)))).trans
      (show |W| *(A*(X+|W|^(2*n-1:ℕ))) ≤ A*(1+K)*X by
        nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hxterm hpoly) hA])
    refine ⟨by linarith only [hseam.1,hinc],?_⟩
    dsimp only [Cr]
    linarith only [hseam.2.1,changeR.trans (hgain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))]
  have bar z (hz : z ∈ Icc W 0) : |partialV D (bondiGammabar D r) (u,z)| ≤ G*|u|^(a+1) := by
    obtain ⟨hr,hr'⟩ := rad z hz
    rw [BdBondi.bdBondi_gammabar_w hs (dom z hz).1 (dom z hz).2,abs_mul,abs_mul,abs_neg,
      abs_of_pos (hs.2.2.2.2.2.1 _ (dom z hz).1),abs_of_nonneg ((by positivity : 0 ≤ |u|/4).trans hr)]
    have H := mul_le_mul (mul_le_mul_of_nonneg_left (jets z hz).2.2 (abs_nonneg Λ)) hr'
      ((by positivity : 0 ≤ |u|/4).trans hr) (by positivity)
    exact H.trans_eq (by rw [Real.rpow_add_one hx.ne']; dsimp only [G]; ring)
  intro z hz
  have bs : ContDiffOn ℝ 1 (bondiGammabar D r) D :=
    contDiffOn_const.mul ((Calc.contDiffOn_partialU hs.2.1 hs.2.2.2.1).of_le (by norm_num))
  have vb := sliceVariation hs.2.1 bs hz.1
    (fun y hy => (dom y ⟨hy.1,hy.2.trans hz.2⟩).1) (fun y hy => bar y ⟨hy.1,hy.2.trans hz.2⟩)
  have len : z-W ≤ 1 := by rw [abs_of_nonpos hW] at hW1; linarith only [hz.2,hW1]
  have changeB : |bondiGammabar D r (u,z)-bondiGammabar D r (u,W)| ≤ G :=
    vb.trans ((mul_le_of_le_one_left (by positivity) len).trans (mul_le_of_le_one_right hG
      (Real.rpow_le_one hx.le hx1 (by linarith only [ha]))))
  have atW : |bondiGammabar D r (u,W)| ≤ 2*B := by
    simpa only [bondiGammabar,abs_mul,abs_neg,abs_of_pos (two_pos : (0:ℝ) < 2)] using
      mul_le_mul_of_nonneg_left hseam.2.2 two_pos.le
  have Z := (abs_sub_le (bondiGammabar D r (u,z)) (bondiGammabar D r (u,W)) 0).trans
    (by simpa only [sub_zero] using add_le_add changeB atW)
  simp only [sub_zero,bondiGammabar,abs_mul,abs_neg,abs_of_pos (two_pos : (0:ℝ) < 2)] at Z
  exact ⟨(rad z hz).1,(rad z hz).2,by linarith only [Z,hG],bar z hz⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_orderZeroGeometry
