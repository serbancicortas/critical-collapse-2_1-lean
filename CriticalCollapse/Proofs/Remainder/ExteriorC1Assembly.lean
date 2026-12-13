module

public import CriticalCollapse.Proofs.Remainder.ExteriorC1Radius
public import CriticalCollapse.Proofs.Remainder.ExteriorLapseComparison
public import CriticalCollapse.Proofs.P66ExtB.Coordinates

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-C1, EXTE-CLOSE §§3.2,3.6: assemble all four C1
families from the actual boundary trace and pointwise source estimates.
The boundary radius is integrated from exact corner matching; the
lapse estimate is obtained from its logarithm. All four stronger eta
and printed 2eta forms are concluded with one uniform coefficient.
This is an analytic source-estimate reduction, not a graph supplier. -/
theorem extC1_from_source_estimates {S D CB q η Λ : ℝ}
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hCB : 0 ≤ CB)
    (hq : -1 ≤ q) (hq1 : q ≤ 1) (hη : η ∈ Icc (0:ℝ) 1) :
    ∃ K > 0, ∀ a b W ε α : ℝ,
      a < b → b < 0 → -1 ≤ a → W ∈ Ioc (0:ℝ) 1 → 0 ≤ ε →
      ∀ Ω r φ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ →
      IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE →
      let Q := Icc a b ×ˢ Icc 0 W
      (∀ p ∈ Q, Ω p ≤ S*|p.1|^q ∧ ΩE p ≤ S*|p.1|^q ∧ |r p| ≤ S*|p.1|) →
      rE (b,0) = r (b,0) →
      (∀ u ∈ Icc a b, |partialU Q rE (u,0)-partialU Q r (u,0)| ≤ CB*ε*|u|^(2-η)) →
      (∀ p ∈ Q,
        |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ D*ε*|p.1|^(q+1-η) ∧
        |partialU Q φE p-(1-ε)*partialU Q φ p| ≤ D*ε*|p.1|^(1-α-η) ∧
        |Real.log (ΩE p)-Real.log (Ω p)| ≤ D*ε*|p.1|^(-η) ∧
        |partialV Q rE p-partialV Q r p| ≤ D*ε*|p.1|^(q+2-η)) →
      ∀ p ∈ Q,
        (|rE p-r p| ≤ K*ε*|p.1|^(q+2-η) ∧
        |partialU Q rE p-partialU Q r p| ≤ K*ε*(|p.1|^(2-η)+p.2*|p.1|^(q+1-η)) ∧
        |partialU Q φE p-(1-ε)*partialU Q φ p| ≤ K*ε*|p.1|^(1-α-η) ∧
        |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ K*ε*|p.1|^(q+1-η)) ∧
        (|rE p-r p| ≤ K*ε*|p.1|^(q+2-2*η) ∧
        |partialU Q rE p-partialU Q r p| ≤ K*ε*(|p.1|^(2-2*η)+p.2*|p.1|^(q+1-2*η)) ∧
        |partialU Q φE p-(1-ε)*partialU Q φ p| ≤ K*ε*|p.1|^(1-α-2*η) ∧
        |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ K*ε*|p.1|^(q+1-2*η)) := by
  let A := CB+D
  let B := |Λ| *S*(CB+D+S*D)/2
  let K := 1+A+B+D+CB
  have hA : 0 ≤ A := add_nonneg hCB hD
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hAK : A ≤ K := by dsimp [K]; linarith
  have hBK : B ≤ K := by dsimp [K]; linarith
  have hDK : D ≤ K := by dsimp [K]; linarith
  have hCBK : CB ≤ K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro a b W ε α hab hb ha hW hε Ω r φ ΩE rE φE hs he Q hsize hcorner hru0 hpoint
  have hboundary : ∀ u ∈ Icc a b,
      |rE (u,0)-r (u,0)| ≤ CB*ε*|u|^(q+2-η) ∧
      |partialU Q rE (u,0)-partialU Q r (u,0)| ≤ CB*ε*|u|^(2-η) := by
    intro u hu
    have hu0 : u < 0 := hu.2.trans_lt hb
    have hx : 0 < |u| := abs_pos.mpr hu0.ne
    have hx1 : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [ha,hu.1]
    have hmap (z : ℝ) (hz : z ∈ Icc u b) : (z,0) ∈ Q :=
      ⟨⟨hu.1.trans hz.1,hz.2⟩,le_rfl,hW.1.le⟩
    have hd : ∀ z ∈ Icc u b, HasDerivWithinAt (fun z => rE (z,0)-r (z,0))
        (partialU Q rE (z,0)-partialU Q r (z,0)) (Icc u b) z := by
      intro z hz
      have he' := Calc.hasDerivWithinAt_slice_partialU (p := (z,0))
        (show (0:ℝ) ∈ Icc 0 W from ⟨le_rfl,hW.1.le⟩)
        (he.2.2.2.1.differentiableOn (by norm_num) (z,0) (hmap z hz))
      have hs' := Calc.hasDerivWithinAt_slice_partialU (p := (z,0))
        (show (0:ℝ) ∈ Icc 0 W from ⟨le_rfl,hW.1.le⟩)
        (hs.2.2.2.1.differentiableOn (by norm_num) (z,0) (hmap z hz))
      exact (he'.sub hs').mono (Icc_subset_Icc hu.1 le_rfl)
    have hbound : ∀ z ∈ Ico u b,
        ‖partialU Q rE (z,0)-partialU Q r (z,0)‖ ≤ CB*ε*|u|^(2-η) := by
      intro z hz
      have hzu : |z| ≤ |u| := by
        rw [abs_of_neg (hz.2.trans hb),abs_of_neg hu0]; linarith only [hz.1]
      exact (hru0 z ⟨hu.1.trans hz.1,hz.2.le⟩).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hzu
          (by linarith only [hη.2] : 0 ≤ 2-η)) (mul_nonneg hCB hε))
    have H := norm_image_sub_le_of_norm_deriv_le_segment' hd hbound b ⟨hu.2,le_rfl⟩
    rw [Real.norm_eq_abs,hcorner,sub_self,zero_sub,abs_neg] at H
    have hlen : b-u ≤ |u| := by rw [abs_of_neg hu0]; linarith only [hb]
    have hpow : |u|^(2-η)*|u| = |u|^(3-η) := by
      calc
        _ = |u|^(2-η)*|u|^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
    refine ⟨?_,hru0 u hu⟩
    calc
      _ ≤ (CB*ε*|u|^(2-η))*(b-u) := H
      _ ≤ (CB*ε*|u|^(2-η))*|u| := by gcongr
      _ = CB*ε*|u|^(3-η) := by rw [mul_assoc,hpow]
      _ ≤ CB*ε*|u|^(q+2-η) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [hq1])) (mul_nonneg hCB hε)
  have hfirst : ∀ p ∈ Q,
      |partialV Q rE p-partialV Q r p| ≤ D*ε*|p.1|^(q+2-η) ∧
      |ΩE p-Ω p| ≤ (S*D)*ε*|p.1|^(q-η) := by
    intro p hp
    exact ⟨(hpoint p hp).2.2.2,exterior_lapse_from_log
      (abs_pos.mpr (hp.1.2.trans_lt hb).ne) hε hS hD
      (hs.2.2.2.2.2.1 p hp) (he.2.2.2.2.2.1 p hp)
      (hsize p hp).1 (hsize p hp).2.1 (hpoint p hp).2.2.1⟩
  have HR := extC1_radius_from_estimates hab hb ha hW (by linarith only [hq]) hε hS
    hCB hD (mul_nonneg hS hD) hs he
    (fun p hp => ⟨by rw [abs_of_pos (he.2.2.2.2.2.1 p hp)]; exact (hsize p hp).2.1,
      (hsize p hp).2.2⟩) hboundary hfirst
  intro p hp
  have hmul : 0 ≤ K*ε := mul_nonneg hK.le hε
  have widen {z s : ℝ} (hz : |z| ≤ D*ε*|p.1|^s) : |z| ≤ K*ε*|p.1|^s :=
    hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDK hε) (by positivity))
  have hr : |rE p-r p| ≤ K*ε*|p.1|^(q+2-η) := (HR p hp).1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAK hε) (by positivity))
  have hru : |partialU Q rE p-partialU Q r p| ≤ K*ε*(|p.1|^(2-η)+p.2*|p.1|^(q+1-η)) := by
    apply (HR p hp).2.trans
    have h1 := mul_le_mul_of_nonneg_right hCBK (show 0 ≤ ε*|p.1|^(2-η) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hBK (show 0 ≤ ε*p.2*|p.1|^(q+1-η) by have := hp.2.1; positivity)
    dsimp only [B] at h2
    nlinarith only [h1,h2]
  have hφu := widen (hpoint p hp).2.1
  have hφv := widen (hpoint p hp).1
  have hu0 : p.1 < 0 := hp.1.2.trans_lt hb
  have hu1 : -1 ≤ p.1 := ha.trans hp.1.1
  refine ⟨⟨hr,hru,hφu,hφv⟩,?_,?_,?_,?_⟩
  · exact hr.trans (mul_le_mul_of_nonneg_left (P66ExtB.loss_weaken hu0 hu1 hη.1) hmul)
  · apply hru.trans
    apply mul_le_mul_of_nonneg_left _ hmul
    exact add_le_add (P66ExtB.loss_weaken hu0 hu1 hη.1)
      (mul_le_mul_of_nonneg_left (P66ExtB.loss_weaken hu0 hu1 hη.1) hp.2.1)
  · exact hφu.trans (mul_le_mul_of_nonneg_left (P66ExtB.loss_weaken hu0 hu1 hη.1) hmul)
  · exact hφv.trans (mul_le_mul_of_nonneg_left (P66ExtB.loss_weaken hu0 hu1 hη.1) hmul)

end CriticalCollapse.Remainder
