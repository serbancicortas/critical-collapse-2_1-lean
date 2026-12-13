module

public import CriticalCollapse.Proofs.Remainder.RectangleTransport
public import CriticalCollapse.Proofs.Remainder.ExteriorC1Radius
public import CriticalCollapse.Proofs.Remainder.ExteriorLapseComparison

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT, EXTE-CLOSE §3.3, d1/d4: the original radius
equation supplies the normalized radius and incoming-radius errors
used in the scalar forcing. Both errors gain the small cone factor.
This uses the analytic radius integration, independently of EXT-C1.
The coefficients retain their separate lapse and slope dependence. -/
theorem exterior_boot_radius_normalization {a b W q η ε S CD X3 X4 Λ s : ℝ}
    (hab : a < b) (hb : b < 0) (ha : -1 ≤ a) (hW : W ∈ Ioc (0:ℝ) 1)
    (hq : 0 ≤ q+1) (hε : 0 ≤ ε) (hS : 0 ≤ S)
    (hCD : 0 ≤ CD) (hX3 : 0 ≤ X3) (hX4 : 0 ≤ X4)
    (hs : 0 ≤ s) (hsq : s ≤ q+1) (hs2 : s ≤ 2)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ)
    (he : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE)
    (hsize : ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      Ω p ≤ S*|p.1|^q ∧ ΩE p ≤ S*|p.1|^q ∧ |r p| ≤ S*|p.1|)
    (hfirst : ∀ p ∈ Icc a b ×ˢ Icc 0 W,
      |Real.log (ΩE p)-Real.log (Ω p)| ≤ X3*ε*|p.1|^(-η) ∧
      |partialV (Icc a b ×ˢ Icc 0 W) rE p-partialV (Icc a b ×ˢ Icc 0 W) r p| ≤
        X4*ε*|p.1|^(q+2-η))
    (hzero : ∀ u ∈ Icc a b,
      |rE (u,0)-r (u,0)| ≤ CD*ε*|u|^(q+2-η) ∧
      |partialU (Icc a b ×ˢ Icc 0 W) rE (u,0)-partialU (Icc a b ×ˢ Icc 0 W) r (u,0)| ≤
        CD*ε*|u|^(2-η)) :
    let Q := Icc a b ×ˢ Icc 0 W
    let AR := CD+X4
    let AU := CD+|Λ| *S*(CD+X4+S*X3)/2
    ∀ p ∈ Q,
      |rE p-r p| ≤ AR*|a|^s*(ε*|p.1|^(-η))*|p.1| ∧
      |partialU Q rE p-partialU Q r p| ≤ AU*|a|^s*(ε*|p.1|^(-η)) := by
  intro Q AR AU
  have hL : ∀ p ∈ Q, |ΩE p-Ω p| ≤ (S*X3)*ε*|p.1|^(q-η) := by
    intro p hp
    exact exterior_lapse_from_log (abs_pos.mpr (hp.1.2.trans_lt hb).ne)
      hε hS hX3 (h.2.2.2.2.2.1 _ hp) (he.2.2.2.2.2.1 _ hp)
      (hsize p hp).1 (hsize p hp).2.1 (hfirst p hp).1
  have H := extC1_radius_from_estimates hab hb ha hW hq hε hS hCD hX4
    (mul_nonneg hS hX3) h he
    (fun p hp => ⟨by rw [abs_of_pos (he.2.2.2.2.2.1 _ hp)]; exact (hsize p hp).2.1,
      (hsize p hp).2.2⟩) hzero (fun p hp => ⟨(hfirst p hp).2,hL p hp⟩)
  intro p hp
  have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have hpow := exterior_cone_power hp.1.1 (hp.1.2.trans_lt hb) ha hs hsq (η := η)
  have hpow2 := exterior_cone_power hp.1.1 (hp.1.2.trans_lt hb) ha hs hs2 (η := η)
  obtain ⟨hR,hU⟩ := H p hp
  constructor
  · have hpR : |p.1|^(q+2-η) = |p.1|^(q+1-η)*|p.1| := by
      calc
        _ = |p.1|^(q+1-η)*|p.1|^(1:ℝ) := by
          rw [← Real.rpow_add hx]
          congr 1
          ring
        _ = _ := by rw [Real.rpow_one]
    rw [hpR] at hR
    apply hR.trans
    have HH := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (CD+X4)*ε*|p.1| by positivity)
    dsimp only [AR]
    nlinarith only [HH]
  · let K := |Λ| *S*(CD+X4+S*X3)/2
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hU' : |partialU Q rE p-partialU Q r p| ≤
        CD*ε*|p.1|^(2-η)+K*ε*|p.1|^(q+1-η) := by
      apply hU.trans
      have HH := mul_le_mul_of_nonneg_left (hp.2.2.trans hW.2)
        (show 0 ≤ K*ε*|p.1|^(q+1-η) by positivity)
      change CD*ε*|p.1|^(2-η)+K*ε*p.2*|p.1|^(q+1-η) ≤ _
      nlinarith only [HH]
    have h1 := mul_le_mul_of_nonneg_left hpow2 (mul_nonneg hCD hε)
    have h2 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hK hε)
    apply hU'.trans
    dsimp only [AU,K] at *
    nlinarith only [h1,h2]

end CriticalCollapse.Remainder
