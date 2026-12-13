module

public import CriticalCollapse.Proofs.Remainder.BootRadiusNormalization
public import CriticalCollapse.Proofs.Remainder.BootBoundaryData
public import CriticalCollapse.Proofs.Remainder.BootScalarSource

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT, EXTE-CLOSE §§3.3–3.4, d5–d7 and b1/b2:
derive both weighted scalar forcing bounds from the original radius
equation, the boundary incoming-radius estimate, and all four finite
weighted errors. No coefficient-difference or forcing estimate is an
input. The unsuppressed X4 term and all small cone factors are explicit.
This analytic source lemma is independent of the EXT-C1 graph export. -/
theorem exterior_boot_scalar_weights {a b W q α η ε S CD X1 X2 X3 X4 Λ s : ℝ}
    (hab : a < b) (hb : b < 0) (ha : -1 ≤ a) (hW : W ∈ Ioc (0:ℝ) 1)
    (hq : 0 ≤ q+1) (hq1 : q ≤ 1) (hη : η ≤ 2) (hε : ε ∈ Icc 0 1) (hS : 0 < S)
    (hCD : 0 ≤ CD) (hX3 : 0 ≤ X3) (hX4 : 0 ≤ X4)
    (hs : 0 ≤ s) (hsq : s ≤ q+1) (hs2 : s ≤ 2) (hsα : s ≤ 2-α)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ)
    (he : IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE) :
    let Q := Icc a b ×ˢ Icc 0 W
    let AR := CD+X4
    let AU := CD+|Λ| *S*(CD+X4+S*X3)/2
    let σ := |a|^s
    let fV := fun p => partialV Q φE p-(1-ε)*partialV Q φ p
    let fU := fun p => partialU Q φE p-(1-ε)*partialU Q φ p
    let F := fun p => -(1-ε)*((partialU Q rE p/rE p-partialU Q r p/r p)*partialV Q φ p+
      (partialV Q rE p/rE p-partialV Q r p/r p)*partialU Q φ p)
    (∀ p ∈ Q,
      Ω p ≤ S*|p.1|^q ∧ ΩE p ≤ S*|p.1|^q ∧ |r p| ≤ S*|p.1| ∧
      |p.1|/S ≤ r p ∧ |p.1|/S ≤ rE p ∧
      |partialU Q r p| ≤ S ∧ |partialU Q rE p| ≤ S ∧
      |partialV Q r p| ≤ S*|p.1|^(q+2) ∧ |partialV Q rE p| ≤ S*|p.1|^(q+2) ∧
      |partialU Q φ p| ≤ S*|p.1|^(-1:ℝ) ∧ |partialV Q φ p| ≤ S*|p.1|^(q+1)) →
    (∀ p ∈ Q,
      |fV p| ≤ X1*ε*|p.1|^(q+1-η) ∧ |fU p| ≤ X2*ε*|p.1|^(1-α-η) ∧
      |Real.log (ΩE p)-Real.log (Ω p)| ≤ X3*ε*|p.1|^(-η) ∧
      |partialV Q rE p-partialV Q r p| ≤ X4*ε*|p.1|^(q+2-η)) →
    rE (b,0) = r (b,0) →
    (∀ u ∈ Icc a b, |partialU Q rE (u,0)-partialU Q r (u,0)| ≤ CD*ε*|u|^(2-η)) →
    ∀ p ∈ Q,
      |F p-(partialV Q rE p/rE p)*fU p| ≤
        (S^2*X4+σ*(S^2*AU+2*S^4*AR+S^2*X2))*ε*|p.1|^(q-η) ∧
      |F p-(partialU Q rE p/rE p)*fV p| ≤
        (S^2*X4+σ*(S^2*AU+2*S^4*AR)+S^2*X1)*ε*|p.1|^(q-η) := by
  intro Q AR AU σ fV fU F hsize hfirst hcorner hzero
  have hboundary := exterior_boot_radius_boundary hb ha hW.1 hη hq1 hε.1 hCD h he hcorner hzero
  have H := exterior_boot_radius_normalization hab hb ha hW hq hε.1 hS.le hCD hX3 hX4 hs hsq hs2 h he
    (fun p hp => ⟨(hsize p hp).1,(hsize p hp).2.1,(hsize p hp).2.2.1⟩)
    (fun p hp => ⟨(hfirst p hp).2.2.1,(hfirst p hp).2.2.2⟩)
    (fun u hu => ⟨(hboundary u hu).2,hzero u hu⟩)
  have hk : |1-ε| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hε.2])]
    linarith only [hε.1]
  intro p hp
  let x := |p.1|
  let t := x^(q+1)
  let w := ε*x^(-η)
  have hx : 0 < x := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have hw : 0 ≤ w := mul_nonneg hε.1 (Real.rpow_nonneg (abs_nonneg _) _)
  have hσ : 0 ≤ σ := Real.rpow_nonneg (abs_nonneg _) _
  have hAR : 0 ≤ AR := add_nonneg hCD hX4
  have hAU : 0 ≤ AU := by dsimp [AU]; positivity
  obtain ⟨hΩ,hΩE,hrsize,hr,hrE,hu,huE,hv,hvE,hφU,hφV⟩ := hsize p hp
  obtain ⟨hdV,hdU,_,hdR⟩ := hfirst p hp
  have hpw (A : ℝ) : x^(A-η) = x^(-η)*x^A := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have htp : x^(q+2) = x*t := by
    dsimp only [t]
    calc
      _ = x^(1:ℝ)*x^(q+1) := by rw [← Real.rpow_add hx]; congr 1; ring
      _ = _ := by rw [Real.rpow_one]
  have hUweight : x^(1-α-η) ≤ σ*x^(-η)/x := by
    have HH := exterior_cone_power hp.1.1 (hp.1.2.trans_lt hb) ha hs hsα (η := η+1)
    calc
      _ = x^((2-α)-(η+1)) := by congr 1; ring
      _ ≤ σ*x^(-(η+1)) := HH
      _ = _ := by rw [show -(η+1) = -η-1 by ring,Real.rpow_sub hx,Real.rpow_one]; ring
  have hUV : |fU p| ≤ X2*σ*w/x := by
    have hn : 0 ≤ X2*ε := by
      have HH := (abs_nonneg (fU p)).trans hdU
      exact nonneg_of_mul_nonneg_left HH (Real.rpow_pos_of_pos hx _)
    apply hdU.trans
    have HH := mul_le_mul_of_nonneg_left hUweight hn
    dsimp only [w]
    convert HH using 1 <;> ring
  have hVV : |fV p| ≤ X1*w*t := by
    apply hdV.trans_eq
    change X1*ε*x^(q+1-η) = _
    rw [hpw]
    dsimp only [w,t]
    ring
  have hRV : |partialV Q rE p-partialV Q r p| ≤ X4*w*x*t := by
    apply hdR.trans_eq
    change X4*ε*x^(q+2-η) = _
    rw [hpw,htp]
    dsimp only [w]
    ring
  have hφU' : |partialU Q φ p| ≤ S/x := by simpa only [Real.rpow_neg_one,div_eq_mul_inv] using hφU
  have hv' : |partialV Q r p| ≤ S*x*t := by
    change |partialV Q r p| ≤ S*x^(q+2) at hv
    simpa only [htp,mul_assoc] using hv
  have hvE' : |partialV Q rE p| ≤ S*x*t := by
    change |partialV Q rE p| ≤ S*x^(q+2) at hvE
    simpa only [htp,mul_assoc] using hvE
  obtain ⟨hR,hU⟩ := H p hp
  have HH := exterior_boot_scalar_factor_sources hx hS (Real.rpow_nonneg hx.le _) hw hσ
    hAR hAU hX4 hr hrE hu huE hv' hvE' hφU' hφV hk hR hU hRV hUV hVV
    (show F p = _ from rfl)
  have hweight (C : ℝ) : C*w*t/x = C*ε*x^(q-η) := by
    dsimp only [w,t]
    have hh : x^(-η)*x^(q+1)/x = x^(q-η) := by
      calc
        _ = x^(-η+(q+1))/x^(1:ℝ) := by rw [Real.rpow_add hx (-η) (q+1),Real.rpow_one]
        _ = x^((-η+(q+1))-1) := (Real.rpow_sub hx _ _).symm
        _ = _ := by congr 1; ring
    calc
      _ = C*ε*(x^(-η)*x^(q+1)/x) := by ring
      _ = _ := by rw [hh]
  exact ⟨HH.1.trans_eq (hweight _),HH.2.trans_eq (hweight _)⟩

end CriticalCollapse.Remainder
