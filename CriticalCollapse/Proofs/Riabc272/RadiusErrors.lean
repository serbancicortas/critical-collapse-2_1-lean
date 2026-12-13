module

public import CriticalCollapse.Proofs.Riabc272.Constants
public import CriticalCollapse.Proofs.LocRi191.WeightedRadius
public import CriticalCollapse.Proofs.LocRi191.Integrated

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set CentreExt DoubleNull GarfExact LocRi191 Ri211

/-- Graph node RIA-BC, radius improvements:
the preliminary lapse majorant on a triangle-closed set implies all three
H-r estimates with the exact C_0=max(1,180|Lambda|/(1-c²)). This argument
uses the landed wave-equation integrals and requires no energy bootstrap. -/
theorem riaBc_radius_errors {D G : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (_hc : 3/4 ≤ c^2) (hc1 : c^2 < 1)
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hdiag : ∀ t, (t,t) ∈ D → UniqueDiffWithinAt ℝ {z : ℝ | (z,z) ∈ D} t)
    (hGD : G ⊆ D) (hG0 : G ⊆ D0)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hΩ : ∀ p ∈ G, Ω p ≤ 6*(|p.1|/|p.2|)^(c^2)) :
    ∀ p ∈ G,
      |partialV D r p-1/2| ≤ radiusConstant Λ (c^2)*(r p)^2*(|p.1|/|p.2|)^(c^2) ∧
      |partialU D r p+1/2| ≤ radiusConstant Λ (c^2)*
        min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) ∧
      |r p-radius p| ≤ radiusConstant Λ (c^2)*
        min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) := by
  let C := radiusConstant Λ (c^2)
  have hC : 0 ≤ C := by dsimp [C,radiusConstant]; positivity
  have hden : 0 < 1-c^2 := by linarith
  have hbig : 180*|Λ|/(1-c^2) ≤ C := le_max_right _ _
  have hmul : 180*|Λ| ≤ C*(1-c^2) := (div_le_iff₀ hden).mp hbig
  have h180 : 180*|Λ| ≤ C := by nlinarith [mul_nonneg hC (sq_nonneg c)]
  have h6 : |Λ| *6 ≤ C := by linarith [abs_nonneg Λ]
  have h12 : 2*|Λ| *6 ≤ C := by linarith [abs_nonneg Λ]
  have h6div : |Λ| *6/(1-c^2) ≤ C := (div_le_iff₀ hden).2 (by linarith [abs_nonneg Λ])
  intro p hp
  have hpD := hGD hp
  have hp0 := hG0 hp
  have htri := (hpast p hp).trans hGD
  have hr : ∀ q ∈ centreTriangle p.1 p.2, 0 ≤ r q := fun q hq => (hdata.1 q (htri hq)).1
  have hrp : 0 ≤ r p := (hdata.1 p hpD).1
  have hpow : 0 ≤ (|p.1|/|p.2|)^(c^2) := Real.rpow_nonneg (by positivity) _
  by_cases he : p.1 = p.2
  · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
    have ht : (p.1,p.1) ∈ D := by rwa [← ep]
    have hcc := hdata.2 (p.1,p.1) ht rfl
    have hz : r p = 0 := (hdata.1 p hpD).2.mpr he
    have hdu : partialU D r (p.1,p.1) = -(1/2) := by
      have hdiff := hs.2.2.2.1.differentiableOn (by norm_num) _ ht
      have hsum := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal hdiff
        (fun t ht => (hdata.1 (t,t) ht).2.mpr rfl) (hdiag _ ht) (hs.2.1 _ ht) ht
      rw [hcc.1] at hsum
      linarith
    rw [ep] at hz ⊢
    simp [hz,hcc.1,hdu,radius]
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hp0.1 he
    have hcen := riaIe_source_centre hlt hs hdata hD0 htri
    have hcc : ∀ t ∈ Icc p.1 p.2, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
        partialU D r (t,t) = -(1/2) := fun t ht =>
      ⟨(hcen t ht).1,(hcen t ht).2.1,(hcen t ht).2.2.1⟩
    have hΩtri := fun q hq => hΩ q (hpast p hp hq)
    have hm := improveA3_radius_monotonicity hs hΛ.le hlt htri hr hcc
    have ho := improveA3_outgoing_weighted hs hΛ.le hlt hp0.2 (sq_nonneg c)
      (by norm_num : (0:ℝ) ≤ 6) htri hr hcc hΩtri p ⟨le_rfl,hlt.le,le_rfl⟩
    have hi := improveA3_incoming_weighted hs hΛ.le hlt hp0.2 (sq_nonneg c) hc1
      (by norm_num : (0:ℝ) ≤ 6) htri hr hcc hΩtri
    have hrad := improveA3_radius_weighted hs hΛ.le hlt hp0.2 (sq_nonneg c) hc1
      (by norm_num : (0:ℝ) ≤ 6) htri hr hcc hΩtri
    have hlen : p.2-p.1 ≤ 2*r p := by linarith [hm.2.2]
    have hprod := mul_le_mul_of_nonneg_left hlen
      (mul_nonneg (mul_nonneg (show 0 ≤ |Λ| *6/2 by positivity) hrp) hpow)
    refine ⟨?_,?_,?_⟩
    · have hCc := mul_le_mul_of_nonneg_right h6 (mul_nonneg (sq_nonneg (r p)) hpow)
      nlinarith only [ho,hprod,hCc]
    · rw [mul_min_of_nonneg _ _ hC]
      apply le_min
      · have hhi := hi.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity : 0 ≤ |Λ| *6))
        exact hhi.trans (by nlinarith [mul_le_mul_of_nonneg_right h6 (mul_nonneg (sq_nonneg (r p)) hpow)])
      · have hhi := hi.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ |Λ| *6))
        have hCc := mul_le_mul_of_nonneg_right h6div (mul_nonneg hrp (abs_nonneg p.1))
        ring_nf at hhi hCc ⊢
        linarith
    · change |r p-(p.2-p.1)/2| ≤ _
      rw [mul_min_of_nonneg _ _ hC]
      apply le_min
      · exact hrad.1.trans (by nlinarith [mul_le_mul_of_nonneg_right h12 (mul_nonneg (pow_nonneg hrp 3) hpow)])
      · have hCc := mul_le_mul_of_nonneg_right h6div (mul_nonneg (sq_nonneg (r p)) (abs_nonneg p.1))
        have hh := hrad.2
        ring_nf at hh hCc ⊢
        linarith

end CriticalCollapse.Riabc272
