module

public import CriticalCollapse.Proofs.RiEps.BackgroundMixedThirdRegistered

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.1, both D-MISS rows):
landed background estimates, the two proved scalar transports and
explicit Garfinkle subtraction give the entire background conjunction.
Only primitive solution/centre data remain. One common coefficient and
cutoff precede the cone and fields. -/
theorem background_tilde_highU_registered {n : ℕ} {Lambda c K : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hparam : (c^2,K) ∈ campaignParameters n Lambda) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda (regionK (c^2) K uIn) O r phi →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r phi →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D,
      |partialU D (partialU D (fun q => phi q-GarfExact.phi c q)) p| ≤
        C/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) ∧
      |partialU D (partialU D (partialV D (fun q => phi q-GarfExact.phi c q))) p| ≤
        C/|p.1|^2/|p.2| *|p.1/p.2|^(1/2 : ℝ) := by
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := background_secondU_registered hn hLambda hparam
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := background_mixedThird_registered hn hLambda hparam
  obtain ⟨_hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hparam
  have hcabs : |c| ≤ 1 := by nlinarith only [sq_abs c,hc1,abs_nonneg c]
  let C := max C1 C2
  refine ⟨min U1 U2,⟨lt_min hU1.1 hU2.1,(min_le_left _ _).trans hU1.2⟩,
    C+1,by dsimp [C]; have := le_max_left C1 C2; linarith only [hC1,this],?_⟩
  intro uIn huIn hcut O r phi hs hd D p hp
  have hu : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hsub : D ⊆ D0 := regionK_subset_D0 hK
  have hv : 0 < |p.2| := abs_pos.mpr (hsub hp).2.ne
  have hx : 0 < |p.1/p.2| := by rw [abs_div]; positivity
  have hfirst := (H1 uIn huIn (hcut.trans (min_le_left _ _)) O r phi hs hd p hp).1
  have hthird := H2 uIn huIn (hcut.trans (min_le_right _ _)) O r phi hs hd p hp
  have hweight : C2/|p.1|^3*|p.1/p.2|^(3/2 : ℝ) =
      C2/|p.1|^2/|p.2| *|p.1/p.2|^(1/2 : ℝ) := by
    have hh : |p.1/p.2|^(3/2 : ℝ) = |p.1/p.2| *|p.1/p.2|^(1/2 : ℝ) := by
      rw [show (3/2 : ℝ) = 1+1/2 by norm_num,Real.rpow_add hx,Real.rpow_one]
    rw [hh,abs_div]
    field_simp
  rw [hweight] at hthird
  have hUU : |partialU D (partialU D phi) p| ≤
      C*|p.1|^(-2 : ℝ)*|p.1/p.2|^(1/2 : ℝ) := by
    rw [Real.rpow_neg hu.le,Real.rpow_two]
    calc
      _ ≤ C1/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) := hfirst
      _ ≤ C/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) := by gcongr; exact le_max_left _ _
      _ = _ := by ring
  have hUUV : |partialU D (partialU D (partialV D phi)) p| ≤
      C*|p.1|^(-2 : ℝ)*|p.2|^(-1 : ℝ)*|p.1/p.2|^(1/2 : ℝ) := by
    rw [Real.rpow_neg hu.le,Real.rpow_two,Real.rpow_neg_one]
    calc
      _ ≤ C2/|p.1|^2/|p.2| *|p.1/p.2|^(1/2 : ℝ) := hthird
      _ ≤ C/|p.1|^2/|p.2| *|p.1/p.2|^(1/2 : ℝ) := by gcongr; exact le_max_right _ _
      _ = _ := by ring
  have H := backgroundDifference_highU_bound hsub hs.2.1 hs.2.2.2.2.1 hcabs hp hUU hUUV
  simpa only [Real.rpow_neg hu.le,Real.rpow_two,Real.rpow_neg_one,div_eq_mul_inv] using H

end CriticalCollapse.RiEps
