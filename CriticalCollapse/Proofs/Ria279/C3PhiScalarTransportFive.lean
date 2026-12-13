module

public import CriticalCollapse.Proofs.Ria279.C3PhiTransportFive
public import CriticalCollapse.Proofs.Ria279.C3PhiIntegrationFive
public import CriticalCollapse.Proofs.LocRi191.Quotients

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt Rij276

/-- Graph node RIB-C3PHI, B23b transport from its exact numerator
(RI-GAPS-B L306–323): the T2 numerator bound gives the outgoing third
scalar estimate by an integrable inverse-square-root kernel. -/
theorem ribC3phi_scalarThird_of_transportNumerator {D : Set (ℝ × ℝ)}
    {r f F : ℝ × ℝ → ℝ} {c CN : ℝ}
    (hD : UniqueDiffOn ℝ D) (hD0 : D ⊆ GarfExact.D0)
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 4 f D)
    (hF1 : DifferentiableOn ℝ F D)
    (hF2 : ∀ p ∈ D, p.1 < p.2 → ContDiffWithinAt ℝ 2 F D p)
    (hcl : ∀ p ∈ D, p ∈ closure (interior D))
    (htri : ∀ p ∈ D, centreTriangle p.1 p.2 ⊆ D)
    (hgeo : ∀ p ∈ D, (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4)
    (hCN : 0 ≤ CN)
    (he : EqOn (fun q => 2*r q*partialU D (partialV D f) q)
      (fun q => F q-partialU D r q*partialV D f q-partialV D r q*partialU D f q) D)
    (hbound : ∀ p ∈ D,
      |partialV D (partialV D F) p-
        5*partialV D r p*partialU D (partialV D (partialV D f)) p-
        4*partialV D (partialV D r) p*partialU D (partialV D f) p-
        2*partialU D (partialV D r) p*partialV D (partialV D f) p-
        partialU D (partialV D (partialV D r)) p*partialV D f p-
        partialV D (partialV D (partialV D r)) p*partialU D f p| ≤
      CN*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) :
    ∀ p ∈ D, p.1 < p.2 → |partialV D (partialV D (partialV D f)) p| ≤
      (8*CN)*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  have ha := contDiffOn_partialV (n := 1)
    (contDiffOn_partialV (n := 2) (contDiffOn_partialV (n := 3) hf hD) hD) hD
  intro p hp hlt
  let T := |p.1|^(c^2+1)*|p.2|^(-c^2-2)
  have hT : 0 ≤ T := mul_nonneg (Real.rpow_nonneg (abs_nonneg p.1) _) (Real.rpow_nonneg (abs_nonneg p.2) _)
  have hR : 0 < r p := by linarith only [(hgeo p hp).1,hlt]
  have hseg (s : ℝ) (hs : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D :=
    htri p hp ⟨hs.1,hs.2,le_rfl⟩
  have hrz : r (p.2,p.2) = 0 := by
    have hh := hgeo (p.2,p.2) (hseg p.2 ⟨hlt.le,le_rfl⟩)
    linarith only [hh.1,hh.2]
  have hgap : p.2-p.1 ≤ 4*r p := by linarith only [(hgeo p hp).1]
  have hb (s : ℝ) (hs : s ∈ Ioo p.1 p.2) :
      |partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D (partialV D f)) q) (s,p.2)| ≤
        CN/Real.sqrt (r (s,p.2))*T := by
    have hq := hseg s ⟨hs.1.le,hs.2.le⟩
    have hRs : 0 < r (s,p.2) := by linarith only [(hgeo (s,p.2) hq).1,hs.2]
    have hS : 0 < Real.sqrt (r (s,p.2)) := Real.sqrt_pos.mpr hRs
    rw [ribC3phi_thirdTransport hD hr hf hF1 hcl he hq (hF2 (s,p.2) hq hs.2) hRs,
      abs_div,abs_of_pos (by positivity : 0 < 2*Real.sqrt (r (s,p.2)))]
    have hU : |s| ≤ |p.1| := by
      rw [abs_of_neg ((hD0 hq).1.trans_lt (hD0 hq).2),abs_of_neg ((hD0 hp).1.trans_lt (hD0 hp).2)]
      linarith only [hs.1]
    have hw : |s|^(c^2+1)*|p.2|^(-c^2-2) ≤ T :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg s) hU (by nlinarith only [sq_nonneg c]))
        (Real.rpow_nonneg (abs_nonneg p.2) _)
    have hn0 := hbound (s,p.2) hq
    have hn0' :
        |partialV D (partialV D F) (s,p.2)-
          5*partialV D r (s,p.2)*partialU D (partialV D (partialV D f)) (s,p.2)-
          4*partialV D (partialV D r) (s,p.2)*partialU D (partialV D f) (s,p.2)-
          2*partialU D (partialV D r) (s,p.2)*partialV D (partialV D f) (s,p.2)-
          partialU D (partialV D (partialV D r)) (s,p.2)*partialV D f (s,p.2)-
          partialV D (partialV D (partialV D r)) (s,p.2)*partialU D f (s,p.2)| ≤
        CN*(|s|^(c^2+1)*|p.2|^(-c^2-2)) := by simpa only [mul_assoc] using hn0
    have hn := hn0'.trans (mul_le_mul_of_nonneg_left hw hCN)
    calc
      _ ≤ (CN*T)/(2*Real.sqrt (r (s,p.2))) := div_le_div_of_nonneg_right hn (by positivity)
      _ ≤ (CN*T)/Real.sqrt (r (s,p.2)) := by gcongr; linarith only [hS]
      _ = _ := by ring
  have hh := ribC3phi_of_transport hD (hr.of_le (by norm_num)) ha hlt.le hT hCN hR hseg rfl hrz
    (fun s hs => (hgeo (s,p.2) (hseg s ⟨hs.1.le,hs.2.le⟩)).1) hgap hb
  simpa only [T,mul_assoc] using hh

end CriticalCollapse.Ria279
