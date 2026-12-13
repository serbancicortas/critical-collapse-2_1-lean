module

public import CriticalCollapse.Proofs.Ria279.C3LapseAlgebra
public import CriticalCollapse.Proofs.Ria279.C3Groups
public import CriticalCollapse.Proofs.Ria279.LapseCrudeSource

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3R, P-B21 lapse groups from the pointwise inputs
(RI-GAPS-B L205–216): the three lapse terms have the outgoing radius weight. -/
theorem ribC3r_lapseGroups_transfer {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    {c : ℝ} {p : ℝ × ℝ} {Λ C J L Q19 Q20 U V X : ℝ}
    (hr0 : 0 ≤ r p) (hV : 0 < V) (hVU : V ≤ U) (hRU : r p ≤ U) (hX : 1 ≤ X)
    (hC : 0 ≤ C) (hJ : 0 ≤ 4*J) (hL : 0 ≤ 1+L) (hQ20 : 0 ≤ Q20) (hQ19 : 0 ≤ 4*Q19)
    (hp : |partialV D r p-1/2| ≤ C*(r p)^2*X)
    (hrvv : |partialV D (partialV D r) p| ≤ 4*J*r p*X*U/V)
    (hl : |partialV D (fun q => Real.log (Ω q)) p| ≤ (1+L)/V)
    (hlv : |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ Q20/V^2)
    (herr : |partialV D (partialV D (fun q => Real.log (Ω q))) p-
      partialV D (partialV D (fun q => Real.log (lapse c q))) p+Λ/2| ≤ 4*Q19*X*U/V) :
    |ribC3rLapse D Ω r c p| ≤
      (4*J*(1+L)+C*Q20+(|Λ|/2+4*Q19)/2)*X*(U/V)^2 := by
  have hh := ribC3r_lapseGroups hr0 hV hVU hRU hX hC hJ hL hQ20 hQ19
    hp hrvv hl hlv herr
  simpa only [ribC3rLapse] using hh

end CriticalCollapse.Ria279
