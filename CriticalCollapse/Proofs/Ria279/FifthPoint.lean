module

public import CriticalCollapse.Proofs.Ria279.FifthYoung
public import CriticalCollapse.Proofs.Rij276.WaveDifference

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact GarfR LocRi191 Ri211 Rij276

/-- Graph node C2PHI-E, E1 (C2PHI-I L166–185): the actual scalar
wave equation gives the sharpened quadratic-density differential majorant.
All derivatives are within the original source domain. The E0 forcing
bound is consumed as a proved predecessor clause, not a root hypothesis. -/
theorem c2phiE_source_young {G : Set (ℝ × ℝ)} {Λ c C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hD0 : G ⊆ D0) (hC : 0 ≤ C) {p : ℝ × ℝ} (hpG : p ∈ G)
    (hlt : p.1 < p.2) (hr : 0 < r p) (hcl : p ∈ closure (interior G))
    (hp : |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : |partialU G r p+1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hF : |scalarForcing G r c p| ≤
      4*C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))) :
    let f := fun q => φ q-phi c q
    partialV G (fun q => (partialU G f q)^2) p-
      partialU G (fun q => (partialV G f q)^2) p ≤
      2*C*r p*(|p.1|/|p.2|)^(c^2)*((partialU G f p)^2+(partialV G f p)^2)+
        16*C^2*(r p)^3*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 := by
  intro f
  have hf : ContDiffOn ℝ 2 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  rw [partialV_sq (hs.2.1 p hpG) (differentiableWithinAt_partialU hf hs.2.1 hpG),
    partialU_sq (hs.2.1 p hpG) (differentiableWithinAt_partialV hf hs.2.1 hpG),
    ← partialU_partialV_comm hf hs.2.1 hpG hcl]
  exact c2phiE_young hr (rr63aC1_differenceWave hs hD0 hpG hlt)
    (riaEs_errorI_pointwise hr hC (Real.rpow_nonneg (by positivity) _) hp hq) hF

end CriticalCollapse.Ria279
