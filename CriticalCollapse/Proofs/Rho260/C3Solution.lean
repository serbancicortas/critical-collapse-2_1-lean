module

public import CriticalCollapse.Proofs.Rho260.Trace
public import CriticalCollapse.Proofs.C3Gauge.Model

@[expose] public section
namespace CriticalCollapse.Rho260
open Set CentreExt SmallSet2.Unique GtCt14 Loc4 Core239 C3Gauge

/-- Graph node C3-CT-MAIN#rho-extension: the
C3-X orders on the actual centre solution give the frozen C3 solution
carrier in null coordinates, with the same five equations. -/
theorem classUJ_isDoubleNullSolution_three {Λ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hX : X ∈ classUJ Λ F 0 δ)
    (hr : ContDiffOn ℝ 4 X.1 (deltaJ 0 δ))
    (hw : ContDiffOn ℝ 3 X.2.1 (deltaJ 0 δ))
    (hp : ContDiffOn ℝ 3 X.2.2 (deltaJ 0 δ)) :
    IsDoubleNullSolution 3 Λ (centreTriangle 0 δ)
      (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) (toNullField X.2.2) := by
  have hs := classUJ_isDoubleNullSolution hΛ hδ hX
  simp only [zero_add] at hs
  have hmap : MapsTo rhoTMap (centreTriangle 0 δ) (deltaJ 0 δ) := by
    intro p hp
    change 0 ≤ (p.2-p.1)/2 ∧ (p.2-p.1)/2 ≤ δ/2 ∧
      0+(p.2-p.1)/2 ≤ (p.2+p.1)/2 ∧ (p.2+p.1)/2 ≤ 0+δ-(p.2-p.1)/2
    exact ⟨by linarith [hp.2.1],by linarith [hp.1,hp.2.2],
      by linarith [hp.1],by linarith [hp.2.2]⟩
  have hm (n : ℕ) : ContDiffOn ℝ n rhoTMap (centreTriangle 0 δ) := by
    unfold rhoTMap
    fun_prop
  have hr' : ContDiffOn ℝ 4 (toNullField X.1) (centreTriangle 0 δ) := hr.comp (hm 4) hmap
  have hw' : ContDiffOn ℝ 3 (toNullField X.2.1) (centreTriangle 0 δ) := hw.comp (hm 3) hmap
  have hp' : ContDiffOn ℝ 3 (toNullField X.2.2) (centreTriangle 0 δ) := hp.comp (hm 3) hmap
  exact ⟨by norm_num,hs.2.1,hw'.exp,hr',hp',hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩

/-- Graph node C3-CT-MAIN#rho-extension: increasing
the classical regularity order of the same frozen solution preserves every
geometric, centre and cone-data clause of its development. -/
theorem development_upgrade_three {Λ R : ℝ} {f : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R f D Ω r φ)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) : IsDevelopment 3 Λ R f D Ω r φ := by
  obtain ⟨hR,hD,ho,hpast,hinit,_,hr,hcen,hdata⟩ := hd
  exact ⟨hR,hD,ho,hpast,hinit,hs,hr,hcen,hdata⟩

end CriticalCollapse.Rho260
