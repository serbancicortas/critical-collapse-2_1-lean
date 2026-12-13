module

public import CriticalCollapse.Proofs.Rii153.SourceGeometry
public import CriticalCollapse.Proofs.Rii153.RegionGeometry

@[expose] public section

namespace CriticalCollapse.Rii153

open Set MeasureTheory RiiX2

/-- Region II in the source (u,V) chart, arXiv v1 L.1301 and L.1418–1423:
u_in<=u<0, V_C(u)<=V<0. This unfrozen carrier uses the literal
source V_C; sourceUC_eq_energyInverse identifies its inverse endpoints. -/
def sourceRegionIIV (n : ℕ) (c Λ uIn : ℝ) : Set (ℝ × ℝ) :=
  XiOde.regionII uIn (sourceVC n c Λ)

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration (arXiv v1 L.1553–1581): the full source
(u,V) region supports the classical within-domain calculus. -/
theorem sourceRegionIIV_calculus {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) (hΛ : Λ < 0) :
    UniqueDiffOn ℝ (sourceRegionIIV n c Λ uIn) ∧
      sourceRegionIIV n c Λ uIn ⊆ closure (interior (sourceRegionIIV n c Λ uIn)) ∧
      (∀ p ∈ sourceRegionIIV n c Λ uIn, p.1 < 0) := by
  obtain ⟨hK,hβ,_,_⟩ := source_energy_parameters hn hc hΛ
  have hN : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  have hvc : Continuous (sourceVC n c Λ) :=
    (((Real.continuous_rpow_const hN).comp
      (continuous_abs.comp (continuous_const.mul
        ((Real.continuous_rpow_const (by positivity : 0 ≤ c ^ 2 + 2)).comp continuous_abs)))).neg)
  have hp : ContDiffOn ℝ 1
      (energyCurve (sourceEnergyK n c Λ) (2 - regionAlpha (c ^ 2))) (Iio 0) :=
    contDiffOn_const.mul (contDiffOn_id.neg.rpow_const_of_ne
      (fun x hx => (neg_pos.mpr hx).ne'))
  have hvc1 : ContDiffOn ℝ 1 (sourceVC n c Λ) (Iio 0) :=
    hp.congr (fun x hx => sourceVC_eq_energyCurve hn hc hΛ hx.le)
  have hm : MonotoneOn (sourceVC n c Λ) (Iio 0) := by
    intro x hx y hy hxy
    rw [sourceVC_eq_energyCurve hn hc hΛ hx.le,sourceVC_eq_energyCurve hn hc hΛ hy.le]
    exact (energyCurve_strictMono hK hβ).monotoneOn hx.le hy.le hxy
  obtain ⟨hD,hcl⟩ := regionII_calculus (a := uIn) hvc hvc1 hm
  exact ⟨hD,hcl,fun p hp => hp.1.2⟩

/-- Graph node P:energy-estimates-ii-proposition#energy-identity-dV-and-integration
(arXiv v1 L.1555): horizontal integration segments lie in the full source
region, including collapsed segments at a point on C. -/
theorem sourceRegionIIV_horizontal {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) (hΛ : Λ < 0)
    (huIn : uIn ≤ u) (hu : u < 0) (hV : V < 0) (hw : sourceVC n c Λ u ≤ V) :
    let K := sourceEnergyK n c Λ
    let β := 2 - regionAlpha (c ^ 2)
    ∀ y ∈ uIcc (energyCurve K β u) V, ∀ x ∈ uIcc u (energyInverse K β y),
      (x,y) ∈ sourceRegionIIV n c Λ uIn := by
  obtain ⟨hK,hβ,_,_⟩ := source_energy_parameters hn hc hΛ
  have hw' : energyCurve (sourceEnergyK n c Λ) (2 - regionAlpha (c ^ 2)) u ≤ V := by
    rwa [← sourceVC_eq_energyCurve hn hc hΛ hu.le]
  dsimp only
  intro y hy x hx
  have h := energyDomain_horizontal hK hβ hu hV hw' y hy x hx
  have hx0 : x < 0 := ((energyCurve_le_iff hK hβ h.2.1 hV).1 (h.2.2.1.trans h.2.2.2)).trans_lt
    (energyInverse_neg hK hV)
  exact ⟨⟨huIn.trans h.1,hx0⟩,by rw [sourceVC_eq_energyCurve hn hc hΛ hx0.le]; exact h.2.2.1,h.2.2.2.trans_lt hV⟩

/-- Graph node P:energy-estimates-ii-proposition#energy-identity-du-and-integration
(arXiv v1 L.1555): vertical integration segments lie in the full source
region, including collapsed segments at a point on C. -/
theorem sourceRegionIIV_vertical {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ))) (hΛ : Λ < 0)
    (huIn : uIn ≤ u) (hu : u < 0) (hV : V < 0) (hw : sourceVC n c Λ u ≤ V) :
    let K := sourceEnergyK n c Λ
    let β := 2 - regionAlpha (c ^ 2)
    ∀ x ∈ uIcc u (energyInverse K β V), ∀ y ∈ uIcc (energyCurve K β x) V,
      (x,y) ∈ sourceRegionIIV n c Λ uIn := by
  obtain ⟨hK,hβ,_,_⟩ := source_energy_parameters hn hc hΛ
  have hw' : energyCurve (sourceEnergyK n c Λ) (2 - regionAlpha (c ^ 2)) u ≤ V := by
    rwa [← sourceVC_eq_energyCurve hn hc hΛ hu.le]
  dsimp only
  intro x hx y hy
  have h := energyDomain_vertical hK hβ hu hV hw' x hx y hy
  have hx0 : x < 0 := ((energyCurve_le_iff hK hβ h.2.1 hV).1 (h.2.2.1.trans h.2.2.2)).trans_lt
    (energyInverse_neg hK hV)
  exact ⟨⟨huIn.trans h.1,hx0⟩,by rw [sourceVC_eq_energyCurve hn hc hΛ hx0.le]; exact h.2.2.1,h.2.2.2.trans_lt hV⟩

end CriticalCollapse.Rii153
