module

public import CriticalCollapse.Proofs.Riasm275.MetricCartesianContinuous

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Ri211 Riabc272 CentreExt

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): the Cartesian
radial coordinate is convex, by the Euclidean triangle inequality. -/
theorem cartesianRadius_convex : ConvexOn ℝ Set.univ cartesianRadius := by
  let v : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    fun p => WithLp.toLp 2 ![p 1,p 2]
  have he (p : Fin 3 → ℝ) : ‖v p‖ = cartesianRadius p := by
    rw [EuclideanSpace.norm_eq]
    simp [v,cartesianRadius,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  refine ⟨convex_univ,?_⟩
  intro p _ q _ a b ha hb _hab
  have hv : v (a • p+b • q) = a • v p+b • v q := by
    ext i
    fin_cases i <;> simp [v]
  change cartesianRadius (a • p+b • q) ≤ a*cartesianRadius p+b*cartesianRadius q
  rw [← he,hv]
  calc
    _ ≤ ‖a • v p‖+‖b • v q‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ha,abs_of_nonneg hb,he,he]

/-- Graph node RIA-SG, regular-centre bridge (RI-GAPS-A L19-L31):
the Cartesian source domain is convex. Radial monotonicity follows from
the source centre-triangle property. -/
theorem convex_cartesianDomain_region {d K uIn : ℝ} (hd : 0 ≤ d) (hK : 0 < K) :
    Convex ℝ (cartesianDomain (regionK d K uIn)) := by
  intro p hp q hq a b ha hb hab
  have hw := (convex_region hd hK.le) hp hq ha hb hab
  have hr := cartesianRadius_convex.2 (mem_univ p) (mem_univ q) ha hb hab
  have hr0 : 0 ≤ cartesianRadius (a • p+b • q) := Real.sqrt_nonneg _
  apply riaEs_region_triangle hd hK hw
  change a*(p 0-cartesianRadius p)+b*(q 0-cartesianRadius q) ≤
      a*p 0+b*q 0-cartesianRadius (a • p+b • q) ∧
    a*p 0+b*q 0-cartesianRadius (a • p+b • q) ≤
      a*p 0+b*q 0+cartesianRadius (a • p+b • q) ∧
    a*p 0+b*q 0+cartesianRadius (a • p+b • q) ≤
      a*(p 0+cartesianRadius p)+b*(q 0+cartesianRadius q)
  simp only [smul_eq_mul] at hr
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Graph node RIA-SG, regular-centre bridge (RI-GAPS-A L19-L31):
centre points away from the initial edge are interior points in a regular
Cartesian chart, despite being boundary points of the polar orbit domain. -/
theorem centre_cartesian_interior {d K uIn t : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(d+1) < 1) (ht : t ∈ Ioo uIn 0) :
    ![t,0,0] ∈ interior (cartesianDomain (regionK d K uIn)) := by
  have hT : 0 < |t| := abs_pos.mpr ht.2.ne
  have habs : |t| ≤ |uIn| := by
    rw [abs_of_neg ht.2,abs_of_neg huIn]
    linarith [ht.1]
  have hsmall : K*|t|^(d+1) < 1 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)) hK.le).trans_lt hP1
  have hgap : t < -(K*|t|^(d+2)) := by
    have H := mul_lt_mul_of_pos_right hsmall hT
    have he : |t|^(d+2) = |t|^(d+1)*|t| := by
      rw [show d+2=(d+1)+1 by ring,Real.rpow_add hT,Real.rpow_one]
    rw [he]
    have htAbs := abs_of_neg ht.2
    nlinarith
  let U : Set (Fin 3 → ℝ) := {p | uIn < (cartesianOrbitPoint p).1 ∧
    (cartesianOrbitPoint p).1 < 0 ∧
    (cartesianOrbitPoint p).2 < -(K*|(cartesianOrbitPoint p).1|^(d+2))}
  have hcont : Continuous (fun p : Fin 3 → ℝ => -(K*|(cartesianOrbitPoint p).1|^(d+2))) :=
    (continuous_const.mul
      ((cartesianOrbitPoint_continuous.fst.abs).rpow_const (fun _ => Or.inr (by positivity)))).neg
  have ho : IsOpen U :=
    (isOpen_lt continuous_const cartesianOrbitPoint_continuous.fst).inter
      ((isOpen_lt cartesianOrbitPoint_continuous.fst continuous_const).inter
        (isOpen_lt cartesianOrbitPoint_continuous.snd hcont))
  have hsub : U ⊆ cartesianDomain (regionK d K uIn) := by
    intro p hp
    refine ⟨hp.1.le,hp.2.1,?_,hp.2.2.le⟩
    change p 0-cartesianRadius p ≤ p 0+cartesianRadius p
    have hr0 : 0 ≤ cartesianRadius p := Real.sqrt_nonneg _
    linarith
  apply interior_maximal hsub ho
  simpa [U,cartesianOrbitPoint,cartesianRadius] using ⟨ht.1,ht.2,hgap⟩

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810):
Cartesian within-domain derivatives are unique on all of Region I,
including the initial centre, by convexity and nonempty Cartesian interior. -/
theorem cartesianDomain_region_uniqueDiff {d K uIn : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(d+1) < 1) :
    UniqueDiffOn ℝ (cartesianDomain (regionK d K uIn)) := by
  apply uniqueDiffOn_convex (convex_cartesianDomain_region hd hK)
  refine ⟨![uIn/2,0,0],centre_cartesian_interior hd hK huIn hP1 ?_⟩
  constructor <;> linarith

end CriticalCollapse.Riasm275.MetricBridge
