module

public import CriticalCollapse.Proofs.LocRi191.RegionGeometry
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates
public import CriticalCollapse.Proofs.RiBoot.Bootstrap
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set CentreExt

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1101–1102,
L1063–1073): Region I is closed under taking a centre triangle below a point. -/
theorem improveA3_region_triangle {c Λ uIn u v : ℝ} (hc : 0 < c^2) (hΛ : Λ ≠ 0)
    (hp : (u,v) ∈ regionI c Λ uIn) : centreTriangle u v ⊆ regionI c Λ uIn := by
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have he : 0 ≤ 1+alphaC c/c^2 := by unfold alphaC; positivity
  intro q hq
  have hKpos : 0 < K := by
    dsimp [K]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ) _)
  have hv : v < 0 := by
    have hh := hp.2.2.2
    change v ≤ -(K*|u|^(1+alphaC c/c^2)) at hh
    have hpos := mul_pos hKpos (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) (1+alphaC c/c^2))
    linarith only [hh,hpos]
  have hu : q.1 < 0 := hq.2.1.trans_lt (hq.2.2.trans_lt hv)
  refine ⟨hp.1.trans hq.1,hu,hq.2.1,?_⟩
  have habs : |q.1| ≤ |u| := by rw [abs_of_neg hu,abs_of_neg hp.2.1]; linarith [hq.1]
  have hpow := Real.rpow_le_rpow (abs_nonneg q.1) habs he
  have hm := mul_le_mul_of_nonneg_left hpow hK
  have hh := hp.2.2.2
  change q.2 ≤ -(K*|q.1|^(1+alphaC c/c^2))
  change v ≤ -(K*|u|^(1+alphaC c/c^2)) at hh
  linarith [hq.2.2]

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1101–1102):
a bootstrap-triangle point contains its entire compact centre triangle. -/
theorem improveA3_bootstrap_triangle {c Λ uIn lo hi : ℝ} (hc : 0 < c^2) (hΛ : Λ ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi) :
    centreTriangle p.1 p.2 ⊆ RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi := by
  intro q hq
  exact ⟨improveA3_region_triangle hc hΛ hp.1 hq,
    hp.2.1.trans hq.1,hq.2.1.trans (hq.2.2.trans hp.2.2.2.2),hq.2.1,
    hq.2.2.trans hp.2.2.2.2⟩

/-- Graph node P:main-proposition-region-i#improve-A3-dvr
(arXiv v1 L.1122–1132): restriction of the source centre-data predicate uses the same frozen
within-domain derivatives as restriction of the solution. -/
theorem hasCenterData_restrict {D Q : Set (ℝ × ℝ)} {Λ : ℝ} {F : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hc : HasCenterData D F Ω r φ) (hsub : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) :
    HasCenterData Q F Ω r φ := by
  refine ⟨fun p hp => hc.1 p (hsub hp),?_⟩
  intro p hp he
  have hr := hs.2.2.2.1.differentiableOn (by norm_num) p (hsub hp)
  have hφ := hs.2.2.2.2.1.differentiableOn (by norm_num) p (hsub hp)
  have hΩ := hs.2.2.1.differentiableOn (by norm_num) p (hsub hp)
  simpa only [Model2.partialU_subset hsub hQ hp hr,Model2.partialV_subset hsub hQ hp hr,
    Model2.partialU_subset hsub hQ hp hφ,Model2.partialV_subset hsub hQ hp hφ,
    Model2.partialU_subset hsub hQ hp hΩ,Model2.partialV_subset hsub hQ hp hΩ] using hc.2 p (hsub hp) he

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.978,L1068):
a coefficient and positive exponent determine a common small rpow cutoff. -/
theorem improveA3_small_rpow (A e : ℝ) (hA : 0 ≤ A) (he : 0 < e) :
    ∃ U > 0, ∀ x ∈ Icc (0:ℝ) U, A*x^e ≤ 1/2 := by
  let b := (1:ℝ)/(2*(A+1))
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b^(e⁻¹),Real.rpow_pos_of_pos hb _,?_⟩
  intro x hx
  have hp : x^e ≤ b := (Real.rpow_le_rpow hx.1 hx.2 he.le).trans_eq
    (Real.rpow_inv_rpow hb.le he.ne')
  have hden : 0 < 2*(A+1) := by positivity
  have hh := (le_div_iff₀ hden).mp hp
  have hn : 0 ≤ x^e := Real.rpow_nonneg hx.1 e
  nlinarith only [hh,hn]

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.978,
L1042–1043): the standing small initial-time choice puts the complete centre
interval into the bootstrap domain. -/
theorem improveA3_bootstrap_centre {c Λ uIn lo hi : ℝ} (hc : 0 < c^2)
    (huLo : uIn ≤ lo) (hhi : hi < 0)
    (hsmall : ((4:ℝ)^zC c*|Λ|^(1/c^2))*|uIn|^(c^2+1) ≤ 1/2) :
    ∀ t ∈ Icc lo hi, (t,t) ∈ RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi := by
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  intro t ht
  have ht0 : t < 0 := ht.2.trans_lt hhi
  have hu0 : uIn < 0 := (huLo.trans ht.1).trans_lt ht0
  have habs : |t| ≤ |uIn| := by rw [abs_of_neg ht0,abs_of_neg hu0]; linarith only [huLo,ht.1]
  have hp := Real.rpow_le_rpow (abs_nonneg t) habs (show 0 ≤ c^2+1 by positivity)
  have hm := mul_le_mul_of_nonneg_left hp hK
  have he : 1+alphaC c/c^2 = (c^2+1)+1 := by
    rw [alphaC,mul_div_cancel_left₀ _ hc.ne']
    ring
  have hx : K*|t|^(1+alphaC c/c^2) ≤ |t| := by
    rw [he,Real.rpow_add (abs_pos.mpr ht0.ne),Real.rpow_one]
    have hs : K*|t|^(c^2+1) ≤ 1/2 := hm.trans hsmall
    have hh := mul_le_mul_of_nonneg_right hs (abs_nonneg t)
    nlinarith only [hh,abs_nonneg t]
  refine ⟨⟨huLo.trans ht.1,ht0,le_rfl,?_⟩,ht.1,ht.2,le_rfl,ht.2⟩
  have hx' : K*|t|^(1+alphaC c/c^2) ≤ -t := hx.trans_eq (abs_of_neg ht0)
  change t ≤ -(K*|t|^(1+alphaC c/c^2))
  linarith only [hx']

end CriticalCollapse.LocRi191
