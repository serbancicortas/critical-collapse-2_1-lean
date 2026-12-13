module

public import CriticalCollapse.Proofs.Ria279.FifthPoint
public import CriticalCollapse.Proofs.Ria279.FifthGeometry
public import CriticalCollapse.Proofs.Ria279.FifthSupremum

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact GarfR LocRi191 Ri211 Rij276

/-- Graph node C2PHI-E, E1 Step 2 (C2PHI-I L200–213): the source
wave equation, radius inputs and E0 forcing yield the actual integrated
supremum majorant. The only energy input is the true supremum control,
discharged by the energy theorem. No proof-step premise is assumed. -/
theorem c2phiE_point_step {G : Set (ℝ × ℝ)} {Λ c K uIn C u v M : ℝ}
    (hΛ : Λ < 0) (hM : 0 ≤ M) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0) (hC : 1 ≤ C)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ G, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (huv : u < v) (hroot : (u,v) ∈ G) :
    let f := fun q => φ q-phi c q
    (∀ q ∈ centreTriangle u v, energy G f q ≤ M*improvedWeight (c^2) r q) →
    energy G f (u,v) ≤ (128*C^2+M/2)*improvedWeight (c^2) r (u,v) := by
  intro f hE
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hD0 : G ⊆ D0 := hregion.trans (regionK_subset_D0 hK)
  have hv : v < 0 := (hD0 hroot).2
  have hT := hpast (u,v) hroot
  have hz := riaIe_source_centre huv hs hdata hD0 hT
  have hf : ContDiffOn ℝ 2 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hmon := improveA3_radius_monotonicity hs hΛ.le huv hT
    (fun q hqT => (hdata.1 q (hT hqT)).1)
    (fun t ht => ⟨(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2.1⟩)
  let R := r (u,v)
  let X := (|u|/|v|)^(c^2)
  let Z := |u|^(c^2-1/2)*|v|^(-c^2-1/2)
  have hR : 0 ≤ R := (hdata.1 _ hroot).1
  have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hrad : ∀ q ∈ centreTriangle u v, 0 ≤ r q := fun q hqT => (hdata.1 q (hT hqT)).1
  have hker (q : ℝ × ℝ) (hqT : q ∈ centreTriangle u v) :=
    c2phiE_kernel_mono hv (show 1/2 ≤ c^2 by linarith only [hc]) hqT
  have hW : ∀ q ∈ centreTriangle u v, improvedWeight (c^2) r q ≤ R^5*Z^2 := by
    intro q hqT
    exact mul_le_mul (pow_le_pow_left₀ (hrad q hqT) (hmon.2.1 q hqT) 5)
      (pow_le_pow_left₀ (by positivity) (hker q hqT).2 2) (sq_nonneg _) (by positivity)
  have hEB : ∀ q ∈ centreTriangle u v, energy G f q ≤ M*(R^5*Z^2) :=
    fun q hqT => (hE q hqT).trans (mul_le_mul_of_nonneg_left (hW q hqT) hM)
  have hF := c2phiE_forcing hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
  have hmajor : ∀ q ∈ centreTriangle u v,
      partialV G (fun p => (partialU G f p)^2) q-
        partialU G (fun p => (partialV G f p)^2) q ≤
          (2*C*R*X)*((partialU G f q)^2+(partialV G f q)^2)+16*C^2*R^3*Z^2 := by
    intro q hqT
    have hqG := hT hqT
    by_cases he : q.1 = q.2
    · have hqe : q = (q.1,q.1) := Prod.ext rfl he.symm
      have ha : partialU G f q = 0 := by rw [hqe]; exact (hz q.1 ⟨hqT.1,hqT.2.1.trans hqT.2.2⟩).2.2.2.1
      have hb : partialV G f q = 0 := by rw [hqe]; exact (hz q.1 ⟨hqT.1,hqT.2.1.trans hqT.2.2⟩).2.2.2.2
      rw [partialV_sq (hs.2.1 q hqG) (differentiableWithinAt_partialU hf hs.2.1 hqG),
        partialU_sq (hs.2.1 q hqG) (differentiableWithinAt_partialV hf hs.2.1 hqG),ha,hb]
      simp only [zero_mul,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,mul_zero]
      positivity
    · have hlt := lt_of_le_of_ne hqT.2.1 he
      have hr : 0 < r q := lt_of_le_of_ne (hrad q hqT)
        (fun heq => hlt.ne ((hdata.1 q hqG).2.mp heq.symm))
      have hq' : |partialU G r q+1/2| ≤ C*(r q)^2*(|q.1|/|q.2|)^(c^2) := by
        have hh := (hq q hqG).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC0)
        nlinarith only [hh]
      have hFq : |scalarForcing G r c q| ≤
          4*C*(r q)^2*(|q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)) := by
        have hh := hF q hqG
        nlinarith only [hh]
      have hj := c2phiE_source_young hs hD0 hC0 hqG hlt hr
        ((closure_mono (interior_mono hT)) (mem_closure_interior_centreTriangle huv hqT))
        (hp q hqG) hq' hFq
      have hRX := mul_le_mul (hmon.2.1 q hqT) (hker q hqT).1
        (Real.rpow_nonneg (by positivity) _) hR
      have hcoeff := mul_le_mul_of_nonneg_left hRX (show 0 ≤ 2*C by positivity)
      have hdensity := mul_le_mul_of_nonneg_right hcoeff
        (add_nonneg (sq_nonneg (partialU G f q)) (sq_nonneg (partialV G f q)))
      have hRZ := mul_le_mul (pow_le_pow_left₀ (hrad q hqT) (hmon.2.1 q hqT) 3)
        (pow_le_pow_left₀ (by positivity) (hker q hqT).2 2) (sq_nonneg _) (by positivity : 0 ≤ R^3)
      have hforcing := mul_le_mul_of_nonneg_left hRZ (show 0 ≤ 16*C^2 by positivity)
      dsimp only [f] at hdensity ⊢
      nlinarith only [hj,hdensity,hforcing]
  have hint := c2phiE_integrated_majorant huv.le (show 0 ≤ 2*C*R*X by positivity)
    hs.2.1 hf hT (fun t ht => ⟨(hz t ht).2.2.2.1,(hz t ht).2.2.2.2⟩) hEB hmajor
  have hGeom := riaEs_source_geometry hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr (u,v) hroot
  have hgap : v-u ≤ 4*R := by linarith only [hGeom.2.2.2.2.1]
  have hRU : R ≤ |u| := by
    have hu : u < 0 := huv.trans hv
    rw [abs_of_neg hu]
    linarith only [hGeom.2.2.2.2.2,hu,hv]
  have hcut := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall (hregion hroot)
  have hsq := pow_le_pow_left₀ hR hRU 2
  have hsm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC0) hX
  have hsmallR : C*R^2*X ≤ 1/64 := hsm.trans hcut
  have hnum := c2phiE_step_numeric hC0 hR hX hZ hM (sub_nonneg.mpr huv.le) hgap hsmallR
  exact hint.trans hnum

end CriticalCollapse.Ria279
