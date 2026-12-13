module

public import CriticalCollapse.Proofs.RrChainA.ImprovedClippedIntegral
public import CriticalCollapse.Proofs.RrChainA.ClippedPast
public import CriticalCollapse.Proofs.Ria279.FifthStep
public import CriticalCollapse.Proofs.Ria279.ClippedMonotonicitySeven

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact Ria279 Ri211 Rij276

/-- K4a: the improved forcing and radius estimates imply the local
fifth-power energy step with the incoming cone flux retained. -/
theorem r63b4_clippedFifthEnergyStep {G : Set (ℝ × ℝ)} {Λ c C M u v seam : ℝ}
    (huv : u < v) (hus : u < seam) (hv : v < 0) (hc : 1/2 ≤ c^2)
    (hC0 : 0 ≤ C) (hM : 0 ≤ M)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ) (hD0 : G ⊆ D0)
    (hT : clippedDelta7 u v seam ⊆ G)
    (hgap : v-u ≤ 4*r (u,v))
    (hsmall : C*(r (u,v))^2*(|u|/|v|)^(c^2) ≤ 1/64)
    (hRpos : ∀ q ∈ clippedDelta7 u v seam, 0 ≤ partialV G r q ∧ partialU G r q ≤ 0)
    (hp : ∀ q ∈ clippedDelta7 u v seam,
      |partialV G r q-1/2| ≤ C*(r q)^2*(|q.1|/|q.2|)^(c^2))
    (hq : ∀ q ∈ clippedDelta7 u v seam,
      |partialU G r q+1/2| ≤ C*(r q)^2*(|q.1|/|q.2|)^(c^2))
    (hF : ∀ q ∈ clippedDelta7 u v seam, |scalarForcing G r c q| ≤
      4*C*(r q)^2*(|q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2))) :
    let f := fun q => φ q-phi c q
    (∀ q ∈ clippedDelta7 u v seam,
      clippedEnergy7 G f q.1 q.2 seam ≤ M*improvedWeight (c^2) r q) →
    clippedEnergy7 G f u v seam ≤
      (∫ t in min v seam..v, (partialV G f (min v seam,t))^2) +
        (128*C^2+M/2)*improvedWeight (c^2) r (u,v) := by
  intro f hE
  have hroot : (u,v) ∈ clippedDelta7 u v seam := ⟨le_rfl,le_min huv.le hus.le,le_rfl⟩
  have hz := r63b3srcClipped_centre7 huv hus hs hdata hD0 hT
  have hclosure := r63b3_clippedPast_closureInterior huv hus hT
  have hf : ContDiffOn ℝ 2 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hmon := r63b3srcClipped_radiusMonotone7 hus.le hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) hT (fun q hq => (hRpos q hq).2)
    (fun q hq => (hRpos q hq).1)
  let R := r (u,v)
  let X := (|u|/|v|)^(c^2)
  let Z := |u|^(c^2-1/2)*|v|^(-c^2-1/2)
  have hR : 0 ≤ R := (hdata.1 _ (hT hroot)).1
  have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hrad : ∀ q ∈ clippedDelta7 u v seam, 0 ≤ r q := fun q hqT => (hdata.1 q (hT hqT)).1
  have hker (q : ℝ × ℝ) (hqT : q ∈ clippedDelta7 u v seam) :=
    c2phiE_kernel_mono hv hc ⟨hqT.1,hqT.2.1.trans (min_le_left _ _),hqT.2.2⟩
  have hW : ∀ q ∈ clippedDelta7 u v seam, improvedWeight (c^2) r q ≤ R^5*Z^2 := by
    intro q hqT
    exact mul_le_mul (pow_le_pow_left₀ (hrad q hqT) (hmon q hqT) 5)
      (pow_le_pow_left₀ (by positivity) (hker q hqT).2 2) (sq_nonneg _) (by positivity)
  have hEB : ∀ q ∈ clippedDelta7 u v seam, clippedEnergy7 G f q.1 q.2 seam ≤ M*(R^5*Z^2) :=
    fun q hqT => (hE q hqT).trans (mul_le_mul_of_nonneg_left (hW q hqT) hM)
  have hmajor : ∀ q ∈ clippedDelta7 u v seam,
      partialV G (fun p => (partialU G f p)^2) q-
        partialU G (fun p => (partialV G f p)^2) q ≤
          (2*C*R*X)*((partialU G f q)^2+(partialV G f q)^2)+16*C^2*R^3*Z^2 := by
    intro q hqT
    have hqG := hT hqT
    by_cases he : q.1 = q.2
    · have hqe : q = (q.1,q.1) := Prod.ext rfl he.symm
      have hqt : q.1 ∈ Icc u (min v seam) := ⟨hqT.1,
        le_min ((hqT.2.1.trans (min_le_left _ _)).trans hqT.2.2)
          (hqT.2.1.trans (min_le_right _ _))⟩
      have ha : partialU G f q = 0 := by rw [hqe]; exact (hz q.1 hqt).2.2.2.1
      have hb : partialV G f q = 0 := by rw [hqe]; exact (hz q.1 hqt).2.2.2.2
      rw [partialV_sq (hs.2.1 q hqG) (differentiableWithinAt_partialU hf hs.2.1 hqG),
        partialU_sq (hs.2.1 q hqG) (differentiableWithinAt_partialV hf hs.2.1 hqG),ha,hb]
      simp only [zero_mul,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,mul_zero]
      positivity
    · have hlt := lt_of_le_of_ne (hqT.2.1.trans (min_le_left _ _)) he
      have hr : 0 < r q := lt_of_le_of_ne (hrad q hqT)
        (fun heq => hlt.ne ((hdata.1 q hqG).2.mp heq.symm))
      have hj := c2phiE_source_young hs hD0 hC0 hqG hlt hr
        (hclosure hqT) (hp q hqT) (hq q hqT) (hF q hqT)
      have hRX := mul_le_mul (hmon q hqT) (hker q hqT).1
        (Real.rpow_nonneg (by positivity) _) hR
      have hcoeff := mul_le_mul_of_nonneg_left hRX (show 0 ≤ 2*C by positivity)
      have hdensity := mul_le_mul_of_nonneg_right hcoeff
        (add_nonneg (sq_nonneg (partialU G f q)) (sq_nonneg (partialV G f q)))
      have hRZ := mul_le_mul (pow_le_pow_left₀ (hrad q hqT) (hmon q hqT) 3)
        (pow_le_pow_left₀ (by positivity) (hker q hqT).2 2) (sq_nonneg _) (by positivity : 0 ≤ R^3)
      have hforcing := mul_le_mul_of_nonneg_left hRZ (show 0 ≤ 16*C^2 by positivity)
      dsimp only [f] at hdensity ⊢
      nlinarith only [hj,hdensity,hforcing]
  have hint := r63b4_integrateClippedYoung huv.le hus.le
    (show 0 ≤ 2*C*R*X by positivity) (show 0 ≤ 16*C^2*R^3*Z^2 by positivity)
    (show 0 ≤ M*(R^5*Z^2) by positivity)
    hs.2.1 hf hT (fun t ht => ⟨(hz t ht).2.2.2.1,(hz t ht).2.2.2.2⟩) hEB hmajor
  have hnum := c2phiE_step_numeric hC0 hR hX hZ hM (sub_nonneg.mpr huv.le) hgap hsmall
  exact hint.trans (by
    change _ ≤ _ + (128*C^2+M/2)*(R^5*Z^2)
    nlinarith only [hnum])

end CriticalCollapse.RrChainA
