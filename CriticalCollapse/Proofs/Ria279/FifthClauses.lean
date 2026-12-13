module

public import CriticalCollapse.Proofs.Ria279.FifthSecondWeighted
public import CriticalCollapse.Proofs.Ria279.FifthSecondScalar
public import CriticalCollapse.Proofs.Ria279.FifthMixedAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-E (C2PHI-I L67–106,L111–275): all L0/E0/E1/E2/E3
clauses, conditionally on the explicitly consumed scalar jet clauses of
C2PHI-JET. The coefficient T is an explicit function of |Lambda| and C0
only. Every energy, integral and minimum estimate is proved here. This
is an input theorem, not an assertion that the jet predecessor is landed. -/
theorem c2phiE_of_inputs {G : Set (ℝ × ℝ)} {Λ c K uIn C : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0) (hC : 1 ≤ C)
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
    (hφ3 : ContDiffOn ℝ 3 φ G)
    (hjets : ∀ t, (t,t) ∈ G →
      partialU G (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV G (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV G (partialU G (fun q => φ q-phi c q)) (t,t) = 0 ∧
      partialV G (partialV G (fun q => φ q-phi c q)) (t,t) = 0)
    (hΩ : ∀ p ∈ G, Ω p ≤ C*(|p.1|/|p.2|)^(c^2))
    (hjetUV : ∀ t, (t,t) ∈ G →
      partialU G (partialV G (fun q => φ q-phi c q)) (t,t) = 0) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let f := fun q => φ q-phi c q
    ∀ p ∈ G,
      (1/4 ≤ partialV G r p ∧ partialV G r p ≤ 3/4 ∧
        1/4 ≤ -partialU G r p ∧ -partialU G r p ≤ 3/4 ∧
        (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
        2*r p/3 ≤ radius p ∧ radius p ≤ 2*r p) ∧
      |scalarForcing G r c p| ≤ 4*C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      energy G f p ≤ 256*C^2*(r p)^5*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 ∧
      |f p| ≤ T*min ((r p)^3*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialU G f p| ≤ T*min ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        (r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialV G f p| ≤ T*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialU G (partialV G f) p| ≤ T*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := by
  intro CG A B T f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hCG : 0 ≤ CG := by dsimp [CG]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hT32 : 32*C ≤ T := by dsimp only [T]; linarith only [hC0,hA,hB]
  have hT4A : 4*A ≤ T := by dsimp only [T]; linarith only [hC0,hA,hB]
  have hTA : A ≤ T := by dsimp only [T]; linarith only [hC0,hA,hB]
  have hTB : B ≤ T := by dsimp only [T]; linarith only [hC0,hA,hB]
  have hTD : 4*C+(3/2)*A ≤ T := by dsimp only [T]; linarith only [hC0,hA,hB]
  have hD0 : G ⊆ D0 := hregion.trans (regionK_subset_D0 hK)
  have hf2 : ContDiffOn ℝ 2 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hr2 : ContDiffOn ℝ 2 r G := hs.2.2.2.1.of_le (by norm_num)
  have hGeo := riaEs_source_geometry hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
  have hF := c2phiE_forcing hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
  have hE := c2phiE_energy_of_jets hΛ hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr hφ3 hjets
  have hCub := c2phiE_cubicScalar_of_inputs hΛ hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr hφ3 hjets
  have hFirst := c2phiE_first_of_inputs hΛ hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr hφ3 hjets hΩ
  have hWU := c2phiE_weightedU_second_of_inputs hΛ hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr hφ3 hjets hΩ
  have hzero (p : ℝ × ℝ) (hpG : p ∈ G) (he : p.1 = p.2) : f p = 0 := by
    have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
    have hd : (p.1,p.1) ∈ G := ep ▸ hpG
    change φ p-phi c p = 0
    rw [ep,(hdata.2 (p.1,p.1) hd rfl).2.1,
      (garfExact_centre c p.1 ((hD0 hd).1.trans_lt (hD0 hd).2)).2.2.2.1]
    simp only [phiCenterLog,sub_self]
  have hfirstAll (p : ℝ × ℝ) (hpG : p ∈ G) :
      |partialU G f p| ≤ A*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialV G f p| ≤ A*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := by
    by_cases he : p.1 = p.2
    · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hd : (p.1,p.1) ∈ G := ep ▸ hpG
      have hU : partialU G f p = 0 := by rw [ep]; exact (hjets p.1 hd).1
      have hV : partialV G f p = 0 := by rw [ep]; exact (hjets p.1 hd).2.1
      rw [hU,hV,abs_zero]
      constructor <;> positivity
    · exact ⟨(hFirst p hpG (lt_of_le_of_ne (hD0 hpG).1 he)).2.2.1,
        (hFirst p hpG (lt_of_le_of_ne (hD0 hpG).1 he)).2.2.2⟩
  have hSecond (p : ℝ × ℝ) (hpG : p ∈ G) : |f p| ≤
      4*A*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2| := by
    by_cases he : p.1 = p.2
    · rw [hzero p hpG he,abs_zero]
      positivity
    · have hlt := lt_of_le_of_ne (hD0 hpG).1 he
      have hTri := hpast p hpG
      have hz := riaIe_source_centre hlt hs hdata hD0 hTri
      have hmon := improveA3_radius_monotonicity hs hΛ.le hlt hTri
        (fun q hqT => (hdata.1 q (hTri hqT)).1)
        (fun t ht => ⟨(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2.1⟩)
      exact c2phiE_secondScalar_of_first hlt.le (hD0 hpG).2 hc (hdata.1 p hpG).1 hA hf2 hTri
        (hzero _ (hTri ⟨le_rfl,le_rfl,hlt.le⟩) rfl)
        (fun q hqT => ⟨(hdata.1 q (hTri hqT)).1,hmon.2.1 q hqT⟩)
        (fun q hqT => (hfirstAll q (hTri hqT)).2)
  have hUSecond (p : ℝ × ℝ) (hpG : p ∈ G) : |partialU G f p| ≤
      B*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2| := by
    by_cases he : p.1 = p.2
    · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hd : (p.1,p.1) ∈ G := ep ▸ hpG
      have hU : partialU G f p = 0 := by rw [ep]; exact (hjets p.1 hd).1
      rw [hU,abs_zero]
      have hr := (hdata.1 p hpG).1
      positivity
    · have hlt := lt_of_le_of_ne (hD0 hpG).1 he
      have hr : 0 < r p := lt_of_le_of_ne (hdata.1 p hpG).1
        (fun hh => hlt.ne ((hdata.1 p hpG).2.mp hh.symm))
      have hru : |partialU G r p| ≤ 3/4 := abs_le.mpr
        ⟨by linarith only [(hGeo p hpG).2.2.2.1],by linarith only [(hGeo p hpG).2.2.1]⟩
      have hz : r p = 0 → f p = 0 := fun hh => (hr.ne' hh).elim
      have hw := sqrtProduct_partialU hs.2.1 (hr2.of_le (by norm_num)) (hf2.of_le (by norm_num)) hpG hz
      let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
      have hfb : |f p| ≤ 2*(2*A)*r p*(r p*Z*|p.2|) := by nlinarith only [hSecond p hpG]
      have hwb : |partialU G (weightedScalar r φ c) p| ≤ Real.sqrt (r p)*(4*CG*r p*Z*|p.2|) := by
        have hh := hWU p hpG hlt
        dsimp only [CG,Z]
        nlinarith only [hh]
      have hh := weighted_to_scalar_bound (Real.sqrt_pos.mpr hr) (Real.sq_sqrt hr.le)
        (show 0 ≤ 2*A by positivity) (show 0 ≤ r p*Z*|p.2| by dsimp [Z]; positivity)
        hru hfb hw hwb
      dsimp only [B,Z] at *
      nlinarith only [hh]
  intro p hpG
  let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
  have hr : 0 ≤ r p := (hdata.1 p hpG).1
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hMixed : |partialU G (partialV G f) p| ≤ (4*C+(3/2)*A)*r p*Z := by
    by_cases he : p.1 = p.2
    · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hd : (p.1,p.1) ∈ G := ep ▸ hpG
      have hUV : partialU G (partialV G f) p = 0 := by rw [ep]; exact hjetUV p.1 hd
      rw [hUV,abs_zero]
      positivity
    · have hlt := lt_of_le_of_ne (hD0 hpG).1 he
      have hrp : 0 < r p := lt_of_le_of_ne hr (fun hh => hlt.ne ((hdata.1 p hpG).2.mp hh.symm))
      have hFp : |scalarForcing G r c p| ≤ 4*C*(r p)^2*Z := by nlinarith only [hF p hpG]
      have hru : |partialU G r p| ≤ 3/4 := abs_le.mpr
        ⟨by linarith only [(hGeo p hpG).2.2.2.1],by linarith only [(hGeo p hpG).2.2.1]⟩
      have hrv : |partialV G r p| ≤ 3/4 := abs_le.mpr
        ⟨by linarith only [(hGeo p hpG).1],(hGeo p hpG).2.1⟩
      exact c2phiE_mixed_of_first hrp hC0 hA hZ (rr63aC1_differenceWave hs hD0 hpG hlt)
        hFp (hfirstAll p hpG).1 (hfirstAll p hpG).2 hru hrv
  have hS32 := mul_le_mul_of_nonneg_right hT32 (show 0 ≤ (r p)^3*Z by positivity)
  have hS4A := mul_le_mul_of_nonneg_right hT4A (show 0 ≤ (r p)^2*Z*|p.2| by positivity)
  have hSA := mul_le_mul_of_nonneg_right hTA (show 0 ≤ (r p)^2*Z by positivity)
  have hSB := mul_le_mul_of_nonneg_right hTB (show 0 ≤ r p*Z*|p.2| by positivity)
  have hSD := mul_le_mul_of_nonneg_right hTD (show 0 ≤ r p*Z by positivity)
  refine ⟨?_,?_,hE p hpG,?_,?_,?_,?_⟩
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hGeo p hpG
    refine ⟨h1,h2,h3,h4,h5,h6,?_,?_⟩ <;> dsimp only [radius] <;> linarith only [h5,h6]
  · nlinarith only [hF p hpG]
  · rw [mul_min_of_nonneg _ _ hT.le]
    apply le_min
    · nlinarith only [hCub p hpG,hS32]
    · nlinarith only [hSecond p hpG,hS4A]
  · rw [mul_min_of_nonneg _ _ hT.le]
    apply le_min
    · nlinarith only [(hfirstAll p hpG).1,hSA]
    · nlinarith only [hUSecond p hpG,hSB]
  · nlinarith only [(hfirstAll p hpG).2,hSA]
  · nlinarith only [hMixed,hSD]

end CriticalCollapse.Ria279
