module

public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource
public import CriticalCollapse.Proofs.Ria279.ImprovedForcing

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GarfExact NCData Elem Ri211 Ria279 MiscBGB Rij276 Rrx294

/-- K4a, first clause. The sharpened scalar forcing weight holds on
the actual clipped development, including the centre. The radius
weights come from the complete R63B-3 source export. -/
theorem r63b4_improvedScalarForcing_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
    let G := regionIEps uIn (uEps eps) c Λ eps
    let ce := cEps c eps
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ ∧ HasCenterData G (phiCenterLog ce) Ω r φ ∧
      (∀ v, (uEps eps,v) ∈ G →
        r (uEps eps,v) = bgSourceRadius hn hΛ uIn (uEps eps,v) ∧
        φ (uEps eps,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (uEps eps,v))) ∧
      ∀ p ∈ G, |scalarForcing G r ce p| ≤
        B*(r p)^2*(|p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)) := by
  obtain ⟨C,hC,U,hU,e,he,hecap,H⟩ := r63b3_source hn hΛ
  refine ⟨256*C,by positivity,U,hU,e,he,hecap,?_⟩
  intro c hc uIn huIn hu eps heps he' hIn G ce
  obtain ⟨Ω,r,φ,hs,hd,hcone,HR⟩ := H c hc uIn huIn hu eps heps he' hIn
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps ≤ 1/16 := by
    have hden : (0:ℝ) < 200*(n:ℝ)^2 := by positivity
    exact (he'.le.trans hecap).trans
      ((div_le_iff₀ hden).2 (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hce1 : ce^2 ≤ 1 := hShift.2.2.2.2.1.trans hc1.le
  have hcAbs : |ce| ≤ 1 := by rwa [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
  have ha := uEps_neg heps
  have hG0 : G ⊆ D0 := fun p hp =>
    ⟨hp.2.2.1,hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce (hp.2.1.trans_lt ha))⟩
  refine ⟨Ω,r,φ,hs,hd,hcone,?_⟩
  intro p hp
  have hp0 := hG0 hp
  let gap := p.2-p.1
  let X := |p.1|/|p.2|
  obtain ⟨_,_,_,_,_,hLo,hHi,_,_,_,_,_,_,hV,_,hU,hErr,_⟩ := HR p hp
  have hg : 0 ≤ gap := sub_nonneg.mpr hp0.1
  have hR : 0 ≤ r p := (hd.1 p hp).1
  have hGap : gap ≤ 4*r p := by dsimp [gap]; linarith only [hLo]
  have hX : 0 ≤ X^(ce^2) := by dsimp only [X]; positivity
  have hW₂ : C*(gap^2*X^(ce^2)) ≤ (64*C)*(r p)^2*X^(ce^2) := by
    have hsq := (sq_le_sq₀ hg (by positivity : 0 ≤ 4*r p)).2 hGap
    calc
      _ ≤ C*((4*r p)^2*X^(ce^2)) := by gcongr
      _ ≤ _ := by
        have hNonneg : 0 ≤ 48*C*(r p)^2*X^(ce^2) := by positivity
        nlinarith only [hNonneg]
  have hW₃ : C*(gap^3*X^(ce^2)) ≤ (64*C)*(r p)^3*X^(ce^2) := by
    have hcube := pow_le_pow_left₀ hg hGap 3
    calc
      _ ≤ C*((4*r p)^3*X^(ce^2)) := by gcongr
      _ = _ := by ring
  have eV : |partialV G r p-1/2| ≤ (64*C)*(r p)^2*X^(ce^2) := hV.trans hW₂
  have eU := hU.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans hW₂)
  have eR := hErr.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans hW₃)
  by_cases hlt : p.1 < p.2
  · have hReference := (garfExact_radius_sign hp0).2.1.mpr hlt
    have hCompare : r p ≤ 2*radius p := by dsimp [radius]; linarith only [hHi,hp0.1]
    have hb := riaEs_background_weights hcAbs hp0
    have hF := improvedForcing_scalar hReference hCompare (show 0 ≤ 64*C by positivity)
      hX eR eU eV (hb.1.trans hb.2.2) hb.2.1
    have hKernel := (riaEs_kernel_algebra (d := ce^2)
      (abs_pos.mpr (hp0.1.trans_lt hp0.2).ne) (abs_pos.mpr hp0.2.ne)).1
    rw [abs_mul] at hF
    change |scalarForcing G r ce p| ≤ _ at hF
    calc
      _ ≤ (256*C)*(r p)^2*(X^(ce^2)*(|p.1| * |p.2|)^(-(1:ℝ)/2)) := by
        convert hF using 1; ring
      _ = _ := by dsimp only [X]; rw [hKernel]
  · have hEq : p.1 = p.2 := le_antisymm hp0.1 (le_of_not_gt hlt)
    have hr0 : r p = 0 := (hd.1 p hp).2.mpr hEq
    have hV0 : partialV G r p-1/2 = 0 := abs_nonpos_iff.mp (by simpa [hr0] using eV)
    have hU0 : partialU G r p+1/2 = 0 := abs_nonpos_iff.mp (by simpa [hr0] using eU)
    have hR0 : radius p = 0 := by simp [radius,hEq]
    have hVeq := sub_eq_zero.mp hV0
    have hUeq : partialU G r p = -(1/2) := by linarith only [hU0]
    simp [scalarForcing,hr0,hR0,hVeq,hUeq]

end CriticalCollapse.RrChainA
