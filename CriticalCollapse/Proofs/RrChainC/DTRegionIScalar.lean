module

public import CriticalCollapse.Proofs.RrChainC.DTBackgroundTrace
public import CriticalCollapse.Proofs.RrChainC.DTOverlapScalar
public import CriticalCollapse.Proofs.RrChainC.DTGarfBounds
public import CriticalCollapse.Proofs.RrChainA.SourceOutgoingWeights
public import CriticalCollapse.Proofs.Ria279.ScalarFirst
public import CriticalCollapse.Proofs.Ria279.C2Parent
public import CriticalCollapse.Proofs.Ria279.C3PhiParentSix

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe DoubleNull Ria279 Ri211 Riabc272 GarfExact Rij276

/-- Graph node STRIP2-DT (source L.1124–1141,L.1167–1173,
L.1204,L.1242): all three actual background scalar-error jets on the
Region I cone overlap. Every input estimate is derived from the full
landed source parents; only undifferentiated source-chart values are
identified. The coefficient/cutoff precede cone scale, fields and point. -/
theorem strip2Dt_regionIScalarError (n : ℕ) (hn : 4 ≤ n)
    (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
      ∀ (u left right : ℝ) (F : ℝ → ℝ), left < right →
      (∀ V ∈ Icc left right, (u,inverseOutgoingChart n V) ∈ regionI c Λ uIn) →
      (∀ V ∈ Icc left right, F V = φ (u,inverseOutgoingChart n V)-
        garfinklePhi c (u,inverseOutgoingChart n V)) →
      ∀ V ∈ Icc left right, V < 0 →
        |derivWithin F (Icc left right) V| ≤ C*|V|^((n : ℝ)-1)*|u|^(-(1 : ℝ)/2) ∧
        |derivWithin (derivWithin F (Icc left right)) (Icc left right) V| ≤
          C*|V|^((n : ℝ)-2)*|u|^(-(1 : ℝ)/2) ∧
        |derivWithin (derivWithin (derivWithin F (Icc left right))
          (Icc left right)) (Icc left right) V| ≤ C*|V|^((n : ℝ)-3)*|u|^(-(1 : ℝ)/2) := by
  have hcB := Phia285.canonicalParameter_bounds hn hc
  let K := (4 : ℝ)^zC c*|Λ|^(1/c^2)
  let delta := 1+alphaC c/(2*c^2)-alphaC c
  have hK : 0 < K := by dsimp [K]; have := abs_pos.mpr hΛ.ne; positivity
  have hd : 0 ≤ delta := by
    have H := (improveA1_exponent hcB.1 hcB.2.1).1
    change delta = (1-c^2)*(3+2*c^2)/2 at H
    rw [H]
    exact div_nonneg (mul_nonneg (by linarith only [hcB.2.1]) (by positivity)) (by norm_num)
  obtain ⟨Q1,hQ1,U1,hU1,H1⟩ := mainPropositionRegionI_c1_phiEstimates c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨Q2,hQ2,U2,hU2,H2⟩ := mainPropositionRegionI_c2_phiEstimates c Λ hΛ hcB.1 hcB.2.1
  obtain ⟨Q3,hQ3,U3,hU3,H3⟩ := mainPropositionRegionI_c3_phiEstimates6 c Λ hΛ hcB.1 hcB.2.1
  let A := 1+Q1+Q2+Q3
  have hA : 0 < A := by dsimp [A]; positivity
  have hQ1A : Q1 ≤ A := by dsimp [A]; linarith only [hQ2,hQ3]
  have hQ2A : Q2 ≤ A := by dsimp [A]; linarith only [hQ1,hQ3]
  have hQ3A : Q3 ≤ A := by dsimp [A]; linarith only [hQ1,hQ2]
  have hindex : 2*(n : ℝ)*c^2 = 2*(n : ℝ)-1 := by
    rw [hc,mul_div_cancel₀ _ (by positivity : 2*(n : ℝ) ≠ 0)]
  obtain ⟨C,hC,HB⟩ := strip2Dt_overlapScalarBounds hA hK (sq_nonneg c)
    (by exact_mod_cast hn) hd hindex
  let U := min 1 (min U1 (min U2 (min U3 (bootstrapThreshold Λ (c^2) K))))
  have hUb : 0 < bootstrapThreshold Λ (c^2) K := riaBc_threshold_positive hΛ hcB.1 hcB.2.1 hK
  have hU : 0 < U := lt_min (by norm_num) (lt_min hU1 (lt_min hU2 (lt_min hU3 hUb)))
  have hUU1 : U ≤ U1 := (min_le_right _ _).trans (min_le_left _ _)
  have hUU2 : U ≤ U2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUU3 : U ≤ U3 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hUUb : U ≤ bootstrapThreshold Λ (c^2) K := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn Ω r φ hSol hData u left right F hlr hmap hdata V hV hV0
  have hi1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith only [huIn.1,hUU1],huIn.2⟩
  have hi2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith only [huIn.1,hUU2],huIn.2⟩
  have hi3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith only [huIn.1,hUU3],huIn.2⟩
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := by
    rw [abs_of_neg huIn.2]; linarith only [huIn.1,hUUb]
  have hgeo := mainPropositionRegionI_geometry7 hΛ hcB.1 hcB.2.1 huIn.2 hcut hSol hData
  have hp := hmap V hV
  have hu0 : u < 0 := hp.2.1
  have hT : 0 < |u| := abs_pos.mpr hu0.ne
  have hT1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    linarith only [hp.1,huIn.1,min_le_left (1 : ℝ) (min U1 (min U2 (min U3 (bootstrapThreshold Λ (c^2) K))))]
  have hW : 0 < |V| := abs_pos.mpr hV0.ne
  have hv : inverseOutgoingChart n V < 0 := by
    unfold inverseOutgoingChart
    exact neg_neg_of_pos (pow_pos (neg_pos.mpr hV0) _)
  have hY : |inverseOutgoingChart n V| = |V|^(2*(n : ℝ)) := by
    rw [inverseOutgoingChart,abs_neg,abs_of_pos (pow_pos (neg_pos.mpr hV0) _),abs_of_neg hV0]
    rw [show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; ring,Real.rpow_natCast]
  have hW1 : |V| ≤ 1 := by
    have hY1 : |inverseOutgoingChart n V| ≤ 1 := by
      rw [abs_of_neg hv]
      linarith only [hp.2.2.1,abs_of_neg hu0,hT1]
    rw [hY] at hY1
    by_contra h
    have H := Real.one_lt_rpow (lt_of_not_ge h) (by positivity : 0 < 2*(n : ℝ))
    linarith only [H,hY1]
  have hcurve : K*|u|^(c^2+2) ≤ |V|^(2*(n : ℝ)) := by
    have hpK := hp
    rw [regionI_eq_regionK (by linarith only [hcB.1] : 0 < c^2)] at hpK
    rw [← hY,abs_of_neg hv]
    linarith only [hpK.2.2.2]
  obtain ⟨_,_,_,_,_,rhi,_,_,_,_⟩ := hgeo.2 _ hp
  have hr0 : 0 ≤ r (u,inverseOutgoingChart n V) := (hData.1 _ hp).1
  have hrT : r (u,inverseOutgoingChart n V) ≤ |u| := by
    dsimp only at rhi
    linarith only [rhi,abs_nonneg (inverseOutgoingChart n V),hT.le]
  let f := fun p => φ p-garfinklePhi c p
  have hf3 : ContDiffOn ℝ 3 f (regionI c Λ uIn) := by
    have hsub : regionI c Λ uIn ⊆ D0 := by
      rw [regionI_eq_regionK (by linarith only [hcB.1] : 0 < c^2)]
      exact regionK_subset_D0 hK
    have hG : ContDiffOn ℝ 3 (garfinklePhi c) (regionI c Λ uIn) :=
      (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (GarfExact.phi c) D0).mono hsub).congr
        (fun p hp => GarfProv.phi_eq c (hsub hp))
    exact (hgeo.1 3 (by norm_num)).2.2.2.2.1.sub hG
  have p1 : |partialV (regionI c Λ uIn) f (u,inverseOutgoingChart n V)| ≤
      A*(|u|^(c^2+1)*|V|^(-2*(n : ℝ)*c^2)+|u|^delta) := by
    have H := (H1 uIn hi1 Ω r φ hSol hData _ hp).2.2.2.2
    dsimp only at H
    rw [hY,← Real.rpow_mul hW.le] at H
    have he : (2*(n : ℝ))*(-c^2) = -2*(n : ℝ)*c^2 := by ring
    rw [he] at H
    exact H.trans (mul_le_mul_of_nonneg_right hQ1A (by positivity))
  have p2 : |partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn) f)
      (u,inverseOutgoingChart n V)| ≤ A*|u|^(c^2+1)*|V|^(-2*(n : ℝ)*(c^2+1)) := by
    have H := (H2 uIn hi2 Ω r φ hSol hData _ hp).2.2.1
    dsimp only at H
    rw [hY,← Real.rpow_mul hW.le] at H
    have he : (2*(n : ℝ))*(-c^2-1) = -2*(n : ℝ)*(c^2+1) := by ring
    rw [he] at H
    have ht : |u| *|u|^(c^2) = |u|^(c^2+1) := by
      rw [mul_comm,← Real.rpow_add_one hT.ne']
    calc
      _ ≤ Q2*r (u,inverseOutgoingChart n V)*|u|^(c^2)*|V|^(-2*(n : ℝ)*(c^2+1)) := H
      _ ≤ A*|u| *|u|^(c^2)*|V|^(-2*(n : ℝ)*(c^2+1)) := by gcongr
      _ = _ := by rw [mul_assoc A,ht]
  have p3 : |partialV (regionI c Λ uIn) (partialV (regionI c Λ uIn)
      (partialV (regionI c Λ uIn) f)) (u,inverseOutgoingChart n V)| ≤
      A*|u|^(c^2+1)*|V|^(-2*(n : ℝ)*(c^2+2)) := by
    have H := (H3 uIn hi3 Ω r φ hSol hData _ hp).2
    dsimp only at H
    rw [hY,← Real.rpow_mul hW.le] at H
    have he : (2*(n : ℝ))*(-c^2-2) = -2*(n : ℝ)*(c^2+2) := by ring
    rw [he] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hQ3A (by positivity)) (by positivity))
  have bounds := HB |u| |V| _ _ _ hT hT1 hW hW1 hcurve p1 p2 p3
  have jets := strip2Dt_backgroundNegativeTrace n (by omega : 2 ≤ n) hlr hSol.2.1 hf3 hmap hdata hV hV0
  dsimp only at jets
  rwa [← jets.1,← jets.2.1,← jets.2.2] at bounds

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.1; source L.1124–1204,
L.1242): all three actual scalar jets on the negative Region I cone
portion, with a single pre-cone coefficient. The leading Garfinkle jets
and error estimates are proved separately and combined within-domain. -/
theorem strip2Dt_regionIScalar (n : ℕ) (hn : 4 ≤ n)
    (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
      ∀ (u left right : ℝ) (F : ℝ → ℝ), left < right → right < 0 →
      (∀ V ∈ Icc left right, (u,inverseOutgoingChart n V) ∈ regionI c Λ uIn) →
      (∀ V ∈ Icc left right, F V = φ (u,inverseOutgoingChart n V)) →
      ∀ V ∈ Icc left right,
        |iteratedDerivWithin 1 F (Icc left right) V| ≤ C*|V|^((n : ℝ)-1)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 2 F (Icc left right) V| ≤ C*|V|^((n : ℝ)-2)*|u|^(-(1 : ℝ)/2) ∧
        |iteratedDerivWithin 3 F (Icc left right) V| ≤ C*|V|^((n : ℝ)-3)*|u|^(-(1 : ℝ)/2) := by
  obtain ⟨UE,hUE,CE,hCE,HE⟩ := strip2Dt_regionIScalarError n hn c Λ hΛ hc
  obtain ⟨CG,hCG,HG⟩ := strip2Dt_garfPowerBounds n hn
  have hcB := Phia285.canonicalParameter_bounds hn hc
  let K := (4 : ℝ)^zC c*|Λ|^(1/c^2)
  have hK : 0 < K := by dsimp [K]; have := abs_pos.mpr hΛ.ne; positivity
  let U := min UE (bootstrapThreshold Λ (c^2) K)
  have hUb : 0 < bootstrapThreshold Λ (c^2) K := riaBc_threshold_positive hΛ hcB.1 hcB.2.1 hK
  refine ⟨U,lt_min hUE hUb,CE+CG,add_pos hCE hCG,?_⟩
  intro uIn huIn Ω r φ hSol hData u left right F hlr hr0 hmap hdata V hV
  have hiE : uIn ∈ Ico (-UE) 0 := ⟨by linarith only [huIn.1,min_le_left UE (bootstrapThreshold Λ (c^2) K)],huIn.2⟩
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := by
    rw [abs_of_neg huIn.2]
    linarith only [huIn.1,min_le_right UE (bootstrapThreshold Λ (c^2) K)]
  have hgeo := mainPropositionRegionI_geometry7 hΛ hcB.1 hcB.2.1 huIn.2 hcut hSol hData
  let I := Icc left right
  let G := fun x => garfinklePhi c (u,-|x|^(2*(n : ℝ)))
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlr
  have hneg : ∀ x ∈ I, x < 0 := fun x hx => hx.2.trans_lt hr0
  have hu : u < 0 := (hmap V hV).2.1
  have hca : |c| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hcB.2.1,sq_nonneg (c-1),sq_nonneg (c+1)]
  have qeq (x : ℝ) (hx : x ∈ I) : inverseOutgoingChart n x = -|x|^(2*(n : ℝ)) := by
    rw [inverseOutgoingChart,abs_of_neg (hneg x hx),
      show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; ring,Real.rpow_natCast]
  have hpath : ContDiffOn ℝ 3 (fun x => (u,inverseOutgoingChart n x)) I := by
    dsimp only [inverseOutgoingChart]
    fun_prop
  have hF3 : ContDiffOn ℝ 3 F I :=
    ((hgeo.1 3 (by norm_num)).2.2.2.2.1.comp hpath hmap).congr hdata
  have hsub : regionI c Λ uIn ⊆ D0 := by
    rw [regionI_eq_regionK (by linarith only [hcB.1] : 0 < c^2)]
    exact regionK_subset_D0 hK
  have hGar : ContDiffOn ℝ 3 (garfinklePhi c) (regionI c Λ uIn) :=
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (GarfExact.phi c) D0).mono hsub).congr
      (fun p hp => GarfProv.phi_eq c (hsub hp))
  have hG3 : ContDiffOn ℝ 3 G I := (hGar.comp hpath hmap).congr (by
    intro x hx
    change garfinklePhi c (u,-|x|^(2*(n : ℝ))) = garfinklePhi c (u,inverseOutgoingChart n x)
    rw [qeq x hx])
  have edata : ∀ x ∈ I, F x-G x = φ (u,inverseOutgoingChart n x)-garfinklePhi c (u,inverseOutgoingChart n x) := by
    intro x hx
    dsimp only [G]
    rw [hdata x hx,qeq x hx]
  have errors := HE uIn hiE Ω r φ hSol hData u left right (fun x => F x-G x)
    hlr hmap edata V hV (hneg V hV)
  have leading := HG c hca u hu I hI hneg V hV
  have lift (k : ℕ) (hk : k ≤ 3) (Y : ℝ)
      (he : |iteratedDerivWithin k (F-G) I V| ≤ CE*Y)
      (hg : |iteratedDerivWithin k G I V| ≤ CG*Y) :
      |iteratedDerivWithin k F I V| ≤ (CE+CG)*Y := by
    have hs := iteratedDerivWithin_sub hV hI
      ((hF3.of_le (by exact_mod_cast hk)).contDiffWithinAt hV)
      ((hG3.of_le (by exact_mod_cast hk)).contDiffWithinAt hV)
    calc
      _ = |(iteratedDerivWithin k F I V-iteratedDerivWithin k G I V)+iteratedDerivWithin k G I V| := by congr 1; ring
      _ ≤ |iteratedDerivWithin k F I V-iteratedDerivWithin k G I V|+|iteratedDerivWithin k G I V| := abs_add_le _ _
      _ ≤ CE*Y+CG*Y := by rw [← hs]; exact add_le_add he hg
      _ = _ := by ring
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_assoc] using lift 1 (by norm_num) _
      (by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,mul_assoc,Pi.sub_def,I] using errors.1) (by simpa only [mul_assoc,G] using leading.1)
  · simpa only [mul_assoc] using lift 2 (by norm_num) _
      (by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,mul_assoc,Pi.sub_def,I] using errors.2.1) (by simpa only [mul_assoc,G] using leading.2.1)
  · simpa only [mul_assoc] using lift 3 (by norm_num) _
      (by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,mul_assoc,Pi.sub_def,I] using errors.2.2) (by simpa only [mul_assoc,G] using leading.2.2)

end CriticalCollapse.RrChainC
