module

public import CriticalCollapse.Proofs.Rij276.RadiusIntegrals
public import CriticalCollapse.Proofs.Rij276.LapseKernels
public import CriticalCollapse.Proofs.RrChainA.AnomalyCenter

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull Rij276

/-- K3b/K3c. Both pure second radius jets vanish on the centre,
as a direct consequence of its prescribed data and the constraints. -/
theorem r63b4_radiusSecondCentre {G : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ c : ℝ}
    (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hd : HasCenterData G (phiCenterLog c) Ω r φ) {t : ℝ} (ht : (t,t) ∈ G) :
    partialU G (partialU G r) (t,t) = 0 ∧ partialV G (partialV G r) (t,t) = 0 := by
  have hdata := hd.2 (t,t) ht rfl
  have hr : r (t,t) = 0 := (hd.1 _ ht).2.mpr rfl
  have hΩ := hs.2.2.2.2.2.1 _ ht
  have hDiff := hs.2.2.1.differentiableOn (by norm_num) _ ht
  have hU : partialU G (fun q => Real.log (Ω q)) (t,t) = 0 := by
    rw [GT03.partialU_log (hs.2.1 _ ht) hDiff hΩ.ne',hdata.2.2.2.2.2.1,mul_zero]
  have hV : partialV G (fun q => Real.log (Ω q)) (t,t) = 0 := by
    rw [GT03.partialV_log (hs.2.1 _ ht) hDiff hΩ.ne',hdata.2.2.2.2.2.2,mul_zero]
  obtain ⟨hCu,hCv⟩ := BPIds2.gt04_constraints_of_ray hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) (hs.2.2.1.of_le (by norm_num)) ht hΩ
    (hs.2.2.2.2.2.2 _ ht).2.2.2.1 (hs.2.2.2.2.2.2 _ ht).2.2.2.2
  dsimp only [GT03.constraintU] at hCu
  dsimp only [GT03.constraintV] at hCv
  rw [hr,hU] at hCu
  rw [hr,hV] at hCv
  exact ⟨by linarith only [hCu],by linarith only [hCv]⟩

/-- K3a. The differentiated radius wave equation uses only the first
physical lapse derivatives and the closed-region radius bounds. -/
theorem r63b4_radiusMixedThirdBounds {G : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ d A B C : ℝ}
    (hs : IsDoubleNullSolution 2 Λ G Ω r φ) (hG : G ⊆ GarfExact.D0)
    (hcl : G ⊆ closure (interior G)) (hA : 0 ≤ A)
    {p : ℝ × ℝ} (hp : p ∈ G)
    (hr : 0 ≤ r p ∧ r p ≤ p.2-p.1) (hrv : |partialV G r p| ≤ 1)
    (hru : |partialU G r p| ≤ 1) :
    let X := |p.1|/|p.2|
    Ω p ≤ A*X^d →
    |partialV G Ω p| ≤ B*X^d/|p.2| →
    |partialU G Ω p| ≤ C*X^d/|p.1| →
    |partialU G (partialV G (partialV G r)) p| ≤ (|Λ|/2)*(B+A)*X^(d+1) ∧
    |partialV G (partialU G (partialU G r)) p| ≤ (|Λ|/2)*(C+A)*X^d := by
  intro X hΩ hΩv hΩu
  obtain ⟨huv,hv⟩ := hG hp
  have hu := huv.trans_lt hv
  have hV := abs_pos.mpr hv.ne
  have hU := abs_pos.mpr hu.ne
  have hVU : |p.2| ≤ |p.1| := by rwa [abs_of_neg hv,abs_of_neg hu,neg_le_neg_iff]
  have hX : 0 < X := div_pos hU hV
  have hX1 : 1 ≤ X := (le_div_iff₀ hV).2 (by simpa using hVU)
  have hR : r p ≤ |p.1| := hr.2.trans (by rw [abs_of_neg hu]; linarith only [hv])
  have hΩ0 := (hs.2.2.2.2.2.1 p hp).le
  have hOut : |r p * partialV G Ω p| ≤ B*X^(d+1) := by
    rw [abs_mul,abs_of_nonneg hr.1,Real.rpow_add hX,Real.rpow_one]
    calc
      _ ≤ |p.1| *(B*X^d/|p.2|) := mul_le_mul hR hΩv (abs_nonneg _) hU.le
      _ = _ := by dsimp only [X]; ring
  have hIn : |r p * partialU G Ω p| ≤ C*X^d := by
    rw [abs_mul,abs_of_nonneg hr.1]
    calc
      _ ≤ |p.1| *(C*X^d/|p.1|) := mul_le_mul hR hΩu (abs_nonneg _) hU.le
      _ = _ := by field_simp
  have hXmono : X^d ≤ X^(d+1) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hProdV : |Ω p * partialV G r p| ≤ A*X^(d+1) := by
    rw [abs_mul,abs_of_nonneg hΩ0]
    calc
      _ ≤ (A*X^d)*1 := mul_le_mul hΩ hrv (abs_nonneg _) (hΩ0.trans hΩ)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hXmono hA
  have hProdU : |Ω p * partialU G r p| ≤ A*X^d := by
    rw [abs_mul,abs_of_nonneg hΩ0]
    simpa only [mul_one] using mul_le_mul hΩ hru (abs_nonneg _) (hΩ0.trans hΩ)
  obtain ⟨eV,eU⟩ := radiusWave_derivatives hs hcl p hp
  constructor
  · rw [eV,abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ (|Λ|/2)*(B*X^(d+1)+A*X^(d+1)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hOut hProdV)) (by positivity)
      _ = _ := by ring
  · rw [eU,abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ (|Λ|/2)*(C*X^d+A*X^d) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hIn hProdU)) (by positivity)
      _ = _ := by ring

/-- The K3b horizontal integral from either the cone or the centre
retains the full radius-gap weight. -/
theorem r63b4_outgoingRadiusSecondTransport {G : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ} {u v b d A : ℝ} (hG : UniqueDiffOn ℝ G)
    (hr : ContDiffOn ℝ 3 r G) (hub : u ≤ b) (hbv : b ≤ v) (hv : v < 0)
    (hd : 0 ≤ d+1) (hA : 0 ≤ A)
    (hSeg : ∀ s ∈ Icc u b, (s,v) ∈ G)
    (hBound : ∀ s ∈ Ioo u b, |partialU G (partialV G (partialV G r)) (s,v)| ≤
      A*(|s|/|v|)^(d+1)) :
    |partialV G (partialV G r) (u,v)| ≤
      |partialV G (partialV G r) (b,v)|+A*(v-u)*(|u|/|v|)^(d+1) := by
  let T := partialV G (partialV G r)
  let M := A*(|u|/|v|)^(d+1)
  have hT : ContDiffOn ℝ 1 T G := contDiffOn_partialV (n := 1)
    (contDiffOn_partialV (n := 2) hr hG) hG
  have hDeriv (s : ℝ) (ht : s ∈ Ioo u b) :
      HasDerivAt (fun t => T (t,v)) (partialU G T (s,v)) s := by
    have hPath : HasDerivWithinAt (fun t : ℝ => (t,v)) ((1:ℝ),0) (Icc u b) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ v)
    have hDiff := hT.differentiableOn one_ne_zero _ (hSeg s ⟨ht.1.le,ht.2.le⟩)
    exact (hDiff.hasFDerivWithinAt.comp_hasDerivWithinAt s hPath hSeg).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hBnd (s : ℝ) (hs : s ∈ Ioo u b) : |partialU G T (s,v)| ≤ M := by
    have hs0 : s < 0 := (hs.2.trans_le hbv).trans hv
    have hsu : |s| ≤ |u| := by
      rw [abs_of_neg hs0,abs_of_neg (hs.1.trans hs0)]
      exact neg_le_neg hs.1.le
    exact (hBound s hs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hsu (abs_nonneg _)) hd) hA)
  have hNorm := norm_sub_le_integral_of_norm_deriv_le_of_le hub
    (show ContinuousOn (fun s => T (s,v)) (Icc u b) from hT.continuousOn.comp (by fun_prop) hSeg)
    (fun s hs => (hDeriv s hs).differentiableAt.differentiableWithinAt)
    (ae_of_all _ (fun s hs => by rw [(hDeriv s hs).deriv,Real.norm_eq_abs]; exact hBnd s hs))
    (intervalIntegrable_const (c := M))
  have hInt : |T (u,v)-T (b,v)| ≤ (b-u)*M := by
    simpa only [Real.norm_eq_abs,abs_sub_comm,intervalIntegral.integral_const,smul_eq_mul] using hNorm
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hTri := abs_add_le (T (u,v)-T (b,v)) (T (b,v))
  rw [sub_add_cancel] at hTri
  calc
    _ ≤ (b-u)*M+|T (b,v)| := hTri.trans (add_le_add hInt le_rfl)
    _ ≤ (v-u)*M+|T (b,v)| :=
      add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_right hbv _) hM) le_rfl
    _ = _ := by dsimp only [M]; ring

/-- The K3c vertical integral from the centre keeps the clean incoming
radius bound on a closed segment. -/
theorem r63b4_incomingRadiusSecondTransport {G : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ} {u v d A : ℝ} (hG : UniqueDiffOn ℝ G)
    (hr : ContDiffOn ℝ 3 r G) (huv : u ≤ v) (hv : v < 0)
    (hd1 : d < 1) (hA : 0 ≤ A)
    (hSeg : ∀ t ∈ Icc u v, (u,t) ∈ G)
    (hZero : partialU G (partialU G r) (u,u) = 0)
    (hBound : ∀ t ∈ Ioo u v, |partialV G (partialU G (partialU G r)) (u,t)| ≤
      A*(|u|/|t|)^d) :
    |partialU G (partialU G r) (u,v)| ≤ A*|u|/(1-d) := by
  let T := partialU G (partialU G r)
  let M := fun t : ℝ => A*(|u|/|t|)^d
  have hT : ContDiffOn ℝ 1 T G := contDiffOn_partialU (n := 1)
    (contDiffOn_partialU (n := 2) hr hG) hG
  have hM : ContinuousOn M (Icc u v) := by
    apply ContinuousOn.const_mul
    exact (continuousOn_const.div continuous_abs.continuousOn
      (fun t ht => (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')).rpow_const
        (fun t ht => Or.inl (div_pos
          (abs_pos.mpr (huv.trans_lt hv).ne) (abs_pos.mpr (ht.2.trans_lt hv).ne)).ne')
  have hInt := outgoing_null_majorant huv (hT.continuousOn.comp (by fun_prop) hSeg) hSeg
    (fun t ht => hT.differentiableOn one_ne_zero _ (hSeg t ⟨ht.1.le,ht.2.le⟩))
    hBound (hM.intervalIntegrable_of_Icc (μ := volume) huv)
  change T (u,u) = 0 at hZero
  rw [hZero,sub_zero] at hInt
  have hKernel := outgoing_lapse_kernel_integral (δ := 1) huv hv hd1 hA
    (le_refl (a := (0:ℝ))) (le_refl (a := (0:ℝ)))
  simp only [zero_mul,add_zero] at hKernel
  exact (hInt.trans hKernel).trans_eq (by ring)

end CriticalCollapse.RrChainA
