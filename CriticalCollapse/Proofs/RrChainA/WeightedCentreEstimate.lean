module

public import CriticalCollapse.Proofs.Ria279.WeightedHigherCentre
public import CriticalCollapse.Proofs.Ria279.E6CentreAlgebra

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology DoubleNull Ria279 Rij276

/-- A continuous radius vanishing at the centre and a local
radius-to-the-three-halves bound force a zero derivative within the domain. -/
private theorem centreDerivativeOfRadiusBound {G : Set (ℝ × ℝ)}
    {r g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {C : ℝ}
    (hR : DifferentiableWithinAt ℝ r G p) (hr : r p = 0) (hg : g p = 0)
    (hC : ∀ᶠ q in 𝓝[G] p, 0 ≤ r q ∧ |g q| ≤ C*Real.sqrt (r q)*r q) :
    HasFDerivWithinAt g (0 : (ℝ × ℝ) →L[ℝ] ℝ) G p := by
  have hs : Tendsto (fun q => Real.sqrt (r q)) (𝓝[G] p) (𝓝 0) := by
    simpa only [hr,Real.sqrt_zero] using hR.continuousWithinAt.sqrt.tendsto
  have hlo : (fun q => Real.sqrt (r q)) =o[𝓝[G] p] (fun _ => (1:ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 hs
  have hbig : r =O[𝓝[G] p] (fun q => q-p) := by
    simpa only [hr,sub_zero] using hR.isBigO_sub
  have hprod : (fun q => Real.sqrt (r q)*r q) =o[𝓝[G] p] (fun q => q-p) := by
    simpa only [smul_eq_mul,one_smul] using hlo.smul_isBigO hbig
  have hdom : g =O[𝓝[G] p] (fun q => Real.sqrt (r q)*r q) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hC] with q hq
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg hq.1,mul_assoc] using hq.2
  apply HasFDerivWithinAt.of_isLittleO
  simpa only [hg,sub_zero,zero_apply] using hdom.trans_isLittleO hprod

/-- R63B-4 K5a–K5b at the centre. The physical scalar cubic, quadratic
and linear bounds control the weighted derivatives using only local
bounds on the same closed domain. -/
theorem r63b4_weightedSecondCentre {G : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {A B : ℝ}
    (hG : UniqueDiffOn ℝ G) (hp : p ∈ G) (hr : ContDiffOn ℝ 2 r G) (hf : ContDiffOn ℝ 2 f G)
    (hrp : r p = 0) (hfp : f p = 0) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {T : Set (ℝ × ℝ)} (hT : IsOpen T) (hpT : p ∈ T)
    (hLocal : ∀ q ∈ G ∩ T,
      0 ≤ r q ∧ r q ≤ B ∧ |partialV G r q| ≤ B ∧ |partialV G (partialV G r) q| ≤ B ∧
      |f q| ≤ A*(r q)^3 ∧ |partialV G f q| ≤ A*(r q)^2 ∧
      |partialV G (partialV G f) q| ≤ A*r q) :
    let w := fun q => Real.sqrt (r q)*f q
    partialV G (partialV G w) p = 0 ∧
    partialU G (partialV G (partialV G w)) p = 0 := by
  intro w
  have hR := hr.differentiableOn (by norm_num) p hp
  have hr₁ : ContDiffOn ℝ 1 r G := hr.of_le (by norm_num)
  have hf₁ : ContDiffOn ℝ 1 f G := hf.of_le (by norm_num)
  have hfirstAtZero (q : ℝ × ℝ) (hq : q ∈ G) (hz : r q = 0) (hF : f q = 0) :
      partialV G w q = 0 := by
    rw [show partialV G w q = _ from sqrtProduct_partialV hG hr₁ hf₁ hq (fun _ => hF),
      hz,Real.sqrt_zero]
    simp only [zero_mul,mul_zero,div_zero,add_zero]
  have hFirst0 := hfirstAtZero p hp hrp hfp
  have hFirstBound (x : ℝ × ℝ) (hx : x ∈ T) : ∀ᶠ q in 𝓝[G] x, 0 ≤ r q ∧
      |partialV G w q| ≤ ((A+B*A/2)*B)*Real.sqrt (r q)*r q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hT.mem_nhds hx)] with q hq hqT
    have hqL := hLocal q ⟨hq,hqT⟩
    obtain ⟨hR₀,hRB,hrV,_,hF,hFV,_⟩ := hqL
    have hz : r q = 0 → f q = 0 := by
      intro hzero
      rw [hzero,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] at hF
      exact abs_nonpos_iff.mp hF
    rw [show partialV G w q = _ from sqrtProduct_partialV hG hr₁ hf₁ hq hz]
    constructor
    · exact hR₀
    · have hprod := sqrtProduct_expr_bound (b := partialV G f q) hR₀
        (show 0 ≤ A*(r q)^2 by positivity) hB (by nlinarith only [hF]) hrV
      have hs := mul_le_mul_of_nonneg_left hFV (Real.sqrt_nonneg (r q))
      have hmajor := mul_le_mul_of_nonneg_left hRB
        (show 0 ≤ (A+B*A/2)*Real.sqrt (r q)*r q by positivity)
      nlinarith only [hprod,hs,hmajor]
  have hSecondJet := centreDerivativeOfRadiusBound hR hrp hFirst0 (hFirstBound p hpT)
  have hSecond0 := partialV_eq_of_hasFDerivWithinAt hSecondJet (hG p hp)
  refine ⟨hSecond0,?_⟩
  have hSecondBound : ∀ᶠ q in 𝓝[G] p, 0 ≤ r q ∧
      |partialV G (partialV G w) q| ≤ (A+B*A+B^2*A)*Real.sqrt (r q)*r q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hT.mem_nhds hpT)] with q hq hqT
    have hqL := hLocal q ⟨hq,hqT⟩
    obtain ⟨hr₀,hrB,hrV,hrVV,hF,hFV,hFVV⟩ := hqL
    refine ⟨hr₀,?_⟩
    by_cases hq0 : r q = 0
    · have hQF : f q = 0 := by
        rw [hq0,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero] at hF
        exact abs_nonpos_iff.mp hF
      have hqFirst := hfirstAtZero q hq hq0 hQF
      have hqR := hr.differentiableOn (by norm_num) q hq
      have hqSecond : partialV G (partialV G w) q = 0 :=
        partialV_eq_of_hasFDerivWithinAt
          (centreDerivativeOfRadiusBound hqR hq0 hqFirst (hFirstBound q hqT)) (hG q hq)
      simp [hqSecond,hq0]
    · have hRpos := lt_of_le_of_ne hr₀ (Ne.symm hq0)
      rw [show partialV G (partialV G w) q = _ from sqrtProduct_secondV hG hr hf hq hRpos]
      let S := Real.sqrt (r q)
      have hSS : S^2 = r q := Real.sq_sqrt hr₀
      have hS₃ : S^3 = S*r q := by rw [pow_succ',hSS]
      have hS₄ : S^4 = (r q)^2 := by rw [show S^4 = (S^2)^2 by ring,hSS]
      have hS₆ : S^6 = (r q)^3 := by rw [show S^6 = (S^2)^3 by ring,hSS]
      have hBound := c2phiMain_secondWeighted_bound (S := S) (Real.sqrt_pos.mpr hRpos) hA hB
        (by simpa only [hSS] using hrB) (by simpa only [hS₆] using hF)
        (by simpa only [hS₄] using hFV) (by simpa only [hSS] using hFVV) hrV hrVV
      simpa only [hS₃,mul_assoc,S] using hBound
  have hThird := centreDerivativeOfRadiusBound hR hrp hSecond0 hSecondBound
  exact partialU_eq_of_hasFDerivWithinAt hThird (hG p hp)

end CriticalCollapse.RrChainA
