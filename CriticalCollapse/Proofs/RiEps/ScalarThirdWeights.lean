module

public import CriticalCollapse.Proofs.RiEps.ScalarThirdTransport

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.4, U4): all six products
in the differentiated scalar source have the U^-3 X^(3/2) weight.
Here W=X^(1/2), R is the radius coefficient and A=X^(c²).
The two scale absorptions are exactly (S) and (S-double-prime). -/
theorem scalarWave_third_source_bound
    {B U W R A q ruu ruv ruuv ruvv rvv pu pv puv pvv puvv puu : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 1 ≤ W)
    (hR : R*U ≤ B) (hA : A*U^2 ≤ B*W)
    (hq : |q| ≤ B) (hruu : |ruu| ≤ B*U) (hruv : |ruv| ≤ B*R)
    (hruuv : |ruuv| ≤ B*A) (hruvv : |ruvv| ≤ B*A*W^2)
    (hrvv : |rvv| ≤ B/U*W^2)
    (hpu : |pu| ≤ B/U) (hpv : |pv| ≤ B/U*W)
    (hpuv : |puv| ≤ B/U^2*W) (hpvv : |pvv| ≤ B/U^2*W^3)
    (hpuvv : |puvv| ≤ B/U^3*W^3) (hpuu : |puu| ≤ B/U^2*W) :
    |-4*ruv*puv-3*q*puvv-ruuv*pv-ruu*pvv-ruvv*pu-rvv*puu| ≤
      (5*B^2+6*B^3)/U^3*W^3 := by
  have hW0 : 0 ≤ W := le_trans (by norm_num) hW
  have hW2 : W ≤ W^2 := by nlinarith only [mul_nonneg hW0 (sub_nonneg.mpr hW)]
  have hW3 : W^2 ≤ W^3 := by
    nlinarith only [mul_nonneg (sq_nonneg W) (sub_nonneg.mpr hW)]
  have hR' : R ≤ B/U := (le_div_iff₀ hU).2 hR
  have hA' : A ≤ B*W/U^2 := (le_div_iff₀ (sq_pos_of_pos hU)).2 hA
  have hruv' := hruv.trans (mul_le_mul_of_nonneg_left hR' hB)
  have hruuv' := hruuv.trans (mul_le_mul_of_nonneg_left hA' hB)
  have hruvv' : |ruvv| ≤ B*(B*W/U^2)*W^2 :=
    hruvv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA' hB) (sq_nonneg W))
  have hUinv : U ≤ 1/U := by
    apply (le_div_iff₀ hU).2
    nlinarith only [sq_nonneg U,mul_nonneg (sub_nonneg.mpr hU1) (by positivity : 0 ≤ 1+U)]
  have hruu' : |ruu| ≤ B/U := by
    simpa only [mul_one_div] using hruu.trans (mul_le_mul_of_nonneg_left hUinv hB)
  calc
    _ ≤ 4*|ruv| *|puv|+3*|q| *|puvv|+|ruuv| *|pv|+
        |ruu| *|pvv|+|ruvv| *|pu|+|rvv| *|puu| := by
      have h1 := abs_sub (-4*ruv*puv) (3*q*puvv)
      have h2 := abs_sub (-4*ruv*puv-3*q*puvv) (ruuv*pv)
      have h3 := abs_sub (-4*ruv*puv-3*q*puvv-ruuv*pv) (ruu*pvv)
      have h4 := abs_sub (-4*ruv*puv-3*q*puvv-ruuv*pv-ruu*pvv) (ruvv*pu)
      have h5 := abs_sub (-4*ruv*puv-3*q*puvv-ruuv*pv-ruu*pvv-ruvv*pu) (rvv*puu)
      simp only [abs_mul,abs_neg,show |(4:ℝ)| = 4 by norm_num,
        show |(3:ℝ)| = 3 by norm_num] at h1 h2 h3 h4 h5
      linarith only [h1,h2,h3,h4,h5]
    _ ≤ 4*(B*(B/U))*(B/U^2*W)+3*B*(B/U^3*W^3)+
        (B*(B*W/U^2))*(B/U*W)+(B/U)*(B/U^2*W^3)+
        (B*(B*W/U^2)*W^2)*(B/U)+(B/U*W^2)*(B/U^2*W) := by gcongr
    _ = 4*B^3/U^3*W+3*B^2/U^3*W^3+B^3/U^3*W^2+
        B^2/U^3*W^3+B^3/U^3*W^3+B^2/U^3*W^3 := by ring
    _ ≤ 4*B^3/U^3*W^3+3*B^2/U^3*W^3+B^3/U^3*W^3+
        B^2/U^3*W^3+B^3/U^3*W^3+B^2/U^3*W^3 := by gcongr; linarith only [hW2,hW3]
    _ = _ := by ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.4, U4): finite-C3 scalar
transport and the primitive product estimates give the explicit mixed
third-derivative weight. The positive coefficient is fixed before the
domain, fields, cone segment and its two scales. Source instantiation
and the seam/centre assembly remain separate obligations. -/
theorem scalarWave_secondU_firstV_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → D ⊆ closure (interior D) →
      ContDiffOn ℝ 3 r D → ContDiffOn ℝ 3 phi D →
      (∀ q ∈ D, 2*r q*partialU D (partialV D phi) q+
        partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0) →
      ∀ {u v U X : ℝ}, u < v → 0 < U → U ≤ 1 → 1 ≤ X →
      (∀ t ∈ Icc u v, (u,t) ∈ D) → r (u,u) = 0 →
      (∀ t ∈ Icc u v,
        1/4 ≤ partialV D r (u,t) ∧
        |partialU D r (u,t)| ≤ B ∧
        |partialU D (partialU D r) (u,t)| ≤ B*U ∧
        ∃ R A : ℝ, R*U ≤ B ∧ A*U^2 ≤ B*X^(1/2 : ℝ) ∧
          |partialU D (partialV D r) (u,t)| ≤ B*R ∧
          |partialU D (partialU D (partialV D r)) (u,t)| ≤ B*A ∧
          |partialU D (partialV D (partialV D r)) (u,t)| ≤ B*A*X ∧
          |partialV D (partialV D r) (u,t)| ≤ B/U*X ∧
          |partialU D phi (u,t)| ≤ B/U ∧
          |partialV D phi (u,t)| ≤ B/U*X^(1/2 : ℝ) ∧
          |partialU D (partialV D phi) (u,t)| ≤ B/U^2*X^(1/2 : ℝ) ∧
          |partialV D (partialV D phi) (u,t)| ≤ B/U^2*X^(3/2 : ℝ) ∧
          |partialU D (partialV D (partialV D phi)) (u,t)| ≤ B/U^3*X^(3/2 : ℝ) ∧
          |partialU D (partialU D phi) (u,t)| ≤ B/U^2*X^(1/2 : ℝ)) →
      |partialU D (partialU D (partialV D phi)) (u,v)| ≤ C/U^3*X^(3/2 : ℝ) := by
  let K := 5*B^2+6*B^3
  let C := 1+(4/3 : ℝ)*K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D r phi hD hclosure hr hf heq u v U X huv hU hU1 hX hsegment hr0 hrows
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have hW : 1 ≤ X^(1/2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hW2 : (X^(1/2 : ℝ))^2 = X := by
    rw [← Real.rpow_mul_natCast hX0]
    norm_num
  have hW3 : (X^(1/2 : ℝ))^3 = X^(3/2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hX0]
    norm_num
  have hsource (t : ℝ) (ht : t ∈ Icc u v) :
      |-4*partialU D (partialV D r) (u,t)*partialU D (partialV D phi) (u,t)-
        3*partialU D r (u,t)*partialU D (partialV D (partialV D phi)) (u,t)-
        partialU D (partialU D (partialV D r)) (u,t)*partialV D phi (u,t)-
        partialU D (partialU D r) (u,t)*partialV D (partialV D phi) (u,t)-
        partialU D (partialV D (partialV D r)) (u,t)*partialU D phi (u,t)-
        partialV D (partialV D r) (u,t)*partialU D (partialU D phi) (u,t)| ≤
        K/U^3*X^(3/2 : ℝ) := by
    obtain ⟨_,hq,hruu,R,A,hR,hA,hruv,hruuv,hruvv,hrvv,hpu,hpv,hpuv,hpvv,hpuvv,hpuu⟩ := hrows t ht
    have H := scalarWave_third_source_bound hB hU hU1 hW hR hA
      hq hruu hruv hruuv (by simpa only [hW2] using hruvv)
      (by simpa only [hW2] using hrvv) hpu hpv hpuv
      (by simpa only [hW3] using hpvv) (by simpa only [hW3] using hpuvv) hpuu
    simpa only [hW3] using H
  have H := scalarWave_secondU_firstV_transport hD hclosure hr hf heq huv
    hsegment hr0 (fun t ht => (hrows t ht).1) hsource
  calc
    _ ≤ (4/3 : ℝ)*(K/U^3*X^(3/2 : ℝ)) := H
    _ = ((4/3 : ℝ)*K)/U^3*X^(3/2 : ℝ) := by ring
    _ ≤ C/U^3*X^(3/2 : ℝ) := by
      gcongr
      dsimp only [C]
      linarith only []

end CriticalCollapse.RiEps
