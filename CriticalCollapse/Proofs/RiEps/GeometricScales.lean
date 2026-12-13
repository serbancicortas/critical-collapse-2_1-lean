module

public import CriticalCollapse.Proofs.RiEps.ScaleWeights
public import CriticalCollapse.Proofs.RiEps.EpsilonGeometry
public import CriticalCollapse.Proofs.RiEps.Gamma

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull Ri211

/-- Graph nodes RIE-BC3/RIE-HU/RIE-BCU/RIE-DU (RIEOPEN-CLOSE
§§1.2, 4.3, geometric scale absorptions): all radius/product and
logarithmic gains follow from the separating curve. The constant is
fixed before the cone, point and radius; no scale estimate is assumed. -/
theorem regionK_uniform_productScales (s K : ℝ)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hgap : 0 < 2-s*(s+1)) (hK : 0 < K) :
    ∃ B > 0, ∀ {uIn : ℝ} {p : ℝ × ℝ}, p ∈ regionK s K uIn → |p.1| ≤ 1 →
      ∀ {r : ℝ}, 0 ≤ r → r ≤ |p.1| →
      let U := |p.1|
      let V := |p.2|
      let X := |p.1/p.2|
      U^2*X^s ≤ B ∧ U*V*X^s ≤ B ∧ r^2*X^s ≤ B ∧ r*U*X^s ≤ B ∧
      r*U*X^s*(1+Real.log X) ≤ B := by
  let t := min (1/4 : ℝ) ((2-s*(s+1))/8)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht4 : t ≤ 1/4 := min_le_left _ _
  have ht1 : t ≤ 1 := ht4.trans (by norm_num)
  have hmargin : 0 ≤ 2-s*(s+1)-4*t := by
    have hh : t ≤ (2-s*(s+1))/8 := min_le_right _ _
    linarith only [hh,hgap]
  let B := 1+K^(-s)+t⁻¹*K^(-(s+t))
  have hB : 0 < B := by dsimp [B]; positivity
  have hB0 : K^(-s) ≤ B := by
    dsimp [B]
    linarith only [show 0 ≤ t⁻¹*K^(-(s+t)) by positivity]
  have hBlog : t⁻¹*K^(-(s+t)) ≤ B := by
    dsimp [B]
    linarith only [Real.rpow_nonneg hK.le (-s)]
  refine ⟨B,hB,?_⟩
  intro uIn p hp hU1 r hr hrU U V X
  have hU : 0 < U := abs_pos.mpr hp.2.1.ne
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (neg_neg_of_pos (by
    exact mul_pos hK (Real.rpow_pos_of_pos hU _)))
  have hV : 0 < V := abs_pos.mpr hv.ne
  have hVU : V ≤ U := by
    dsimp only [U,V]
    rw [abs_of_neg hp.2.1,abs_of_neg hv]
    exact neg_le_neg hp.2.2.1
  have hX : 1 ≤ X := by
    dsimp only [X]
    rw [abs_div]
    exact (one_le_div hV).2 hVU
  have hw : 0 ≤ X^s := Real.rpow_nonneg (by dsimp [X]; positivity) s
  have hscale0 : U^2*X^s ≤ K^(-s) := by
    simpa only [add_zero,zero_mul,sub_zero] using
      (regionK_radiusScale hs hs1 (theta := 0) le_rfl (by norm_num)
        (by simpa only [mul_zero,sub_zero] using hgap.le) hK hp hU1 hU.le le_rfl)
  have hscalet : U^2*X^(s+t) ≤ K^(-(s+t)) :=
    regionK_radiusScale hs hs1 ht.le ht4 hmargin hK hp hU1 hU.le le_rfl
  have hlog : 1+Real.log X ≤ t⁻¹*X^t := one_add_log_le_rpow hX ht ht1
  have hlog0 : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hU2 : U^2*X^s ≤ B := hscale0.trans hB0
  refine ⟨hU2,?_,?_,?_,?_⟩
  · calc
      _ ≤ U*U*X^s := by gcongr
      _ = U^2*X^s := by ring
      _ ≤ B := hU2
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrU 2) hw).trans hU2
  · calc
      _ ≤ U*U*X^s := by gcongr
      _ = U^2*X^s := by ring
      _ ≤ B := hU2
  · calc
      _ ≤ U*U*X^s*(t⁻¹*X^t) := by gcongr
      _ = t⁻¹*(U^2*X^(s+t)) := by rw [Real.rpow_add (by dsimp [X]; positivity)]; ring
      _ ≤ t⁻¹*K^(-(s+t)) := by gcongr
      _ ≤ B := hBlog

/-- Graph nodes RIE-HU/RIE-DU (RIEOPEN-CLOSE §1.2): the actual
epsilon region lies above any positive uniform lower coefficient for
its separating curve. This is intrinsic and needs no background
solution or enlarged-background threshold. -/
theorem epsilonRegion_mem_lowerCurve
    {c Lambda eps uIn uE s K : ℝ}
    (hK : 0 < K) (hcoef : K ≤ NCData.curveCoeffEps c Lambda eps)
    (hce : NCData.cEps c eps ≠ 0) (hce2 : (NCData.cEps c eps)^2 ≤ s)
    (huE : uE < 0) {p : ℝ × ℝ}
    (hp : p ∈ NCData.regionIEps uIn uE c Lambda eps) (hU1 : |p.1| ≤ 1) :
    p ∈ regionK s K uIn := by
  have hu : p.1 < 0 := hp.2.1.trans_lt huE
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hratio : NCData.alphaEps c eps/(NCData.cEps c eps)^2 =
      (NCData.cEps c eps)^2+1 := by
    unfold NCData.alphaEps
    field_simp
  have hcurve : NCData.vCurveEps c Lambda eps p.1 =
      -(NCData.curveCoeffEps c Lambda eps*|p.1|^((NCData.cEps c eps)^2+2)) := by
    unfold NCData.vCurveEps NCData.curveCoeffEps
    rw [hratio,show 1+((NCData.cEps c eps)^2+1) = (NCData.cEps c eps)^2+2 by ring]
    ring
  have hpow : |p.1|^(s+2) ≤ |p.1|^((NCData.cEps c eps)^2+2) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [hce2])
  refine ⟨hp.1,hu,hp.2.2.1,?_⟩
  have H := mul_le_mul hcoef hpow (Real.rpow_nonneg hU.le _)
    (hK.trans_le hcoef).le
  have hh := hp.2.2.2
  rw [hcurve] at hh
  linarith only [H,hh]

/-- Graph nodes RIE-HU/RIE-BCU/RIE-DU (RIEOPEN-CLOSE §§1.2,
4.3): one n/|Lambda|-scoped constant supplies all five scale gains
on the actual epsilon region. It precedes c (either sign), the cone,
epsilon, point and radius. Compact-parameter uniformity supplies the
curve coefficient, so no background comparison or scale binder enters. -/
theorem epsilonRegion_uniform_productScales {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ B > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ≥ (-1:ℝ), ∀ eps ∈ Ioc (0:ℝ) (1/16),
      ∀ p ∈ NCData.regionIEps uIn (Elem.uEps eps) c Lambda eps,
      ∀ r : ℝ, 0 ≤ r → r ≤ |p.1| →
      let U := |p.1|
      let V := |p.2|
      let X := |p.1/p.2|
      U^2*X^(c^2) ≤ B ∧ U*V*X^(c^2) ≤ B ∧ r^2*X^(c^2) ≤ B ∧
      r*U*X^(c^2) ≤ B ∧ r*U*X^(c^2)*(1+Real.log X) ≤ B := by
  let s : ℝ := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith only [hn4]
  have hs0 : 0 < s := div_pos (by linarith only [hn4]) (by positivity)
  have hs1 : s < 1 := (div_lt_one (by positivity)).2 (by linarith only [])
  have hgap : 0 < 2-s*(s+1) := by
    have H := mul_pos (sub_pos.mpr hs1) (by linarith only [hs0] : 0 < s+2)
    nlinarith only [H]
  obtain ⟨K,hK,Khi,_hKhi,Hcoef⟩ := epsilonCurveCoefficient_bounds hn hLambda
  obtain ⟨B,hB,H⟩ := regionK_uniform_productScales s K hs0.le hs1.le hgap hK
  refine ⟨B,hB,?_⟩
  intro c hc uIn huIn eps heps p hp r hr hrU U V X
  have huE : Elem.uEps eps < 0 := Elem.uEps_neg heps.1
  have hu : p.1 < 0 := hp.2.1.trans_lt huE
  have hU1 : |p.1| ≤ 1 := by rw [abs_of_neg hu]; linarith only [hp.1,huIn]
  have hc0 : c ≠ 0 := by intro hz; rw [hz] at hc; norm_num at hc; linarith only [hc,hs0]
  have he1 : eps ≤ 1 := heps.2.trans (by norm_num)
  have hce : NCData.cEps c eps ≠ 0 := mul_ne_zero (by linarith only [heps.2]) hc0
  have hce2 : (NCData.cEps c eps)^2 ≤ s := by
    unfold NCData.cEps
    rw [mul_pow,hc]
    have he : (1-eps)^2 ≤ 1 := by nlinarith only [heps.1,he1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he hs0.le
  have hpK := epsilonRegion_mem_lowerCurve hK (Hcoef c eps hc heps.1.le heps.2).1
    hce hce2 huE hp hU1
  simpa only [hc] using H hpK hU1 hr hrU

end CriticalCollapse.RiEps
