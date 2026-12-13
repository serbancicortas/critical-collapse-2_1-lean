module

public import CriticalCollapse.Proofs.RiEps.ConeAnomaly
public import CriticalCollapse.Proofs.NCData.Regions

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter Topology

/-- Graph node RIE-A3 (RIEPS-CLOSE §3.3, RR-P4(iv)): the actual epsilon
boundary segment lies in the original background Region I for sufficiently
small epsilon. The threshold precedes the cone and the boundary point. -/
theorem epsilonBoundary_mem_background {c Lambda : ℝ} (hc : c ≠ 0) (hLambda : Lambda < 0) :
    ∃ e > 0, ∀ eps ∈ Ioo (0 : ℝ) e, ∀ uIn v : ℝ,
      (Elem.uEps eps,v) ∈ NCData.regionIEps uIn (Elem.uEps eps) c Lambda eps →
      (Elem.uEps eps,v) ∈ regionI c Lambda uIn := by
  let K : ℝ := (4 : ℝ)^(zC c) * |Lambda|^(1/c^2)
  let F : ℝ → ℝ := fun eps => NCData.curveCoeffEps c Lambda eps * (2 : ℝ)^((2-eps)*c^2)
  have hc2 : c^2 ≠ 0 := pow_ne_zero 2 hc
  have hLp : 0 < |Lambda| := abs_pos.mpr hLambda.ne
  have hK : 0 < K := by dsimp [K]; positivity
  have hcont : ContinuousAt F 0 := by
    dsimp [F, NCData.curveCoeffEps, NCData.zEps, NCData.cEps]
    fun_prop (disch := norm_num [hc, hc2, hLp.ne'])
  have hF0 : K < F 0 := by
    have hh : 1 < (2 : ℝ)^(2*c^2) := Real.one_lt_rpow (by norm_num) (by positivity)
    have hh' := mul_lt_mul_of_pos_left hh hK
    simpa [F, K, NCData.curveCoeffEps, NCData.zEps, NCData.cEps, zC] using hh'
  have hev : ∀ᶠ eps : ℝ in 𝓝 0, K < F eps := hcont.eventually (Ioi_mem_nhds hF0)
  obtain ⟨e, he, heall⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (1/2) e, lt_min (by norm_num) he, ?_⟩
  intro eps heps uIn v hv
  have he1 : eps < 1/2 := heps.2.trans_le (min_le_left _ _)
  have hee : eps < e := heps.2.trans_le (min_le_right _ _)
  have hFe : K < F eps := heall (by simpa [Real.dist_eq, abs_of_pos heps.1] using hee)
  have hce : NCData.cEps c eps ≠ 0 := mul_ne_zero (by linarith) hc
  have hratio : NCData.alphaEps c eps / (NCData.cEps c eps)^2 = (NCData.cEps c eps)^2+1 := by
    unfold NCData.alphaEps
    field_simp
  have hratio0 : alphaC c / c^2 = c^2+1 := by
    unfold alphaC
    field_simp
  have hshift : (NCData.cEps c eps)^2+2 = (c^2+2) + (-eps*(2-eps)*c^2) := by
    unfold NCData.cEps
    ring
  have hcut : |Elem.uEps eps|^(-eps*(2-eps)*c^2) = (2 : ℝ)^((2-eps)*c^2) := by
    rw [Elem.bn01_abs_rpow]
    congr 1
    field_simp [ne_of_gt heps.1]
  have hcur : NCData.vCurveEps c Lambda eps (Elem.uEps eps) =
      -(F eps * |Elem.uEps eps|^(c^2+2)) := by
    unfold NCData.vCurveEps
    rw [hratio, show 1+((NCData.cEps c eps)^2+1) = (NCData.cEps c eps)^2+2 by ring,
      hshift, Real.rpow_add (abs_pos.mpr (Elem.uEps_neg heps.1).ne), hcut]
    dsimp [F, NCData.curveCoeffEps]
    ring
  have hcurve : NCData.vCurveEps c Lambda eps (Elem.uEps eps) ≤
      -(K * |Elem.uEps eps|^(c^2+2)) := by
    rw [hcur]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hFe.le (Real.rpow_nonneg (abs_nonneg _) _))
  refine ⟨hv.1, Elem.uEps_neg heps.1, hv.2.2.1, ?_⟩
  have hh := hv.2.2.2.trans hcurve
  simpa only [K, hratio0, show 1+(c^2+1) = c^2+2 by ring] using hh

/-- Graph node RIE-A3 (RIEPS-CLOSE L106–117): sharp and crude anomaly
bounds on C_epsilon^+ intersect the actual epsilon Region I. The inherited
RR-P4 smallness cap is proved here, the literal epsilon_F cap is retained,
and every constant precedes the initial cone, epsilon and solution fields. -/
theorem rieA3_onRegionIEps (n : ℕ) (hn : 4 ≤ n) (Lambda : ℝ) (hLambda : Lambda < 0) :
    ∃ epsRR > 0, ∃ UF ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn < (0 : ℝ),
      ∀ O r phi : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Lambda (regionI c Lambda uIn) O r phi) →
      HasCenterData (regionI c Lambda uIn) (phiCenterLog c) O r phi →
      (∀ p ∈ regionI c Lambda uIn, 0 < partialV (regionI c Lambda uIn) r p) →
      ∀ eps ∈ Ioc (0 : ℝ) (min epsRR (1 / (1 + Real.logb 2 (1 / UF)))),
      ∀ v, (Elem.uEps eps,v) ∈ NCData.regionIEps uIn (Elem.uEps eps) c Lambda eps →
      let D := regionI c Lambda uIn
      eps*(2-eps)*|partialV D (partialV D (partialV D (fun p => Real.log (partialV D r p)))) (Elem.uEps eps,v)| ≤
        C*eps*|Elem.uEps eps|^(c^2+2)*|v|^(-c^2-3) ∧
      eps*(2-eps)*|partialV D (partialV D (partialV D (fun p => Real.log (partialV D r p)))) (Elem.uEps eps,v)| ≤
        C*eps*|v|^(-3 : ℝ) := by
  let q : ℝ := (2*(n:ℝ)-1)/(2*n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by
    dsimp [q]
    apply div_pos (by linarith) (by positivity)
  let c0 := Real.sqrt q
  have hs : c0^2 = q := Real.sq_sqrt hq.le
  have hc0 : c0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  obtain ⟨ep, hep, Hp⟩ := epsilonBoundary_mem_background hc0 hLambda
  obtain ⟨em, hem, Hm⟩ := epsilonBoundary_mem_background (neg_ne_zero.mpr hc0) hLambda
  obtain ⟨UF, hUF, C, hC, H⟩ := rieA3_onCEps n hn Lambda hLambda
  refine ⟨min 1 (min (ep/2) (em/2)), lt_min (by norm_num) (lt_min (by linarith) (by linarith)), UF, hUF, C, hC, ?_⟩
  intro c hc uIn huIn O r phi hsol hdata hpos eps heps v hv
  have he1 : eps ≤ 1 := heps.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hep' : eps < ep := by
    have hh : eps ≤ ep/2 := heps.2.trans ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hem' : eps < em := by
    have hh : eps ≤ em/2 := heps.2.trans ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hb : (Elem.uEps eps,v) ∈ regionI c Lambda uIn := by
    have hcc : c = c0 ∨ c = -c0 := by
      change c^2 = q at hc
      have hf : (c-c0)*(c+c0) = 0 := by nlinarith
      rcases mul_eq_zero.mp hf with h | h
      · left; linarith
      · right; linarith
    rcases hcc with h | h
    · subst c; exact Hp eps ⟨heps.1, hep'⟩ uIn v hv
    · subst c; exact Hm eps ⟨heps.1, hem'⟩ uIn v hv
  exact H c hc uIn huIn O r phi hsol hdata hpos eps
    ⟨heps.1, le_min he1 (heps.2.trans (min_le_right _ _))⟩ v hb

end CriticalCollapse.RiEps
