module

public import CriticalCollapse.Proofs.RiEps.AnomalyLocal
public import CriticalCollapse.Proofs.RiEps.EpsilonAnomaly

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull Ri211 Riabc272

/-- Graph node RIE-A3 (RIEPS-CLOSE L106–117): the sharp and crude
anomaly bounds on the actual epsilon boundary from the registered background
radius estimates. B is their fixed source constant, chosen from n and |Lambda|
before c, the cone, epsilon, and the radius. Regularity is classical on the
background domain; positivity is required only at the evaluation point.
The literal epsilon_F cap has its closed upper endpoint. -/
theorem rieA3_backgroundEstimates (n : ℕ) (hn : 4 ≤ n)
    (Lambda : ℝ) (hLambda : Lambda < 0) (B : ℝ) (hB : 0 ≤ B) :
    ∃ epsRR > 0, ∃ UF ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn < (0 : ℝ), ∀ r : ℝ × ℝ → ℝ,
      let D := regionI c Lambda uIn
      UniqueDiffOn ℝ D → ContDiffOn ℝ 4 r D →
      ∀ eps ∈ Ioc (0 : ℝ) (min epsRR (1/(1+Real.logb 2 (1/UF)))),
      ∀ v, (Elem.uEps eps,v) ∈ NCData.regionIEps uIn (Elem.uEps eps) c Lambda eps →
      r (Elem.uEps eps,v) ≤ |Elem.uEps eps| →
      1/4 ≤ partialV D r (Elem.uEps eps,v) →
      |partialV D (partialV D r) (Elem.uEps eps,v)| ≤
        B*r (Elem.uEps eps,v)*|Elem.uEps eps/v|^(c^2+1) →
      |partialV D (partialV D (partialV D r)) (Elem.uEps eps,v)| ≤
        B*|Elem.uEps eps|^(c^2+2)*|v|^(-c^2-2) →
      |partialV D (partialV D (partialV D (partialV D r))) (Elem.uEps eps,v)| ≤
        B*|Elem.uEps eps|^(c^2+2)*|v|^(-c^2-3) →
      eps*(2-eps)*|partialV D (partialV D (partialV D (fun q => Real.log (partialV D r q)))) (Elem.uEps eps,v)| ≤
        C*eps*|Elem.uEps eps|^(c^2+2)*|v|^(-c^2-3) ∧
      eps*(2-eps)*|partialV D (partialV D (partialV D (fun q => Real.log (partialV D r q)))) (Elem.uEps eps,v)| ≤
        C*eps*|v|^(-3 : ℝ) := by
  let d : ℝ := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : 0 < d := by dsimp [d]; exact div_pos (by linarith) (by positivity)
  have hd1 : d < 1 := by dsimp [d]; apply (div_lt_one (by positivity)).2; linarith
  let c0 := Real.sqrt d
  have hc0sq : c0^2 = d := Real.sq_sqrt hd0.le
  have hc0 : c0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd0)
  obtain ⟨ep,hep,Hp⟩ := epsilonBoundary_mem_background hc0 hLambda
  obtain ⟨em,hem,Hm⟩ := epsilonBoundary_mem_background (neg_ne_zero.mpr hc0) hLambda
  have hLambdaAbs : 0 < |Lambda| := abs_pos.mpr hLambda.ne
  let K : ℝ := (4 : ℝ)^(-2-1/(2*d))*|Lambda|^(1/d)
  have hK : 0 < K := by dsimp [K]; positivity
  let M : ℝ := K^(-d)
  have hM : 0 ≤ M := Real.rpow_nonneg hK.le _
  obtain ⟨C,hC,HC⟩ := rieA3_local_radiusBounds hB hM
  refine ⟨min 1 (min (ep/2) (em/2)), lt_min (by norm_num) (lt_min (by linarith) (by linarith)),
    1/2, ⟨by norm_num,by norm_num⟩, C,hC,?_⟩
  intro c hc uIn _huIn r D hD hr eps heps v hv hrU hp h2 h3 h4
  have he0 : 0 < eps := heps.1
  have he1 : eps ≤ 1 := heps.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hep' : eps < ep := by
    have hh : eps ≤ ep/2 := heps.2.trans ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [hh,hep]
  have hem' : eps < em := by
    have hh : eps ≤ em/2 := heps.2.trans ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [hh,hem]
  have hcc : c = c0 ∨ c = -c0 := by
    change c^2 = d at hc
    have hf : (c-c0)*(c+c0) = 0 := by nlinarith only [hc,hc0sq]
    rcases mul_eq_zero.mp hf with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  have hb : (Elem.uEps eps,v) ∈ D := by
    rcases hcc with hh | hh
    · subst c; exact Hp eps ⟨he0,hep'⟩ uIn v hv
    · subst c; exact Hm eps ⟨he0,hem'⟩ uIn v hv
  have hc2 : c^2 = d := hc
  have heD : D = regionK d K uIn := by
    dsimp only [D]
    rw [Ria279.regionI_eq_regionK (by rw [hc2]; exact hd0)]
    simp only [hc2,zC,K]
  have hbK : (Elem.uEps eps,v) ∈ regionK d K uIn := by rwa [← heD]
  have hu : 0 < |Elem.uEps eps| := abs_pos.mpr (Elem.uEps_neg he0).ne
  have hv0 : v < 0 := hbK.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hu _)))
  have hV : 0 < |v| := abs_pos.mpr hv0.ne
  have hU1 : |Elem.uEps eps| ≤ 1 := by
    rw [Elem.abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (one_div_nonneg.mpr he0.le))
  have hexp : 0 ≤ 2-d*(d+1) := by nlinarith only [hd0,hd1]
  let A : ℝ := |Elem.uEps eps|^(c^2+2)*|v|^(-c^2)
  obtain ⟨hAeq,hX,hJets⟩ := anomalyWeight_identities (s := c^2) hu hV
  have hJ2 := hJets 2
  have hJ3 := hJets 3
  norm_num only [Nat.cast_ofNat] at hJ2 hJ3
  have hAM : A ≤ M := by
    dsimp [A,M]
    rw [hAeq,hc2]
    have hw := riaEs_region_weight hd0.le hK hbK
    exact hw.trans (by
      dsimp [epsilonK]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hu.le hU1 hexp) (Real.rpow_nonneg hK.le (-d)))
  have h2' : |partialV D (partialV D r) (Elem.uEps eps,v)| ≤ B*A/|v| := by
    calc
      _ ≤ B*r (Elem.uEps eps,v)*|Elem.uEps eps/v|^(c^2+1) := h2
      _ ≤ B*|Elem.uEps eps| *(|Elem.uEps eps|/|v|)^(c^2+1) := by rw [abs_div]; gcongr
      _ = B*A/|v| := by dsimp [A]; rw [mul_assoc,hX]; ring
  have h3' : |partialV D (partialV D (partialV D r)) (Elem.uEps eps,v)| ≤ B*A/|v|^2 := by
    calc
      _ ≤ B*|Elem.uEps eps|^(c^2+2)*|v|^(-c^2-2) := h3
      _ = B*A/|v|^2 := by dsimp [A]; rw [mul_assoc,hJ2]; ring
  have h4' : |partialV D (partialV D (partialV D (partialV D r))) (Elem.uEps eps,v)| ≤ B*A/|v|^3 := by
    calc
      _ ≤ B*|Elem.uEps eps|^(c^2+2)*|v|^(-c^2-3) := h4
      _ = B*A/|v|^3 := by dsimp [A]; rw [mul_assoc,hJ3]; ring
  have hall := HC D hD r hr (Elem.uEps eps,v) hb A |v| eps (by dsimp [A]; positivity)
    hAM hV ⟨he0.le,he1⟩ hp h2' h3' h4'
  constructor
  · calc
      _ ≤ C*eps*A/|v|^3 := hall.1
      _ = C*eps*|Elem.uEps eps|^(c^2+2)*|v|^(-c^2-3) := by
        dsimp [A]
        rw [mul_assoc (C*eps),hJ3]
        ring
  · calc
      _ ≤ C*eps/|v|^3 := hall.2
      _ = C*eps*|v|^(-3 : ℝ) := by rw [Real.rpow_neg (abs_nonneg _) (3 : ℝ),Real.rpow_ofNat]; ring

end CriticalCollapse.RiEps
