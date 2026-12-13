module

public import CriticalCollapse.Proofs.RiEps.AnomalyRegistered
public import CriticalCollapse.Proofs.NcAsym.Core
public import CriticalCollapse.Proofs.RiEps.EpsilonAnomaly

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter Topology

/-- Graph node RIE-A3: the sharp and crude
anomaly bounds on the actual selected cone u=u_eps. The literal epsilon_F cutoff
and constant depend only on n and |Lambda| and precede even the background
initial time. Tail restriction discharges fourth-radius smallness at u_eps;
the background's own initial time need not satisfy that extra cutoff.
Both signs of c are covered with a common maximum constant.
The source solution and centre data supply every numerical radius bound;
only finite C4 radius typing is retained on the original domain. Membership is stated in the background Region I, exactly where
the node consumes its background estimates. -/
theorem rieA3_registered_onCEps (n : ℕ) (hn : 4 ≤ n) (Lambda : ℝ) (hLambda : Lambda < 0) :
    ∃ UF ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn < (0 : ℝ),
      ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Lambda (regionI c Lambda uIn) O r phi →
      HasCenterData (regionI c Lambda uIn) (phiCenterLog c) O r phi →
      ContDiffOn ℝ 4 r (regionI c Lambda uIn) →
      ∀ eps ∈ Ioc (0 : ℝ) (min 1 (1 / (1 + Real.logb 2 (1 / UF)))), ∀ v, (Elem.uEps eps,v) ∈ regionI c Lambda uIn →
      let D := regionI c Lambda uIn
      eps*(2-eps)*|partialV D (partialV D (partialV D (fun p => Real.log (partialV D r p)))) (Elem.uEps eps,v)| ≤
        C*eps*|Elem.uEps eps|^(c^2+2)*|v|^(-c^2-3) ∧
      eps*(2-eps)*|partialV D (partialV D (partialV D (fun p => Real.log (partialV D r p)))) (Elem.uEps eps,v)| ≤
        C*eps*|v|^(-3 : ℝ) := by
  let q : ℝ := (2*(n:ℝ)-1)/(2*n)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 3/4 ≤ q := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*n)).2
    linarith
  have hq1 : q < 1 := by
    apply (div_lt_one (by positivity : (0:ℝ) < 2*n)).2
    linarith
  let c0 := Real.sqrt q
  have hc0sq : c0^2 = q := Real.sq_sqrt (by linarith)
  have hc0 : 0 ≤ c0 := Real.sqrt_nonneg q
  obtain ⟨Up, hUp, Cp, hCp, Hp⟩ := rieA3_registered_tail Lambda hLambda c0
    (by rw [hc0sq]; exact hq0) (by rw [hc0sq]; exact hq1)
  obtain ⟨Um, hUm, Cm, hCm, Hm⟩ := rieA3_registered_tail Lambda hLambda (-c0)
    (by rw [neg_sq, hc0sq]; exact hq0) (by rw [neg_sq, hc0sq]; exact hq1)
  let U := min Up (min Um (1/2))
  have hU : 0 < U := lt_min hUp (lt_min hUm (by norm_num))
  have hU1 : U < 1 := (min_le_right Up (min Um (1/2))).trans_lt
    ((min_le_right Um (1/2)).trans_lt (by norm_num : (1/2 : ℝ) < 1))
  let C := max Cp Cm
  have hC : 0 < C := hCp.trans_le (le_max_left _ _)
  refine ⟨U, ⟨hU, hU1⟩, C, hC, ?_⟩
  intro c hcn uIn huIn O r phi hs hd hr eps heps v hv
  have hL : 0 < Real.logb 2 (1/U) := Real.logb_pos (by norm_num)
    ((one_lt_div hU).2 hU1)
  have hden : 0 < 1 + Real.logb 2 (1/U) := by linarith
  have hecut : Real.logb 2 (1/U) < 1/eps := by
    have hh := heps.2.trans (min_le_right (1 : ℝ) (1/(1+Real.logb 2 (1/U))))
    have hh' := (le_div_iff₀ hden).mp hh
    apply (lt_div_iff₀ heps.1).2
    nlinarith
  have hsmallA : -U < Elem.uEps eps :=
    (Elem.bn01_uIn_lt_uEps_iff (by linarith : -U < 0) heps.1).2
      (by simpa [abs_neg, abs_of_pos hU] using hecut)
  have hsmall : Elem.uEps eps ∈ Ioo (-U) 0 := ⟨hsmallA, Elem.uEps_neg heps.1⟩
  have hep1 : eps ≤ 1 := heps.2.trans (min_le_left _ _)
  have hep0 : 0 ≤ eps := heps.1.le
  have hcCase : c = c0 ∨ c = -c0 := by
    change c^2 = q at hcn
    have hf : (c-c0)*(c+c0) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with h | h
    · left; linarith
    · right; linarith
  rcases hcCase with h | h
  · subst c
    have hcut : -Up ≤ Elem.uEps eps := by
      have hh : U ≤ Up := min_le_left _ _
      linarith [hsmall.1]
    have hb := Hp uIn huIn O r phi hs hd hr (Elem.uEps eps) ⟨hv.1, hsmall.2⟩
      hcut eps ⟨hep0, hep1⟩ v hv
    constructor
    · exact hb.1.trans (by dsimp [C]; gcongr; exact le_max_left _ _)
    · exact hb.2.trans (by dsimp [C]; gcongr; exact le_max_left _ _)
  · subst c
    have hcut : -Um ≤ Elem.uEps eps := by
      have hh : U ≤ Um := (min_le_right Up (min Um (1/2))).trans (min_le_left _ _)
      linarith [hsmall.1]
    have hb := Hm uIn huIn O r phi hs hd hr (Elem.uEps eps) ⟨hv.1, hsmall.2⟩
      hcut eps ⟨hep0, hep1⟩ v hv
    constructor
    · exact hb.1.trans (by dsimp [C]; gcongr; exact le_max_right _ _)
    · exact hb.2.trans (by dsimp [C]; gcongr; exact le_max_right _ _)


/-- Graph node RIE-A3 (RIEPS-CLOSE L106–117): sharp and crude anomaly
bounds on C_epsilon^+ intersect the actual epsilon Region I. The inherited
RR-P4 smallness cap is proved here, the literal epsilon_F cap is retained,
and every constant precedes the initial cone, epsilon and solution fields. -/
theorem rieA3_registered_onRegionIEps (n : ℕ) (hn : 4 ≤ n) (Lambda : ℝ) (hLambda : Lambda < 0) :
    ∃ epsRR > 0, ∃ UF ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn < (0 : ℝ),
      ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Lambda (regionI c Lambda uIn) O r phi →
      HasCenterData (regionI c Lambda uIn) (phiCenterLog c) O r phi →
      ContDiffOn ℝ 4 r (regionI c Lambda uIn) →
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
  obtain ⟨UF, hUF, C, hC, H⟩ := rieA3_registered_onCEps n hn Lambda hLambda
  refine ⟨min 1 (min (ep/2) (em/2)), lt_min (by norm_num) (lt_min (by linarith) (by linarith)), UF, hUF, C, hC, ?_⟩
  intro c hc uIn huIn O r phi hsol hdata hr eps heps v hv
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
  exact H c hc uIn huIn O r phi hsol hdata hr eps
    ⟨heps.1, le_min he1 (heps.2.trans (min_le_right _ _))⟩ v hb

end CriticalCollapse.RiEps
