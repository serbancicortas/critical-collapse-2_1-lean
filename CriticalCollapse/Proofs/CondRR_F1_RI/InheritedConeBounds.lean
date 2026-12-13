module

public import CriticalCollapse.Proofs.CondRR_F1_RI.ConeRadius
public import CriticalCollapse.Proofs.CondRR_F1_RI.CommutedRadius
public import CriticalCollapse.Proofs.CondRR_F1_RI.InheritedRange
public import CriticalCollapse.Proofs.CondRR_F1_RI.SignedLapse
public import CriticalCollapse.Proofs.RrChainA.AnomalyUpper

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Elem GammaCe NCData Ri211 RrChainA Rrx294

set_option autoImplicit false

/-- Radius derivatives agree on the characteristic through order three. -/
theorem rrF1RI_coneRadiusJets {a z eps Λ : ℝ}
    (D : NonCollapsingSolutionData a z eps Λ) {v : ℝ} (hv : v ∈ Icc a z) :
    let B := partialV D.domain
    let E := partialV D.domainEps
    E D.radiusEps (a,v) = B D.radius (a,v) ∧
    E (E D.radiusEps) (a,v) = B (B D.radius) (a,v) ∧
    E (E (E D.radiusEps)) (a,v) = B (B (B D.radius)) (a,v) := by
  intro B E
  have hdB : ContDiffOn ℝ 3 D.radius D.domain := D.solution.2.2.2.1.of_le (by norm_num)
  have hdE : ContDiffOn ℝ 3 D.radiusEps D.domainEps := D.solutionEps.2.2.2.1.of_le (by norm_num)
  have hB := contDiffOn_partialV (n := 2) hdB D.solution.2.1
  have hE := contDiffOn_partialV (n := 2) hdE D.solutionEps.2.1
  have hB₂ := contDiffOn_partialV (n := 1) hB D.solution.2.1
  have hE₂ := contDiffOn_partialV (n := 1) hE D.solutionEps.2.1
  have h₁ (w : ℝ) (hw : w ∈ Icc a z) :
      E D.radiusEps (a,w) = (1:ℝ)*B D.radius (a,w) := by
    rw [one_mul]
    exact D.dRadius_eq hw
  have h₂ (w : ℝ) (hw : w ∈ Icc a z) :
      E (E D.radiusEps) (a,w) = B (B D.radius) (a,w) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data D.hab D.cone D.coneEps
      (hB.differentiableOn (by norm_num)) (hE.differentiableOn (by norm_num))
      h₁ hw
  have h₂' (w : ℝ) (hw : w ∈ Icc a z) :
      E (E D.radiusEps) (a,w) = (1:ℝ)*B (B D.radius) (a,w) := by
    rw [one_mul]
    exact h₂ w hw
  refine ⟨D.dRadius_eq hv,h₂ v hv,?_⟩
  simpa only [one_mul] using partialV_eq_of_scaled_cone_data D.hab D.cone D.coneEps
    (hB₂.differentiableOn one_ne_zero) (hE₂.differentiableOn one_ne_zero)
    h₂' hv

private theorem refinedConeBounds {n : ℕ} {Λ M : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hM : 0 < M) :
    ∃ C > 0, ∃ A > 0,
    ∀ {c uIn a z eps : ℝ}, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      a < 0 → 0 < eps → eps ≤ 1 → eps*|a|^(2-c^2*(c^2+1)) ≤ eps →
      ∀ D : NonCollapsingSolutionData a z eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      let B := partialV D.domain
      let h₁ := fun v => eps*(2-eps)*(B (B D.radius) (a,v)/B D.radius (a,v))
      let h₂ := fun v => eps*(2-eps)*(B (B (B D.radius)) (a,v)/B D.radius (a,v)-
        (B (B D.radius) (a,v)/B D.radius (a,v))^2)
      ∀ v ∈ Icc a z,
      eps*(2-eps)*Real.log (2*B D.radius (a,v)) ≤ M*(eps*|a|^(2-c^2*(c^2+1))) →
      (a < v →
        |h₁ v| ≤ M*(eps*|a|^(2-c^2*(c^2+1)))*|v|⁻¹ ∧
        |h₂ v| ≤ M*(eps*|a|^(2-c^2*(c^2+1)))*|v|^(-2:ℝ)) →
      B D.radius (a,v) ≤ A ∧ (a < v →
          |h₁ v| ≤ C*eps*|a|^(c^2+2)*|v|^(-c^2-1) ∧
          |h₂ v| ≤ C*eps*|a|^(c^2+2)*|v|^(-c^2-2) ∧
          |h₁ v| ≤ M*eps/|v|) := by
  obtain ⟨T,hT,δ,hδ,_,HT⟩ := rrF1H_upperBounds hn hΛ
  let C := T + M/(δ^2)
  let A := Real.exp M/2
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,A,hA,?_⟩
  intro c uIn a z eps hc ha he he1 hFe D hDB hdB B h₁ h₂ v hv hSignedH hSignedJets
  have hPow : |a|^(2-c^2*(c^2+1)) ≤ 1 := by
    exact le_of_mul_le_mul_left (show eps*|a|^(2-c^2*(c^2+1)) ≤ eps*1 by simpa using hFe) he
  have hLog : Real.log (2*B D.radius (a,v)) ≤ M := by
    have h' : eps*(2-eps)*Real.log (2*B D.radius (a,v)) ≤ M*eps := by
      exact hSignedH.trans (mul_le_mul_of_nonneg_left hFe hM.le)
    refine le_of_mul_le_mul_left (h'.trans ?_) (mul_pos he (by linarith))
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ 2-eps by linarith only [he1])
      (mul_nonneg he.le hM.le)
    nlinarith only [hm]
  have hBB : B D.radius (a,v) ≤ A := by
    have hh := Real.exp_le_exp.mpr hLog
    rw [Real.exp_log (mul_pos (by norm_num) (D.dRadius_pos v hv))] at hh
    dsimp only [A]
    linarith only [hh]
  refine ⟨hBB,?_⟩
  intro hav
  have hpB : (a,v) ∈ D.domain := D.cone v hv
  have hv0 : v < 0 := (hDB ▸ hpB : (a,v) ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn).2.2.2.trans_lt
    (neg_lt_zero.mpr (mul_pos (rrP_curveCoefficient_pos hΛ) (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)))
  have hW := abs_pos.mpr hv0.ne
  have hAbs := abs_pos.mpr ha.ne
  obtain ⟨hh1,hh2⟩ := hSignedJets hav
  have hCoarse : |h₁ v| ≤ M*eps/|v| := by
    have h := mul_le_mul_of_nonneg_left hFe hM.le
    exact hh1.trans ((mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hW.le)).trans_eq
      (div_eq_mul_inv _ _).symm)
  suffices hh : |h₁ v| ≤ C*eps*|a|^(c^2+2)*|v|^(-c^2-1) ∧
      |h₂ v| ≤ C*eps*|a|^(c^2+2)*|v|^(-c^2-2) from ⟨hh.1,hh.2,hCoarse⟩
  by_cases hsmall : |a| ≤ δ
  · let Q := regionK (c^2) (curveCoeffEps c Λ 0) a
    obtain ⟨hQD,hQ,hsQ,hdQ,hCone⟩ := rrF1RI_restrictBackgroundToCone hΛ ha D hDB hdB
    have hpQ := hCone v hv
    have hJet (k : ℕ) (hk : k ≤ 3) :=
      Ren227.iterate_partialV_subset hQD hQ D.solution.2.1
        (D.solution.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) hk hpQ
    have hJ₁ : partialV Q D.radius (a,v) = B D.radius (a,v) := hJet 1 (by decide)
    have hJ₂ : partialV Q (partialV Q D.radius) (a,v) = B (B D.radius) (a,v) := hJet 2 (by decide)
    have hJ₃ : partialV Q (partialV Q (partialV Q D.radius)) (a,v) = B (B (B D.radius)) (a,v) :=
      hJet 3 (by decide)
    obtain ⟨_,h1,h2⟩ := HT c a hc ha hsmall D.OmegaSq D.radius D.phi hsQ hdQ eps
      ⟨he.le,he1⟩ (a,v) hpQ
    change |eps*(2-eps)*(partialV Q (partialV Q D.radius) (a,v)/partialV Q D.radius (a,v))| ≤ _ at h1
    change |eps*(2-eps)*(partialV Q (partialV Q (partialV Q D.radius)) (a,v)/partialV Q D.radius (a,v)-
      (partialV Q (partialV Q D.radius) (a,v)/partialV Q D.radius (a,v))^2)| ≤ _ at h2
    rw [hJ₂,hJ₁] at h1
    rw [hJ₃,hJ₂,hJ₁] at h2
    have hTC : T ≤ C := le_add_of_nonneg_right (by positivity)
    have grow (k : ℝ) : T*eps*|a|^(c^2+2)*|v|^k ≤ C*eps*|a|^(c^2+2)*|v|^k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTC he.le)
        (Real.rpow_nonneg hAbs.le _)) (Real.rpow_nonneg hW.le _)
    exact ⟨h1.trans (grow _),h2.trans (grow _)⟩
  · have hCmp : δ^2 ≤ |a|^(c^2+2)*|v|^(-c^2) := by
      have hVA : |v| ≤ |a| := by
        rw [abs_of_neg hv0,abs_of_neg ha]
        exact neg_le_neg hv.1
      rw [Real.rpow_add hAbs,Real.rpow_neg hW.le]
      have hh := Real.rpow_le_rpow hW.le hVA (sq_nonneg c)
      calc
        δ^2 ≤ |a|^2 := pow_le_pow_left₀ hδ.le (le_of_not_ge hsmall) _
        _ ≤ |a|^2*(|a|^(c^2)/|v|^(c^2)) := le_mul_of_one_le_right (by positivity)
          ((one_le_div (Real.rpow_pos_of_pos hW _)).2 hh)
        _ = _ := by rw [Real.rpow_two]; ring
    have hCW : M ≤ C*(|a|^(c^2+2)*|v|^(-c^2)) := by
      refine (show M ≤ C*δ^2 from ?_).trans (mul_le_mul_of_nonneg_left hCmp hC.le)
      dsimp only [C]
      field_simp [hδ.ne']
      nlinarith only [mul_nonneg hT.le (sq_nonneg δ)]
    have cmp (k : ℝ) :
        M*(eps*|a|^(2-c^2*(c^2+1)))*|v|^(-k) ≤
          C*eps*|a|^(c^2+2)*|v|^(-c^2-k) := by
      rw [show -c^2-k = -c^2+(-k) by ring,Real.rpow_add hW]
      calc
        _ ≤ M*eps*|v|^(-k) := by
          have h := mul_le_mul_of_nonneg_left hPow (mul_nonneg hM.le he.le)
          exact mul_le_mul_of_nonneg_right (by simpa only [mul_assoc,mul_one] using h) (by positivity)
        _ ≤ (C*(|a|^(c^2+2)*|v|^(-c^2)))*eps*|v|^(-k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCW he.le) (by positivity)
        _ = _ := by ring
    exact ⟨hh1.trans (by simpa only [Real.rpow_neg_one] using cmp 1),
      hh2.trans (cmp 2)⟩

/-- Recover the background anomaly weights on the fixed RR-P and RR-F1-L1
range. Small cones use the background estimate after restriction. For a
cone bounded away from zero the signed lapse bounds absorb the extra powers. -/
theorem rrF1RI_refinedAnomalyOnInheritedCone {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let L1 := rrF1L1_source hn hΛ
    let params := rrP_source hn hΛ hη.1
    let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    let U := min params.choose L1.choose_spec.2.choose
    let e := min cut.choose L1.choose_spec.2.choose_spec.2.choose
    ∃ C > 0, ∃ A > 0,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn → D.domainEps = G →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCenterData G (phiCenterLog (cEps c eps)) D.OmegaEpsSq D.radiusEps D.phiEps →
      let B := partialV D.domain
      let h₁ := fun v => eps*(2-eps)*(B (B D.radius) (a,v)/B D.radius (a,v))
      let h₂ := fun v => eps*(2-eps)*(B (B (B D.radius)) (a,v)/B D.radius (a,v)-
        (B (B D.radius) (a,v)/B D.radius (a,v))^2)
      ∀ v ∈ Icc a z, B D.radius (a,v) ≤ A ∧
        (a < v →
          |h₁ v| ≤ C*eps*|a|^(c^2+2)*|v|^(-c^2-1) ∧
          |h₂ v| ≤ C*eps*|a|^(c^2+2)*|v|^(-c^2-2) ∧
          |h₁ v| ≤ L1.choose*eps/|v|) := by
  intro L1 params cut U e
  obtain ⟨C,hC,A,hA,H⟩ := refinedConeBounds hn hΛ L1.choose_spec.1
  refine ⟨C,hC,A,hA,?_⟩
  obtain ⟨_,hU1,_,heCap,_,hNum⟩ := rrF1RI_inheritedRange hn hΛ hη
  intro c hc uIn hu eps he a z G D hDB hDG hdB hdG B h₁ h₂ v hv
  have hu1 : -1 ≤ uIn := (neg_le_neg hU1).trans hu.1
  have he' := he.2.trans_le (min_le_left _ _)
  have he16 := he'.le.trans heCap
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have hIn := rrF1RI_beforeEpsilonEnd hu1 hu.2 he.1 (he.2.trans_le (min_le_right _ _))
  have huL : |uIn| ≤ L1.choose_spec.2.choose := by
    rw [abs_of_neg hu.2]
    exact (show -uIn ≤ U by simpa only [neg_neg] using neg_le_neg hu.1).trans
      (min_le_right _ _)
  have heL := he'.trans_le (min_le_right cut.choose L1.choose_spec.2.choose_spec.2.choose)
  have hRows := rrF1RI_signedLapseOnPrescribedFields hn hΛ c hc uIn hu.2
    huL eps he.1 heL hIn D hDB hDG hdB hdG
  refine H hc (uEps_neg he.1) he.1 he1 (hNum c eps hc he.1 he'.le).1 D hDB hdB v hv ?_ ?_
  · exact ((hRows.1 v hv).2).trans_eq (mul_assoc _ _ _)
  · intro hav
    have hpG : (a,v) ∈ G := ⟨hIn.le,le_rfl,hv.1,hv.2⟩
    obtain ⟨_,_,_,_,_,hh1,hh2⟩ := hRows.2 (a,v) hpG
    change |if a < v then h₁ v else 0| ≤ L1.choose*(eps*|a|^(2-c^2*(c^2+1)))*|v|⁻¹ at hh1
    change |if a < v then h₂ v else 0| ≤ L1.choose*(eps*|a|^(2-c^2*(c^2+1)))*|v|^(-2:ℝ) at hh2
    rw [ite_eq_left hav] at hh1 hh2
    exact ⟨hh1,hh2⟩

end CriticalCollapse.Cond
