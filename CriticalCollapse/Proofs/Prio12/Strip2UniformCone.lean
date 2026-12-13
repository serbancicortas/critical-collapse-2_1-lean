module

public import CriticalCollapse.Proofs.Prio12.MixedConeRay

@[expose] public section

namespace CriticalCollapse.Prio12

open Set Eps290 GammaCe B0 B0x287 Elem EpsChainA
open scoped ContDiff

/-- BN-01 and Definition 6.1 (L.2302–2303). The canonical cone and
its matching point are admissible through the explicit source cutoff
`eps1 uIn` once the initial cone is sufficiently small. -/
theorem strip2B_canonicalConeAtEps1 (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ eps ∈ Ioo (0 : ℝ) (eps1 uIn),
        uIn < uEps eps ∧ uEps eps < 0 ∧ |uEps eps| < 1 ∧
        |uEps eps|^(-2*eps) = 4 ∧
        uEps eps < b0vC n Λ (uEps eps) ∧ b0vC n Λ (uEps eps) < 0 ∧
        b0VGamma n (uEps eps) < b0VC n Λ (uEps eps) ∧
        b0VC n Λ (uEps eps) < 0 ∧
        uEps eps < GammaCe.inverseOutgoingChart n (b0VC n Λ (uEps eps)) ∧
        V0-b0VC n Λ (uEps eps) ≤ 2 := by
  let K := b0K n Λ ^ (-(1/(b0c n^2+1)))
  have hK : 0 < K := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  let U := min 1 K / 2
  have hU : 0 < U := by dsimp [U]; positivity
  have hU1 : U ≤ 1 := by dsimp [U]; linarith only [min_le_left (1 : ℝ) K]
  refine ⟨U,hU,hU1,?_⟩
  intro uIn huIn V0 hV0
  have hsmall : |uIn| < K := by
    rw [abs_of_neg huIn.2]
    have hh := min_le_right (1 : ℝ) K
    dsimp only [U] at huIn
    linarith only [huIn.1,hh,hK]
  have hP1 := (b0Par_P1 n hn hΛ huIn.2).mpr hsmall
  have hu1 : -1 < uIn := by linarith only [huIn.1,hU1]
  intro eps heps
  have haIn : uIn < uEps eps :=
    ((bn01_between_iff huIn.2 hu1 heps.1).mpr heps.2).1
  have ha : uEps eps < 0 := uEps_neg heps.1
  have ha1 : |uEps eps| < 1 := by
    rw [abs_of_neg ha]
    linarith only [haIn,huIn.1,hU1]
  have hvc : uEps eps < b0vC n Λ (uEps eps) := hP1 _ ⟨haIn.le,ha⟩
  have hvc0 := b0vC_neg n hΛ ha
  have hV : b0VGamma n (uEps eps) < b0VC n Λ (uEps eps) :=
    (b0Vchart_lt_iff (by omega : 1 ≤ n) ha hvc0).mpr hvc
  have hVC0 := b0Vchart_neg (n := n) hvc0
  have hInv : GammaCe.inverseOutgoingChart n (b0VC n Λ (uEps eps)) =
      b0vC n Λ (uEps eps) := by
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
    have hi := b0Vchart_b0vOfV (by omega : 1 ≤ n) hVC0
    exact le_antisymm
      ((b0Vchart_le_iff (by omega) (b0vOfV_neg hVC0) hvc0).mp hi.le)
      ((b0Vchart_le_iff (by omega) hvc0 (b0vOfV_neg hVC0)).mp hi.symm.le)
  have hγ : -1 ≤ b0VGamma n (uEps eps) := by
    have hh := Real.rpow_le_one (abs_nonneg (uEps eps)) ha1.le (chartExp_pos (by omega : 1 ≤ n)).le
    change -1 ≤ -(|uEps eps|^(1/(2*(n : ℝ))))
    linarith only [hh]
  refine ⟨haIn,ha,ha1,bn01_abs_rpow_neg_two_eps heps.1,hvc,hvc0,hV,hVC0,?_,?_⟩
  · rwa [hInv]
  · linarith only [hV,hγ,hV0.2]

/-- The Definition 6.1 cone witnesses from the full background have all
the trace and Raychaudhuri properties used in the mixed development.
The radius and scalar on the two source pieces are identified with the
same background traces in the physical power chart. -/
theorem strip2B_sourceConeRayAtEps1 (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u,b0VGamma n u) = 0 ∧
        scalar (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2)
    (_hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) radius p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)),
    ∀ eps ∈ Ioo (0 : ℝ) (eps1 uIn),
      let a := uEps eps
      let L := b0VGamma n a
      let S := Icc L V0
      uIn < a ∧ a < 0 ∧
      ∃ O R P G : ℝ → ℝ,
        (∀ V ∈ S, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        O a = 1 ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        ContDiffOn ℝ 4 R S ∧ ContDiffOn ℝ 3 P S ∧ ContDiffOn ℝ 3 G S ∧
        (∀ V ∈ S, 0 < G V) ∧ (∀ V ∈ S, 0 < derivWithin R S V) ∧
        ∀ V ∈ S, derivWithin (fun t => Real.log (G t)) S V * derivWithin R S V =
          derivWithin (derivWithin R S) S V + R V*(derivWithin P S V)^2 := by
  obtain ⟨U,hU,_,H⟩ := strip2B_canonicalConeAtEps1 n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro uIn huIn V0 hV0
  have Hcap := H uIn huIn V0 hV0
  intro κ Ω2 radius scalar hB0SOL hB0EXTPOS eps heps a L S
  obtain ⟨haIn,ha,_,_,_,_,hLVC,hVC,hstart,_⟩ := Hcap eps heps
  let VC := b0VC n Λ a
  let r := fun v => radius (a,b0Vchart n v)
  let p := fun v => scalar (a,b0Vchart n v)
  let rBar := fun V => radius (a,V)
  let pBar := fun V => scalar (a,V)
  change L < VC at hLVC
  change VC < 0 at hVC
  change a < inverseOutgoingChart n VC at hstart
  have hn1 : 1 ≤ n := by omega
  have hL : L < 0 := hLVC.trans hVC
  have hInv : inverseOutgoingChart n L = a := epsilonVertex_inverseChart hn1 heps.1
  obtain ⟨hr,hp,hrBar,hpBar,hrv,hrvBar,hrmatch,hpmatch,hrCenter⟩ :=
    nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ huIn.2 hV0.1
      hB0SOL hB0EXTPOS ⟨haIn.le,ha⟩ hVC hstart
  obtain ⟨_,_,O,OB,R,P,G,_,_,hOp,hOa,hOd,_,_,_,_,hOBd,_,_,hR,hP,hG,hRv,hGp,_,
      hLtrace,hRtrace,_,_,_,_,_⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_of_sourceTraces hn1 heps.1
      hVC hV0.1 hstart hr hp hrBar hpBar hrv hrvBar hrmatch hpmatch hrCenter
  refine ⟨haIn,ha,O,R,P,G,?_,hOa,fun V hV => (hLtrace V hV).2.2,hR,hP,hG,hGp,hRv,?_⟩
  · intro V hV
    by_cases hneg : V < 0
    · have h := hLtrace V ⟨hV.1,hneg⟩
      have hChart : b0Vchart n (inverseOutgoingChart n V) = V := by
        rw [inverseOutgoingChart_eq_b0vOfV]
        exact b0Vchart_b0vOfV hn1 hneg
      exact ⟨by simpa only [r,hChart] using h.1, by simpa only [p,hChart] using h.2.1⟩
    · exact ⟨(hRtrace V ⟨hVC.le.trans (le_of_not_gt hneg),hV.2⟩).1,
        (hRtrace V ⟨hVC.le.trans (le_of_not_gt hneg),hV.2⟩).2.1⟩
  · let k := inverseOutgoingChart n
    let J := outgoingJacobian n
    have hGlog : ContDiffOn ℝ 1 (fun V => Real.log (G V)) S :=
      (hG.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).log (fun V hV => (hGp V hV).ne')
    have hpc : ContDiffOn ℝ 1 (p ∘ k) (Ico L 0) := by
      obtain ⟨hk,hmap,_⟩ := inverseOutgoingChart_on_overlap hn1 hL hInv.ge
      exact (hp.of_le (by simp)).comp (hk.of_le (by norm_num)) hmap
    have hRayL := gtContDm6_negativeConeRay hn1 hL hInv.ge
      (hr.of_le (by simp)) (hp.of_le (by simp)) hrv hOp hOd
    refine gtContDm6_gluedConeRay hLVC hVC hV0.1.le
      (hR.of_le (by norm_num)) (hP.of_le (by norm_num)) hGlog hRv
      (rL := r ∘ k) (pL := fun V => (1-eps)*(p ∘ k) V)
      (gL := fun V => J V*O (k V))
      (rR := rBar) (pR := fun V => (1-eps)*pBar V) (gR := OB) ?_ hRtrace ?_ ?_
    · intro V hV
      simpa only [k,J,Function.comp_apply,outgoingJacobian_sourceFormula n hV.2] using hLtrace V hV
    · intro V hV
      simpa only [raychaudhuriCoefficient,sub_zero,one_mul,
        derivWithin_const_mul (1-eps) (hpc.differentiableOn (by norm_num) V hV)] using hRayL V hV
    · intro V hV
      have hd : derivWithin (fun v => (1-eps)*pBar v) (Icc VC V0) V =
          (1-eps)*derivWithin pBar (Icc VC V0) V :=
        derivWithin_const_mul (1-eps) (hpBar.differentiableOn (by norm_num) V hV)
      simp only [raychaudhuriCoefficient,sub_zero,one_mul,hd]
      simpa only [exteriorLapseCoefficient] using hOBd V hV

end CriticalCollapse.Prio12
