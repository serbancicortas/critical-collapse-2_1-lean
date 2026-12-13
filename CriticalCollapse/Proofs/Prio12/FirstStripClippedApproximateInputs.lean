module

public import CriticalCollapse.Proofs.Prio12.FirstStripWeightedTraceExtension
public import CriticalCollapse.Proofs.EpsChainB.FirstStripResidualWeight
public import CriticalCollapse.Proofs.EpsChainB.FirstStripResidualIntegral
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

namespace CriticalCollapse.Prio12

open Set NCData EpsChainB Elem

/-- RR-64-B1, RR64B-CLOSE §§3.1–3.2. Uniform estimates for the
approximate scalar use numerical traces only up to the closed outgoing
edge of the first strip. The extended traces agree with the prescribed
ones on exactly that interval and retain the required weighted bounds. -/
theorem rr64b1_approximateInputsOfClippedTraces
    (n c Λ M L : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*n))
    (hΛ : Λ < 0) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ U > 0, ∃ E > 0, ∃ B > 0,
      ∀ eps ∈ Ioo (0:ℝ) E, ∀ uIn ∈ Ico (-U) 0,
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let m := 1/(2*(1-a))
      let R := regionII d Λ uIn
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart (1-a)⁻¹ q.2)
      uIn < t →
      ∀ θC φC : ℝ → ℝ,
      ContDiffOn ℝ 1 θC (Icc (vCurve d Λ uIn) (vCurve d Λ t)) →
      ContDiffOn ℝ 2 φC (Icc uIn t) →
      (∀ v ∈ Icc (vCurve d Λ uIn) (vCurve d Λ t), |θC v| ≤ M*|v|^(-(1/2):ℝ)) →
      (∀ u ∈ Icc uIn t, |derivWithin φC (Icc uIn t) u| ≤ L*|u|⁻¹) →
      ∃ θE φE : ℝ → ℝ,
      EqOn θE θC (Icc (vCurve d Λ uIn) (vCurve d Λ t)) ∧
      EqOn φE φC (Icc uIn t) ∧
      let Φ := phiA d Λ θE φE
      let F := fun p : ℝ × ℝ => 2*partialU R (partialV R Φ) p +
        (-p.1/2)⁻¹ * (-(1/2)) * partialV R Φ p +
        (-p.1/2)⁻¹ * dvRA d Λ p * partialU R Φ p
      ContDiffOn ℝ 2 Φ R ∧
      (∀ p ∈ R,
        |partialV R Φ p| ≤ B*(|p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ)) ∧
        |partialU R Φ p| ≤ B*|p.1|⁻¹ ∧
        |p.1| * |negativePowerChart (1-a) p.2|^(4*m-2) * (F p)^2 ≤
          B*(|p.1|^(2-2*alphaC d)*|negativePowerChart (1-a) p.2|^(2*m-2)+
            |p.1|^(2*a+1))) ∧
      ∀ u uR V : ℝ, uIn ≤ u → u ≤ uR → uR ≤ t →
        negativePowerChart (1-a) (vCurve d Λ uR) = V →
        (∫ s in u..uR, ∫ W in negativePowerChart (1-a) (vCurve d Λ s)..V,
          |s| * |W|^(4*m-2) * (F (w (s,W)))^2) ≤
            B * |u|^(2+(4*m-1)/(4*m^2)) := by
  have hn0 : 0 < n := by linarith
  have hc1 : c^2 < 1 := by
    rw [hc]
    linarith only [one_div_pos.mpr (show 0 < 2*n by positivity)]
  have hM' : 0 ≤ M+1 := by linarith
  have hL' : 0 ≤ L+1 := by linarith
  obtain ⟨EW,hEW,hEW1,HW⟩ := firstStrip_perturbedIndexWindow n hn
  obtain ⟨D,hD,HD⟩ := firstStrip_approximateScalarPhysical_uniform c Λ (M+1) hc1 hΛ hM'
  obtain ⟨UI,hUI,I,hI,HI⟩ :=
    firstStrip_approximateIncoming_uniform c Λ (M+1) (L+1) hc1 hΛ hM' hL'
  obtain ⟨UF,hUF,C,hC,HF⟩ :=
    firstStrip_approximateResidualWeight_uniform c Λ (M+1) (L+1) hc1 hΛ hM' hL'
  obtain ⟨UJ,hUJ,EJ,hEJ,J,hJ,HJ⟩ :=
    firstStrip_approximateResidualIntegral_uniform n c Λ (M+1) (L+1) hn hc hΛ hM' hL'
  let U := min UI (min UF (min UJ 1))
  let E := min EW EJ
  let B := D+I+C+J
  refine ⟨U,lt_min hUI (lt_min hUF (lt_min hUJ one_pos)),E,lt_min hEW hEJ,B,
    by dsimp [B]; positivity,?_⟩
  intro eps he uIn hu t d a m R w hut θC φC hθ hφ hθB hφB
  have hsmall (X : ℝ) (hX : U ≤ X) : uIn ∈ Ico (-X) 0 :=
    ⟨(neg_le_neg hX).trans hu.1,hu.2⟩
  have heW : eps ∈ Icc (0:ℝ) EW := ⟨he.1.le,he.2.le.trans (min_le_left _ _)⟩
  have heJ : eps ∈ Icc (0:ℝ) EJ := ⟨he.1.le,he.2.le.trans (min_le_right _ _)⟩
  have he1 : eps ∈ Icc (0:ℝ) 1 := ⟨heW.1,heW.2.trans hEW1⟩
  obtain ⟨ha,ha1,_,_,_⟩ := HW c hc eps heW
  have ha0 : 0 < d^2 := lt_of_lt_of_le (by norm_num) ha
  have hd := sq_pos_iff.mp ha0
  have ht := uEps_neg he.1
  have hv : vCurve d Λ t < 0 := by
    rw [Riid288.vCurve_eq ha0]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos d hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _))
  have hvlt : vCurve d Λ uIn < vCurve d Λ t := by
    rw [Riid288.vCurve_eq ha0,Riid288.vCurve_eq ha0,abs_of_neg hu.2,abs_of_neg ht]
    exact neg_lt_neg (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (neg_nonneg.mpr ht.le) (neg_lt_neg hut) (by positivity))
      (Riid288.curveK_pos d hΛ))
  obtain ⟨θE,hθE,hθEq,hθBE⟩ := rr64b1_extendWeightedOutgoingTrace hvlt hv hM hθ hθB
  obtain ⟨φE,hφE,hφEq,hφBE⟩ := rr64b1_extendWeightedIncomingTrace hut ht hL hφ hφB
  refine ⟨θE,φE,hθEq,hφEq,?_⟩
  dsimp only
  refine ⟨Duphia302.phiA_contDiffOn_two hd ha1 hΛ hu.2 θE φE hθE hφE,?_,?_⟩
  · intro p hp
    have hDv := (HD eps he1 ha uIn
      (hsmall 1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      θE φE hθE (hφE.of_le (by norm_num)) hθBE).2 p hp
    have hDu := HI eps he1 ha uIn (hsmall UI (min_le_left _ _))
      θE φE hθE hφE hθBE hφBE p hp
    have hFa := HF eps he1 ha uIn (hsmall UF ((min_le_right _ _).trans (min_le_left _ _)))
      θE φE hθE hφE hθBE hφBE p hp
    exact ⟨hDv.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)),
      hDu.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)),
      hFa.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))⟩
  · intro u uR V huu hur hrt hV
    have h := HJ eps heJ uIn
      (hsmall UJ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      θE φE hθE hφE hθBE hφBE u uR V huu hur (hrt.trans_lt ht) hV
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))

end CriticalCollapse.Prio12
