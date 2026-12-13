module

public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedTraces
public import CriticalCollapse.Proofs.Prio12.FirstStripClippedApproximateInputs
public import CriticalCollapse.Proofs.Prio12.FirstStripClippedGradientTransfer

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set B0 B0x287 Elem NCData Rrx294 Prio12 EpsChainB

/-- RR-64-B1, RR64B-CLOSE §§3.1–3.2. The prescribed Region I traces
determine the scalar approximation and its weighted gradients on
each covered first-strip power domain. -/
theorem rr64b1_prescribedApproximateGradient {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ M > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let d := cEps (b0c n) eps
      let I := regionIEps uIn t (b0c n) Λ eps
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
        uIn < t → UniqueDiffOn ℝ I → I ⊆ D → IsDoubleNullSolution 3 Λ D Ω r φ →
        HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        let b := 1-d^2
        let m := 1/(2*b)
        let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn t (b0c n) Λ eps ∧
          p.2 ≤ vCurveEps (b0c n) Λ eps t}
        let E := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' S
        let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
        let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
          partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
        let φC := fun u => φ (u,vCurve d Λ u)
        let Φ := phiA d Λ θ φC ∘ w
        ∀ T ⊆ E, UniqueDiffOn ℝ T →
          ContDiffOn ℝ 2 Φ T ∧
          ∀ q ∈ T, |partialU T Φ q| ≤ M*|q.1|⁻¹ ∧
            |partialV T Φ q| ≤ M*(|q.1|^(-(1/2):ℝ))*|q.2|^(m-1) := by
  obtain ⟨UT,hUT,eT,heT,L,hL,HT⟩ := rr64b1_prescribedTraces hn hΛ
  have hnR : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc := b0c_sq_eq n hn
  have hc' : b0c n ^ 2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp
  obtain ⟨UA,hUA,eA,heA,P,hP,HA⟩ :=
    rr64b1_approximateInputsOfClippedTraces n (b0c n) Λ 3 L hnR hc' hΛ (by norm_num) hL.le
  obtain ⟨eW,heW,_,HW⟩ := firstStrip_perturbedIndexWindow n hnR
  refine ⟨min UT UA,lt_min hUT hUA,min eT (min eA eW),
    lt_min heT (lt_min heA heW),2*(n:ℝ)*P,by positivity,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he t d I D Ω r φ hIn hI hID hS hCI hTrace
    b m S E w θ φC Φ T hTE hT
  have huT : uIn ∈ Ico (-UT) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huA : uIn ∈ Ico (-UA) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have heT' : eps ∈ Ioo (0:ℝ) (min eT (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have heA' : eps ∈ Ioo (0:ℝ) eA :=
    ⟨he.1,he.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have heW' : eps ∈ Icc (0:ℝ) eW :=
    ⟨he.1.le,he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨ha,ha1,_,hmn,_⟩ := HW (b0c n) hc' eps heW'
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have ht := uEps_neg he.1
  obtain ⟨hθR,hφR,hθB,hφB⟩ :=
    HT uIn huT V0 hV0 Ωb rb φb hSb hCb eps heT' hIn hI hID hS hCI hTrace
  obtain ⟨θE,φE,hθEq,hφEq,hReg,hBounds,_⟩ :=
    HA eps heA' uIn huA hIn θ φC hθR hφR hθB hφB
  have hK := (firstStripPower_coefficient_uniform hΛ ha ha1).1
  have hβ := (Riid288.curveC_exponents ha ha1).2.1
  have hβ1 : 2-alphaC d ≤ 1 := by
    change 2-d^2*(d^2+1) ≤ 1
    nlinarith only [ha,sq_nonneg (d^2-(3/4:ℝ))]
  have hE : UniqueDiffOn ℝ E := by
    dsimp only [E,S,b,d,t]
    rw [firstStripPower_eq_realFirstStrip (uIn := uIn) hΛ hd ha1 ht]
    exact (realFirstStrip_calculus hIn ht hK hβ hβ1).2.2.1
  exact rr64b1_clippedGradientTransfer hΛ he.1 hnR hP.le ha ha1 hmn
    hE hTE hT hθEq hφEq hReg (fun p hp => ⟨(hBounds p hp).1,(hBounds p hp).2.1⟩)

end CriticalCollapse.RrChainC
