module

public import CriticalCollapse.Proofs.Prio1.IncomingAsymptotic
public import CriticalCollapse.Proofs.Prio1.IncomingExtension
public import CriticalCollapse.Proofs.RiiOwnerB.BoundaryBounds

@[expose] public section

namespace CriticalCollapse.Prio1

open Set RiiOwnerB

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3): the complete incoming scalar
asymptotic and joint extension for the source solution from A1 and geometric bootstrap bounds, with
one U,C before both canonical signs, initial times and source fields.
The boundary estimate has the same coefficient as the interior estimate. -/
theorem riiDuphi (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ q ∈ regionII c Λ uIn,
        |Ω2 q / partialV D r q - gammaA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℕ))⁻¹ ∧
        |partialV D r q - dvRA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2))) →
      (∀ p ∈ regionII c Λ uIn,
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φa := phiA c Λ θC (fun u => φ (u,vCurve c Λ u))
        RiiOwnerA.bootstrapQII n c Λ D (regionIIV n c Λ uIn) Ω2 r φ φa 0 p ≤ 1) →
      let P := regionIIV n c Λ uIn
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      0 < C ∧
      (∀ p ∈ P, |partialU P Φ p-c/(|p.1|)| ≤ C*|p.1|^(1-alphaC c)) ∧
      ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (P ∪ coneC0Minus uIn) ∧ EqOn F (partialU P Φ) P ∧
        ∀ p ∈ coneC0Minus uIn, |F p-c/(|p.1|)| ≤ C*|p.1|^(1-alphaC c) := by
  let q := (2 * (n : ℝ)-1)/(2*n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  let cp := Real.sqrt q
  have hp : cp^2 = (2 * (n : ℝ)-1)/(2*n) := Real.sq_sqrt hq
  have hm : (-cp)^2 = (2 * (n : ℝ)-1)/(2*n) := by simpa only [neg_sq] using hp
  obtain ⟨UP,hUP,CP,hCP,HP⟩ := incomingScalarAsymptotic n hn Λ hΛ A hA cp hp
  obtain ⟨UN,hUN,CN,hCN,HN⟩ := incomingScalarAsymptotic n hn Λ hΛ A hA (-cp) hm
  obtain ⟨UE,hUE,HE⟩ := incomingScalarExtension n hn Λ hΛ A hA
  let U := min UE (min UP UN)
  let C := max CP CN
  have hC : 0 < C := hCP.trans_le (le_max_left _ _)
  refine ⟨U,lt_min hUE (lt_min hUP hUN),C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hCurve hA34 hA1 P Φ
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith [huIn.1,min_le_left UE (min UP UN)],huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_right UE (min UP UN),min_le_left UP UN],huIn.2⟩
  have huN : uIn ∈ Ico (-UN) 0 := ⟨by linarith [huIn.1,min_le_right UE (min UP UN),min_le_right UP UN],huIn.2⟩
  have HB : ∀ p ∈ P, |partialU P Φ p-c/(|p.1|)| ≤ C*|p.1|^(1-alphaC c) := by
    have hs : c = cp ∨ c = -cp := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hp.symm)
    rcases hs with rfl | rfl
    · intro p hpP
      exact (HP uIn huP Ω2 r φ hSol hCurve hA34 hA1 p hpP).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · intro p hpP
      exact (HN uIn huN Ω2 r φ hSol hCurve hA34 hA1 p hpP).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨F,hF,eF⟩ := HE c hc uIn huE Ω2 r φ hSol hCurve hA34 hA1
  have hX (p : ℝ × ℝ) (hpP : p ∈ P ∪ coneC0Minus uIn) : 0 < |p.1| := by
    rcases hpP with hpP | hpP
    · exact abs_pos.mpr ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hpP).2.1.ne
    · exact abs_pos.mpr hpP.2.1.ne
  have hlead : ContinuousOn (fun p : ℝ × ℝ => c/(|p.1|)) (P ∪ coneC0Minus uIn) :=
    continuousOn_const.div continuous_fst.abs.continuousOn (fun p hpP => (hX p hpP).ne')
  have hpow : ContinuousOn (fun p : ℝ × ℝ => C*|p.1|^(1-alphaC c)) (P ∪ coneC0Minus uIn) :=
    (continuous_fst.abs.continuousOn.rpow_const (fun p hpP => Or.inl (hX p hpP).ne')).const_mul C
  have HBQ := regionII_boundary_le hn hc hΛ (hF.sub hlead).abs hpow (by
    intro p hpP
    change |F p-c/(|p.1|)| ≤ C*|p.1|^(1-alphaC c)
    rw [eF hpP]
    exact HB p hpP)
  exact ⟨hC,HB,F,hF,eF,fun p hpP => HBQ p (Or.inr hpP)⟩

/-- Graph node P:main-proposition-region-ii#du-phi-asymptotic-and-extension
(arXiv v1 L.1747–1750): the actual source incoming derivative has its joint
extension and literal leading asymptotic, with the same coefficient on the
interior and limiting cone and common choices before both signs. -/
theorem duPhiAsymptoticAndExtension (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ q ∈ regionII c Λ uIn,
        |Ω2 q / partialV D r q - gammaA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℕ))⁻¹ ∧
        |partialV D r q - dvRA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2))) →
      (∀ p ∈ regionII c Λ uIn,
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φa := phiA c Λ θC (fun u => φ (u,vCurve c Λ u))
        RiiOwnerA.bootstrapQII n c Λ D (regionIIV n c Λ uIn) Ω2 r φ φa 0 p ≤ 1) →
      let P := regionIIV n c Λ uIn
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (P ∪ coneC0Minus uIn) ∧ EqOn F (partialU P Φ) P ∧
        (∀ p ∈ P, |partialU P Φ p-c/(|p.1|)| ≤ C*|p.1|^(1-alphaC c)) ∧
        ∀ p ∈ coneC0Minus uIn, |F p-c/(|p.1|)| ≤ C*|p.1|^(1-alphaC c) := by
  obtain ⟨U,hU,C,hC,H⟩ := riiDuphi n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hCurve hA34 hA1 P Φ
  obtain ⟨_,hb,F,hF,eF,hb0⟩ := H c hc uIn huIn Ω2 r φ hSol hCurve hA34 hA1
  exact ⟨F,hF,eF,hb,hb0⟩

end CriticalCollapse.Prio1
