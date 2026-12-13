module

public import CriticalCollapse.Proofs.Prio1.DuPhi
public import CriticalCollapse.Proofs.RiiOwnerB.CurveDataRestriction
public import CriticalCollapse.Proofs.RiiOwnerB.DvPhiSource

@[expose] public section

namespace CriticalCollapse.Prio1

open Set RiiOwnerB

/-- Graph node RII-DVPHI-B (RII-MAIN-GAPS §5.4): the literal two-term
outgoing scalar bound for every actual source source solution satisfying A1 and the geometric bootstrap bounds.
All C0B, DUPHI, curve data and carrier-restriction inputs are instantiated
internally, with one coefficient before both signs and all source fields. -/
theorem riiDvphiB (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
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
      ∀ p ∈ P, |partialV P Φ p| ≤ C *
        (|p.2| ^ ((n : ℝ)-1)*|p.1| ^ (-(1/2):ℝ)+|p.1| ^ (c^2+1)) := by
  obtain ⟨U0,hU0,C0,hC0,HC0⟩ := riiC0B_sourceBootstrap n hn Λ hΛ A hA
  obtain ⟨UD,hUD,P0,hP0,HD⟩ := riiDuphi n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := regionIISourceGeometry n hn Λ hΛ
  obtain ⟨C,hC,HB⟩ := riiDvphiB_of_inputs n hn Λ hΛ A hA C0 P0 hC0 hP0
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,U0,UD,UG] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hCurve hA34 hA1 P Φ
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,HU UD (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1 : ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have H0 := HC0 c hc uIn hu0 Ω2 r φ hSol hCurve hA34
  have HDu := HD c hc uIn huD Ω2 r φ hSol hCurve hA34 hA1
  obtain ⟨hRI,hRII,hcurve⟩ := HG c hc uIn huG Ω2 r φ hSol
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hRID : regionI c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcne hΛ hq.2.1)⟩
  have hRIIData : regionII c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,(hcurve q.1 ⟨hq.1,hq.2.1⟩).le.trans hq.2.2.1,hq.2.2.2⟩
  have hCRI : curveC c Λ uIn ⊆ regionI c Λ uIn := by
    intro q hq
    obtain ⟨hu,hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hq
    exact ⟨hu.1,hu.2,by rw [hv]; exact (hcurve q.1 hu).le,hv.le⟩
  have hCRII : curveC c Λ uIn ⊆ regionII c Λ uIn := by
    intro q hq
    obtain ⟨hu,hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hq
    exact ⟨hu.1,hu.2,hv.symm.le,by rw [hv]; exact Riixi300.xi_vCurve_neg_of_neg hcne hΛ hu.2⟩
  have hCurveD := Rii283.Xi.hasCurveCData_extension hSol hRI.2.1 hRID hCRI hCurve
  have hCurveRII := curveData_restrict hSol hRII.2.1 hRIIData hCRII hCurveD
  exact HB c hc uIn hu1 Ω2 r φ hRII hCurveRII H0 HDu

end CriticalCollapse.Prio1
