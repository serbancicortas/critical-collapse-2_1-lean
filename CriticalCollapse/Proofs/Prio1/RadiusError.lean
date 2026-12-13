module

public import CriticalCollapse.Proofs.Prio1.SourceGeometry
public import CriticalCollapse.Proofs.Rii283.UniversalBootstrap

@[expose] public section

namespace CriticalCollapse.Prio1

open Set

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1607–1615; RII-MAIN-GAPS §5.3): the source radius remainder
on the actual continuation, derived from the geometric bootstrap bounds. -/
theorem radiusError_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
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
      ∀ p ∈ regionII c Λ uIn, |r p+p.1/2| ≤ C*|p.1|^(c^2+2) := by
  obtain ⟨UP,hUP,C,hC,HP⟩ := Rii283.Universal.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := regionIISourceGeometry n hn Λ hΛ
  refine ⟨min UP UG,lt_min hUP hUG,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hCurve hA34
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_left UP UG],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,min_le_right UP UG],huIn.2⟩
  obtain ⟨hRI,hRII,hcurve⟩ := HG c hc uIn huG Ω2 r φ hSol
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hRID : regionI c Λ uIn ⊆ D := fun p hp =>
    ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcne hΛ hp.2.1)⟩
  have hRIID : regionII c Λ uIn ⊆ D := fun p hp =>
    ⟨hp.1,(hcurve p.1 ⟨hp.1,hp.2.1⟩).le.trans hp.2.2.1,hp.2.2.2⟩
  have hCRI : curveC c Λ uIn ⊆ regionI c Λ uIn := by
    intro q hq
    obtain ⟨hu,hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hq
    exact ⟨hu.1,hu.2,by rw [hv]; exact (hcurve q.1 hu).le,hv.le⟩
  have hDataD := Rii283.Xi.hasCurveCData_extension hSol hRI.2.1 hRID hCRI hCurve
  intro p hp
  have hself : p ∈ Rii283.regionIIUVRect c Λ uIn p.1 p.2 :=
    ⟨hp,le_rfl,(Riixi300.vCurve_le_iff_le_uCurve hcne hΛ hp.2.1 hp.2.2.2).1 hp.2.2.1,
      hp.2.2.1,le_rfl⟩
  have H := HP c hc uIn huP D Ω2 r φ p.1 p.2 hp (fun q hq => hRIID hq.1)
    hSol hDataD (fun q hq => hA34 q hq.1) p hself
  simpa only [neg_div,sub_neg_eq_add] using H.2.2.2.2.2.2.1

end CriticalCollapse.Prio1
