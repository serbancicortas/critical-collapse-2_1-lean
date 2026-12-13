module

public import CriticalCollapse.Proofs.RrChainB.AdmissibleRange
public import CriticalCollapse.Proofs.RrChainB.CentreActualRegion

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem Ri211 RiEps DoubleNull

/-- Graph node RR-63-DC2-J (RR-63D-C2 §2.1–2.2 and Remark 2.2):
all radius/scalar centre jets and the complete C3 difference cancellation
hold on the prescribed source epsilon range. The qualitative C3 solution
and full centre-data predicates are the source C3-bg/C3-eps hypotheses.
The initial-time cutoff is fixed before epsRR, the cone, epsilon and fields;
there is no additional epsilon cutoff. No solution-existence conclusion
is needed or asserted by this qualitative centre-jet node. -/
theorem rr63Dc2J_fullAdmissibleRange {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1/2 ∧ ∀ epsRR c uIn eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn ∈ Ico (-U) 0 → eps ∈ Ioo 0 (min epsRR (eps1 uIn)) →
      ∀ O r phi OE rE phiE : ℝ × ℝ → ℝ,
      let D0 := regionK (c^2) (curveCoeffEps c Λ 0/4) uIn
      let D := regionIEps uIn (uEps eps) c Λ eps
      IsDoubleNullSolution 3 Λ D0 O r phi →
      HasCenterData D0 (fun s => -c*Real.log (-s)) O r phi →
      IsDoubleNullSolution 3 Λ D OE rE phiE →
      HasCenterData D (fun s => -((1-eps)*c)*Real.log (-s)) OE rE phiE →
      ContDiffOn ℝ 3 (scalarDifference phi phiE eps) D ∧
      ∀ s ∈ Icc uIn (uEps eps),
        let g := fun t => phiE (t,t)
        let g2 := derivWithin (derivWithin g (Icc uIn (uEps eps)))
          (Icc uIn (uEps eps)) s
        partialU D rE (s,s) = -1/2 ∧
        partialU D (partialV D rE) (s,s) = 0 ∧
        partialV D (partialV D rE) (s,s) = 0 ∧
        partialU D (partialU D rE) (s,s) = 0 ∧
        partialU D phiE (s,s) = partialV D phiE (s,s) ∧
        partialU D (partialV D phiE) (s,s) = g2/8 ∧
        partialV D (partialV D phiE) (s,s) = 3*g2/8 ∧
        partialU D (partialU D phiE) (s,s) = 3*g2/8 ∧
        ∀ i j : ℕ, i+j ≤ 3 →
          (partialU D)^[i] ((partialV D)^[j] (scalarDifference phi phiE eps)) (s,s) = 0 := by
  obtain ⟨UJ,hUJ,eJ,heJ,HJ⟩ := rr63Dc2J_actualRegion hn hΛ
  obtain ⟨UR,hUR,hURhalf,HR⟩ := rr_admissibleRange heJ
  refine ⟨min UJ UR,lt_min hUJ hUR,(min_le_right _ _).trans hURhalf,?_⟩
  intro epsRR c uIn eps hc hu he O r phi OE rE phiE D0 D hs hd hsE hdE
  have huJ : uIn ∈ Ico (-UJ) 0 :=
    ⟨by linarith only [hu.1,min_le_left UJ UR],hu.2⟩
  have huR : uIn ∈ Ico (-UR) 0 :=
    ⟨by linarith only [hu.1,min_le_right UJ UR],hu.2⟩
  have he1 : eps < eps1 uIn := he.2.trans_le (min_le_right _ _)
  have heJ' : eps ∈ Ioo 0 (min eJ (eps1 uIn)) :=
    ⟨he.1,lt_min (HR uIn eps huR he.1 he1) he1⟩
  exact HJ c uIn eps hc huJ heJ' O r phi OE rE phiE hs hd hsE hdE

end CriticalCollapse.RrChainB
