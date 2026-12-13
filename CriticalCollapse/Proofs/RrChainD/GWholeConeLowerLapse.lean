module

public import CriticalCollapse.Proofs.RrChainD.GOverlapCone
public import CriticalCollapse.Proofs.RrChainD.GSourceConeSplit
public import CriticalCollapse.Proofs.RrChainD.GSourceWidth
public import CriticalCollapse.Proofs.RrChainD.GRegionIILowerLapse

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem GammaCe RiiOwnerB Rrx294

/-- STRIP2-CLOSE §§3.1–3.3, the first two background lapse data on the whole
closed negative outgoing cone. The Region I and Region II estimates
identify their derivatives with the same whole-cone derivative, including
the matching endpoint. The data-on-C constant is standing before the
common cutoffs, and the upper width comes from the actual chart. -/
theorem strip2G_wholeConeLowerLapse (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, ∃ C > 0, ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → ∀ uIn ∈ Ico (-U) 0,
      ∀ eps ∈ Ioc (0 : ℝ) epsB, uIn ≤ uEps eps → ∀ V0 : ℝ, 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps) (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
        let L := fun x => Real.log (E.OmegaSq (uEps eps,x))
        let I := Icc (epsilonVSeam n c Λ eps) V0
        |iteratedDerivWithin 1 L I V| ≤
          C*(|uEps eps|^(c^2+1)+|V|^((n : ℝ)-1-(n : ℝ)/(c^2+2))) ∧
        |iteratedDerivWithin 2 L I V| ≤
          C*(|uEps eps|^(2*c^2+2)+|V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))) := by
  obtain ⟨UW,hUW,hUW1,epsW,hepsW,hepsW1,B,hB,K,hK,HW⟩ := strip2G_actualWidth n hn Λ hΛ
  obtain ⟨UI,hUI,CI,hCI,HI⟩ := strip2G_regionILapseCone n hn Λ hΛ K hK
  obtain ⟨UII,hUII,CII,hCII,HII⟩ := strip2G_regionIILowerLapseCone n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  let U := min UW (min UG (min UI UII))
  let epsG := 1/(16*(1+|Real.log (|Λ|)/Real.log 4|))
  let epsB := min epsW epsG
  let C := max CI CII
  have hC : 0 < C := hCI.trans_le (le_max_left _ _)
  have hU : 0 < U := lt_min hUW (lt_min hUG (lt_min hUI hUII))
  have hepsG : 0 < epsG := by dsimp [epsG]; positivity
  refine ⟨U,hU,(min_le_left _ _).trans hUW1,epsB,lt_min hepsW hepsG,C,hC,?_⟩
  intro c hc uIn huIn eps heps huInE V0 hV0 D E S hSol hData hCurve hRadius hLapse V hV
  have cut {Z : ℝ} (hZ : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨by linarith only [huIn.1,hZ],huIn.2⟩
  have heW : eps ≤ epsW := heps.2.trans (min_le_left _ _)
  have heG : eps ≤ epsG := heps.2.trans (min_le_right _ _)
  have Hwidth := HW c eps uIn V0 hc heps.1 heW (cut (min_le_left _ _)) huInE hV0
    D E hSol hData hRadius hLapse
  have Hgeo := HG c hc uIn (cut ((min_le_right _ _).trans (min_le_left _ _)))
    D.OmegaSq D.radius D.phi hSol hData hCurve
  obtain ⟨hleft,hmid,hregI,hregII⟩ :=
    strip2G_actualConeSplit hn hc hΛ heps.1 (heW.trans hepsW1) heG huInE E
  let mid := coordV n (vCurve c Λ (uEps eps))
  have hchart (x : ℝ) (hx : x < 0) :
      Eiib299.chartW n (uEps eps,x) = (uEps eps,inverseOutgoingChart n x) := by
    simp only [Eiib299.chartW,inverseOutgoingChart,abs_of_neg hx]
  have hRegI := HI c hc uIn (cut ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))) E Hgeo.1 Hgeo.2.1
    hleft hmid (Icc_subset_Icc le_rfl (hmid.le.trans hV0)) hregI (by
      intro x hx
      have hx0 := hx.2.trans_lt hmid
      simpa only [hchart x hx0] using hLapse x ⟨hx.1,hx0.le⟩ hx0)
  have hRegII := HII c hc uIn (cut ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))) E hSol hData hCurve hleft.le hmid hV0
    hregII (fun x hx => hLapse x ⟨hleft.le.trans hx.1,hx.2.le⟩ hx.2)
  intro L I
  have lift {x b d B : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hBC : B ≤ C)
      (hx : x ≤ B*d) : x ≤ C*(b+d) :=
    hx.trans ((mul_le_mul_of_nonneg_right hBC hd).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb) hC.le))
  by_cases hVmid : V ≤ mid
  · have H := hRegI V ⟨hV.1,hVmid⟩ (Hwidth.2.2.2.2 V hV).2.2.1
    exact ⟨lift (by positivity) (by positivity) (le_max_left _ _) H.1,
      lift (by positivity) (by positivity) (le_max_left _ _) H.2.1⟩
  · have H := hRegII V ⟨le_of_not_ge hVmid,hV.2⟩
    exact ⟨H.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      H.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end CriticalCollapse.RrChainD
