module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripSourceTraces
public import CriticalCollapse.Proofs.EpsChainB.FirstStripResidualIntegral

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.1 (T4), arXiv v1 L.1516–1531 and L.1643: all three physical
approximate-scalar inputs follow from one supplied Region I solution
and its complete source curve data. The numerical matching traces,
their regularity and every approximate derivative/residual bound are
derived internally. A remains standing before the uniform cutoffs. -/
theorem firstStrip_approximateInputs_of_curveData
    (n c Λ A : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*n))
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E > 0, ∃ B > 0,
      ∀ eps ∈ Icc (0:ℝ) E,
      let ce := cEps c eps
      let m := 1/(2*(1-ce^2))
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI ce Λ uIn
      IsDoubleNullSolution 2 Λ RI Ω r φ → HasCurveCData ce Λ uIn RI A Ω r φ →
      let θC := fun v => Real.sqrt (r (uCurve ce Λ v,v)) *
        partialV RI φ (uCurve ce Λ v,v) / partialV RI r (uCurve ce Λ v,v)
      let φC := fun u => φ (u,vCurve ce Λ u)
      let R := regionII ce Λ uIn
      let Φ := phiA ce Λ θC φC
      ∀ p ∈ R,
      let V := negativePowerChart (1-ce^2) p.2
      |partialV R Φ p| ≤ B*(|p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ)) ∧
      |partialU R Φ p| ≤ B*|p.1|⁻¹ ∧
      |p.1| * |V|^(4*m-2) *
        (2*partialU R (partialV R Φ) p +
          (-p.1/2)⁻¹ * (-(1/2)) * partialV R Φ p +
          (-p.1/2)⁻¹ * dvRA ce Λ p * partialU R Φ p)^2 ≤
        B*(|p.1|^(2-2*alphaC ce)*|V|^(2*m-2)+|p.1|^(2*ce^2+1)) := by
  have hn0 : 0 < n := by linarith
  have hc1 : c^2 < 1 := by
    rw [hc]
    linarith only [one_div_pos.mpr (show 0 < 2*n by positivity)]
  obtain ⟨UT,hUT,ET,hET,L,hL,HT⟩ := firstStrip_sourceTraces_uniform n Λ A hn hΛ hA
  obtain ⟨EW,hEW,hEW1,HW⟩ := firstStrip_perturbedIndexWindow n hn
  obtain ⟨D,hD,HD⟩ := firstStrip_approximateScalarPhysical_uniform c Λ 3 hc1 hΛ (by norm_num)
  obtain ⟨UI,hUI,I,hI,HI⟩ := firstStrip_approximateIncoming_uniform c Λ 3 L hc1 hΛ (by norm_num) hL.le
  obtain ⟨UF,hUF,F,hF,HF⟩ := firstStrip_approximateResidualWeight_uniform c Λ 3 L hc1 hΛ (by norm_num) hL.le
  let U := min UT (min UI (min UF 1))
  let E := min ET EW
  let B := D+I+F
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨U,lt_min hUT (lt_min hUI (lt_min hUF one_pos)),E,lt_min hET hEW,B,hB,?_⟩
  intro eps heps ce m uIn huIn Ω r φ RI hsol hdata θC φC R Φ p hp V
  have heT : eps ∈ Icc (0:ℝ) ET := ⟨heps.1,heps.2.trans (min_le_left _ _)⟩
  have heW : eps ∈ Icc (0:ℝ) EW := ⟨heps.1,heps.2.trans (min_le_right _ _)⟩
  have he1 : eps ∈ Icc (0:ℝ) 1 := ⟨heps.1,heW.2.trans hEW1⟩
  have ha := (HW c hc eps heW).1
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,min_le_left UT (min UI (min UF 1))],huIn.2⟩
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,min_le_right UT (min UI (min UF 1)),min_le_left UI (min UF 1)],huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1,min_le_right UT (min UI (min UF 1)),min_le_right UI (min UF 1),min_le_left UF 1],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,min_le_right UT (min UI (min UF 1)),min_le_right UI (min UF 1),min_le_right UF 1],huIn.2⟩
  obtain ⟨hθ,hφ,hθdata,hφdata⟩ := HT c hc eps heT uIn huT Ω r φ hsol hdata
  have hDv := (HD eps he1 ha uIn hu1 θC φC hθ (hφ.of_le (by norm_num)) hθdata).2 p hp
  have hDu := HI eps he1 ha uIn huI θC φC hθ hφ hθdata hφdata p hp
  have hFa := HF eps he1 ha uIn huF θC φC hθ hφ hθdata hφdata p hp
  exact ⟨hDv.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)),
    hDu.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)),
    hFa.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))⟩

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.2, row 3 (arXiv v1 L.1702): the actual approximate residual
has its curved squared double-integral estimate from the complete
source data, without separate matching-trace, regularity or residual
inputs. The supplied solution is the same one used to construct phi_a. -/
theorem firstStrip_approximateResidualIntegral_of_curveData
    (n c Λ A : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*n))
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E > 0, ∃ B > 0,
      ∀ eps ∈ Icc (0:ℝ) E,
      let ce := cEps c eps
      let a := ce^2
      let m := 1/(2*(1-a))
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI ce Λ uIn
      IsDoubleNullSolution 2 Λ RI Ω r φ → HasCurveCData ce Λ uIn RI A Ω r φ →
      let θC := fun v => Real.sqrt (r (uCurve ce Λ v,v)) *
        partialV RI φ (uCurve ce Λ v,v) / partialV RI r (uCurve ce Λ v,v)
      let φC := fun u => φ (u,vCurve ce Λ u)
      let R := regionII ce Λ uIn
      let Φ := phiA ce Λ θC φC
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart (1-a)⁻¹ q.2)
      let F := fun q : ℝ × ℝ =>
        2 * partialU R (partialV R Φ) (w q) +
          (-(w q).1/2)⁻¹ * (-(1/2)) * partialV R Φ (w q) +
          (-(w q).1/2)⁻¹ * dvRA ce Λ (w q) * partialU R Φ (w q)
      ∀ u uR V : ℝ, uIn ≤ u → u ≤ uR → uR < 0 →
      negativePowerChart (1-a) (vCurve ce Λ uR) = V →
      (∫ t in u..uR,
        ∫ W in negativePowerChart (1-a) (vCurve ce Λ t)..V,
          |t| * |W|^(4*m-2) * F (t,W)^2) ≤
            B * |u|^(2+(4*m-1)/(4*m^2)) := by
  obtain ⟨UT,hUT,ET,hET,L,hL,HT⟩ := firstStrip_sourceTraces_uniform n Λ A hn hΛ hA
  obtain ⟨UP,hUP,EP,hEP,B,hB,HP⟩ :=
    firstStrip_approximateResidualIntegral_uniform n c Λ 3 L hn hc hΛ (by norm_num) hL.le
  refine ⟨min UT UP,lt_min hUT hUP,min ET EP,lt_min hET hEP,B,hB,?_⟩
  intro eps heps ce a m uIn huIn Ω r φ RI hsol hdata θC φC R Φ w F
  have heT : eps ∈ Icc (0:ℝ) ET := ⟨heps.1,heps.2.trans (min_le_left _ _)⟩
  have heP : eps ∈ Icc (0:ℝ) EP := ⟨heps.1,heps.2.trans (min_le_right _ _)⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,min_le_left UT UP],huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,min_le_right UT UP],huIn.2⟩
  obtain ⟨hθ,hφ,hθdata,hφdata⟩ := HT c hc eps heT uIn huT Ω r φ hsol hdata
  exact HP eps heP uIn huP θC φC hθ hφ hθdata hφdata

end CriticalCollapse.EpsChainB
