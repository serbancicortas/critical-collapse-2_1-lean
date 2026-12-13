module

public import CriticalCollapse.Proofs.RrChainD.GRegionIITrace
public import CriticalCollapse.Proofs.RiiOwnerB.LapseVClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.SmoothActualSource
public import CriticalCollapse.Proofs.RiiOwnerB.SourceChartSolution
public import CriticalCollapse.Proofs.RiiOwnerC.ClosedLapseSecond

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RiiOwnerB

/-- STRIP2-CLOSE §3.1 and §4.4. The landed Region II lapse estimates
supply the first and second outgoing background lapse data on the
closed Region II portion, with their derivatives taken on the full cone. -/
theorem strip2G_regionIILowerLapseCone (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → ∀ uIn ∈ Ico (-U) 0,
      ∀ {uEnd eps vC VC V0 : ℝ}
        {D : NonCollapsingInteriorData uEnd eps Λ}
        (E : NonCollapsingExteriorData D vC VC V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
      ∀ {mid : ℝ}, VC ≤ mid → mid < 0 → 0 ≤ V0 →
      (∀ V ∈ Ico mid 0, (uEnd,V) ∈ regionIIV n c Λ uIn) →
      (∀ V ∈ Ico mid 0, E.OmegaSq (uEnd,V) =
        (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (uEnd,V))) →
      ∀ V ∈ Icc mid 0,
      let L := fun x => Real.log (E.OmegaSq (uEnd,x))
      |iteratedDerivWithin 1 L (Icc VC V0) V| ≤
        C*(|uEnd|^(c^2+1)+|V|^((n : ℝ)-1-(n : ℝ)/(c^2+2))) ∧
      |iteratedDerivWithin 2 L (Icc VC V0) V| ≤
        C*(|uEnd|^(2*c^2+2)+|V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))) := by
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := lapseFirstDerivativeV_of_centerData n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := RiiOwnerC.mainPropositionRegionII_lapseSecondDerivatives n hn Λ hΛ
  obtain ⟨US,hUS,HS⟩ := smooth3_of_centerData n hn Λ hΛ
  obtain ⟨UG,hUG,HG⟩ := globalBootstrap_of_centerData n hn Λ hΛ A hA
  let q := (2*(n : ℝ)-1)/(2*(n : ℝ))
  let K := (4 : ℝ)^(-2-1/(2*q))*|Λ|^(1/q)
  let C := max C1 C2*(1+K^(1/(2*(q+2))))
  let U := min U1 (min U2 (min US UG))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hK : 0 < K := by dsimp [K]; have := abs_pos.mpr hΛ.ne; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U,lt_min hU1 (lt_min hU2 (lt_min hUS hUG)),C,hC,?_⟩
  intro c hc uIn huIn uEnd eps vC VC V0 D E S hSol hData hCurve mid hleft hmid hV0 hseg hsource
  have cut {Z : ℝ} (hz : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨by linarith only [huIn.1,hz],huIn.2⟩
  have hSol3 := HS c hc uIn (cut ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))) D.OmegaSq D.radius D.phi hSol hData
  have hGeo := HG c hc uIn (cut ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))) D.OmegaSq D.radius D.phi hSol hData hCurve
  have hFirst := H1 c hc uIn (cut (min_le_left _ _)) D.OmegaSq D.radius D.phi hSol hData hCurve
  have hSecond := H2 c hc uIn (cut ((min_le_right _ _).trans (min_le_left _ _)))
    D.OmegaSq D.radius D.phi hSol hData
  let P := regionIIV n c Λ uIn
  let O := fun p : ℝ × ℝ =>
    (2*(n : ℝ)*|p.2|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n p)
  let L := fun x => Real.log (E.OmegaSq (uEnd,x))
  let T := |uEnd|
  have hRiiS : regionII c Λ uIn ⊆ S := fun p hp =>
    ⟨hp.1,(hGeo.2.2.2.1 p.1 ⟨hp.1,hp.2.1⟩).le.trans hp.2.2.1,hp.2.2.2⟩
  have hRii := Model2.isDoubleNullSolution_mono hSol3 hRiiS hGeo.2.2.1.2.1
  have hChart := regionII_source_chart_solution hn1 3 hRii
  have hLog : ContDiffOn ℝ 3 (fun p => Real.log (O p)) P :=
    hChart.2.2.1.log (fun p hp => (hChart.2.2.2.2.2.1 p hp).ne')
  have hPath : ContDiffOn ℝ 3 (fun x : ℝ => (uEnd,x)) (Icc VC V0) := by fun_prop
  have hCone : ContDiffOn ℝ 3 L (Icc VC V0) := (E.solution.2.2.1.comp hPath E.cone).log
    (fun x hx => (E.solution.2.2.2.2.2.1 _ (E.cone x hx)).ne')
  have hTrace : ∀ V ∈ Ico mid 0, L V = Real.log (O (uEnd,V)) :=
    fun V hV => congrArg Real.log (hsource V hV)
  have hCoeff : ∀ {B : ℝ}, 0 ≤ B → B ≤ max C1 C2 →
      ∀ V ∈ Ico mid 0, ∀ a j : ℝ,
      B*(T^a+|V|^j*|uCurve c Λ (-|V|^(2*n))|^(-(1 : ℝ)/2)) ≤
        C*(T^a+|V|^(j-(n : ℝ)/(c^2+2))) := by
    intro B hB hBC V hV a j
    have hW : 0 < |V| := abs_pos.mpr hV.2.ne
    rw [strip2G_curveInverseSqrt hn hc hΛ (hseg V hV)]
    have hQ : 0 ≤ K^(1/(2*(q+2))) := by positivity
    have hBT : B ≤ C := by
      exact hBC.trans (le_mul_of_one_le_right (hB.trans hBC) (by linarith only [hQ]))
    have hBK : B*K^(1/(2*(q+2))) ≤ C := by
      calc
        _ ≤ max C1 C2*K^(1/(2*(q+2))) := mul_le_mul_of_nonneg_right hBC hQ
        _ ≤ C := by dsimp only [C]; linarith only [hB.trans hBC]
    calc
      _ = B*T^a+(B*K^(1/(2*(q+2))))*|V|^(j-(n : ℝ)/(c^2+2)) := by
        rw [sub_eq_add_neg j,Real.rpow_add hW,neg_div]
        ring
      _ ≤ C*T^a+C*|V|^(j-(n : ℝ)/(c^2+2)) :=
        add_le_add (mul_le_mul_of_nonneg_right hBT (by positivity))
          (mul_le_mul_of_nonneg_right hBK (by positivity))
      _ = _ := by ring
  have hExp : 0 ≤ (n : ℝ)-2-(n : ℝ)/(c^2+2) := by
    have hc0 := (Phia285.canonicalParameter_bounds hn hc).1
    have h := mul_nonneg (show 0 ≤ (n : ℝ)-4 by linarith) (show 0 ≤ c^2+1 by positivity)
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith only [h,hc0]
  have hWeight (b e : ℝ) (he : 0 ≤ e) :
      ContinuousOn (fun V : ℝ => C*(T^b+|V|^e)) (Icc mid 0) :=
    (continuous_const.mul (continuous_const.add
      (continuous_abs.rpow_const (fun _ => Or.inr he)))).continuousOn
  have b1 (V : ℝ) (hV : V ∈ Ico mid 0) :
      |((partialV P)^[1] (fun p => Real.log (O p))) (uEnd,V)| ≤
        C*(T^(c^2+1)+|V|^((n : ℝ)-1-(n : ℝ)/(c^2+2))) := by
    have H := hFirst.2.2.1 _ (hseg V hV)
    have H' := (le_add_of_nonneg_right (abs_nonneg _)).trans H
    rw [← neg_div] at H'
    exact H'.trans (hCoeff hC1.le (le_max_left _ _) V hV (c^2+1) ((n : ℝ)-1))
  have b2 (V : ℝ) (hV : V ∈ Ico mid 0) :
      |((partialV P)^[2] (fun p => Real.log (O p))) (uEnd,V)| ≤
        C*(T^(2*c^2+2)+|V|^((n : ℝ)-2-(n : ℝ)/(c^2+2))) := by
    have H := (hSecond.2.1 _ (hseg V hV)).2.2
    exact H.trans (hCoeff hC2.le (le_max_right _ _) V hV (2*c^2+2) ((n : ℝ)-2))
  intro V hV
  exact ⟨strip2G_regionIITraceBound hleft hmid hV0 hChart.2.1 hLog hCone
      (by norm_num) hseg hTrace (hWeight _ _ (by linarith only [hExp])) b1 V hV,
    strip2G_regionIITraceBound hleft hmid hV0 hChart.2.1 hLog hCone
      (by norm_num) hseg hTrace (hWeight _ _ hExp) b2 V hV⟩

end CriticalCollapse.RrChainD
