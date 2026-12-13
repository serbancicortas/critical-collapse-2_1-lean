module

public import CriticalCollapse.Proofs.B0ChainA.H1SourceProfile
public import CriticalCollapse.Proofs.RiiOwnerC.TopJets

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 Elem
open scoped ContDiff

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.284): the actual
global centre-data solution has a continuous scalar trace with a uniform
logarithmic error. The entire low-order source conclusions are instantiated
internally. Finite-prefix energy suffices, so third derivatives and the full
IN41 envelope are not premises. The standing datum precedes every cutoff. -/
theorem h1_actual_trace (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ Cφ > 0, ∀ uIn ∈ Ico (-U) 0,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ →
      HasCurveCData (b0c n) Λ uIn (CriticalCollapse.regionI (b0c n) Λ uIn) A Ω r φ →
      let P := regionIIV n (b0c n) Λ uIn
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      ∃ F : ℝ × ℝ → ℝ,
        ContinuousOn F (P ∪ coneC0Minus uIn) ∧ EqOn F Φ P ∧
        (∀ p ∈ P ∪ coneC0Minus uIn,
          |F p+b0c n*Real.log (-p.1)| ≤ Cφ) ∧
        ∀ u ∈ Ico uIn 0, |uIn| ≤ Real.exp (-2*Cφ/b0c n) →
          b0c n/2*|Real.log (-u)| ≤ |F (u,0)| ∧
          |F (u,0)| ≤ 3*b0c n/2*|Real.log (-u)| := by
  have hc : b0c n^2 = (2*(n:ℝ)-1)/(2*n) := by
    rw [b0Par_c_sq n hn]
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    field_simp
  obtain ⟨UG,hUG,HG⟩ := RiiOwnerB.globalBootstrap_of_centerData n hn Λ hΛ A hA
  obtain ⟨UE,hUE,HE⟩ := RiiOwnerB.scalar_slice_energy_of_centerData n hn Λ hΛ A hA
  obtain ⟨E,hE,hEnergy⟩ := HE (b0c n) hc
  obtain ⟨UF,hUF,B,hB,HF⟩ := RiiOwnerB.dVPhiFirstDerivatives_of_centerData n hn Λ hΛ A hA
  let M := b0K n Λ^(1/(2*(n:ℝ)))
  let Cφ := A+2*b0c n*Real.log 2+(E+M)/2+1
  have hM : 0 ≤ M := Real.rpow_nonneg (b0K_pos n hΛ).le _
  have hcpos := b0Par_c_pos n hn
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hCφ : 0 < Cφ := by dsimp only [Cφ]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UG,UE,UF] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,Cφ,hCφ,?_⟩
  intro uIn huIn Ω r φ hSol hData hCurve P Φ
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith [huIn.1,HU UE (by simp)],huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1,HU UF (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1 : ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  obtain ⟨_,_,hSolII,hgap,_⟩ := HG (b0c n) hc uIn huG Ω r φ hSol hData hCurve
  have hSolV := RiiOwnerB.regionII_source_chart_solution (by omega : 1 ≤ n) 2 hSolII
  have hΦ : ContDiffOn ℝ 2 Φ P := hSolV.2.2.2.2.1
  have hPU : UniqueDiffOn ℝ P := hSolV.2.1
  have hVΦ : ContDiffOn ℝ 1 (partialV P Φ) P := Calc.contDiffOn_partialV hPU hΦ
  have hEΦ := hEnergy uIn huE Ω r φ hSol hData hCurve
  have hFirst := HF (b0c n) hc uIn huF Ω r φ hSol hData hCurve
  obtain ⟨B₀,H₀,hB₀,eB₀,_,_⟩ := hFirst.2.2
  obtain ⟨F,hF,eF⟩ := RiiOwnerC.primitive_extension hn hc hΛ
    (hΦ.differentiableOn (by norm_num)) ⟨B₀,hB₀,eB₀⟩
  have hcurveB := h1_curve_profile hn hA hCurve hgap hΛ hu1
  have hprofile : ∀ p ∈ P, |Φ p+b0c n*Real.log (-p.1)| ≤ Cφ := by
    intro p hp
    have hgeo := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) (b0c n) Λ uIn p).1 hp
    have hX1 : |p.1| ≤ 1 := by rw [abs_of_neg hgeo.2.1]; linarith [hu1.1,hgeo.1]
    let a := coordV n (vCurve (b0c n) Λ p.1)
    have ha : a ≤ p.2 := hgeo.2.2.1
    have hseg : MapsTo (fun W => (p.1,W)) (Icc a p.2) P :=
      fun W hW => (RiiOwnerB.regionIIV_vertical (by omega : 1 ≤ n) hp).2 W hW
    have he : (∫ W in a..p.2, (partialV P Φ (p.1,W))^2) ≤ E :=
      (hEΦ p hp).trans (by
        simpa only [mul_one,alphaC,b0alpha] using mul_le_mul_of_nonneg_left
          (Real.rpow_le_one (abs_nonneg _) hX1 (b0Par_two_sub_alpha n hn).2.1.le) hE.le)
    have hosc : |Φ p-Φ (p.1,a)| ≤ (E+M)/2 := by
      by_cases hlt : a < p.2
      · have hlen : p.2-a ≤ M := by
          have hm := B0x287.h1_matchingLength (n := n) hΛ hX1
          rw [(hyp51_frozen_chart hn Λ uIn).2 p.1] at hm
          change -a ≤ M at hm
          linarith [hgeo.2.2.2]
        have H := h1_prefix_oscillation hlt hlen
          (hΦ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hseg)
          (hVΦ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hseg)
          (fun W hW =>
            (Rii283.vertical_slice_hasDerivWithinAt (hΦ.differentiableOn (by norm_num))
              hseg ⟨hW.1.le,hW.2.le⟩).hasDerivAt (Icc_mem_nhds hW.1 hW.2)) he
        exact H
      · have heq : a = p.2 := le_antisymm ha (le_of_not_gt hlt)
        rw [heq,Prod.mk.eta,sub_self,abs_zero]
        positivity
    have hinv : Eiib299.chartW n (p.1,a) = (p.1,vCurve (b0c n) Λ p.1) := by
      have hv : vCurve (b0c n) Λ p.1 ≤ 0 := by
        rw [← hyp51_frozen_curve hn]
        exact (b0vC_neg n hΛ hgeo.2.1).le
      simp only [Eiib299.chartW,a,SmallB151.negPow_coordV (by omega : 1 ≤ n) hv]
    have hcurveP : |Φ (p.1,a)+b0c n*Real.log (-p.1)| ≤ A+2*b0c n*Real.log 2 := by
      dsimp only [Φ]
      rw [hinv]
      exact hcurveB p.1 ⟨hgeo.1,hgeo.2.1⟩
    have habs := abs_add_le (Φ p-Φ (p.1,a)) (Φ (p.1,a)+b0c n*Real.log (-p.1))
    have hid : Φ p-Φ (p.1,a)+(Φ (p.1,a)+b0c n*Real.log (-p.1)) =
        Φ p+b0c n*Real.log (-p.1) := by ring
    rw [hid] at habs
    dsimp only [Cφ]
    linarith
  have hneg : ∀ p ∈ P ∪ coneC0Minus uIn, p.1 < 0 := by
    intro p hp
    rcases hp with hp | hp
    · exact ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) (b0c n) Λ uIn p).1 hp).2.1
    · exact hp.2.1
  have hlog : ContinuousOn (fun p : ℝ × ℝ => Real.log (-p.1)) (P ∪ coneC0Minus uIn) :=
    continuous_fst.neg.continuousOn.log (fun p hp => neg_ne_zero.mpr (hneg p hp).ne)
  have hclosed : ∀ p ∈ P ∪ coneC0Minus uIn,
      |F p+b0c n*Real.log (-p.1)| ≤ Cφ := RiiOwnerB.regionII_boundary_le hn hc hΛ
    (hF.add (hlog.const_mul (b0c n))).abs continuousOn_const (by
      intro p hp
      rw [eF hp]
      exact hprofile p hp)
  refine ⟨F,hF,eF,hclosed,?_⟩
  intro u hu hsmall
  exact B0x287.h1_threshold hcpos hCφ.le huIn.2 hsmall
    (fun t ht => hclosed (t,0) (Or.inr ⟨ht.1,ht.2,rfl⟩)) u hu

end CriticalCollapse.B0ChainA
