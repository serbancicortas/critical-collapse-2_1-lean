module

public import CriticalCollapse.Proofs.Prio1.SourceEnergy
public import CriticalCollapse.Proofs.Prio1.SourceC0
public import CriticalCollapse.Proofs.Prio1.RadiusError
public import CriticalCollapse.Proofs.RiiOwnerB.IncomingAsymptotic
public import CriticalCollapse.Proofs.RiiOwnerB.IncomingCurveTrace
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarEnergy

@[expose] public section

namespace CriticalCollapse.Prio1

open Set DoubleNull RiiOwnerB

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(a)–(e)): the actual incoming
scalar leading asymptotic at a fixed canonical sign. All source energies,
curve traces, radius ratios and within-domain derivative restrictions are
proved or instantiated internally. Uniformization across signs is separate. -/
theorem incomingScalarAsymptotic (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c ^ 2 = (2 * (n : ℝ) - 1)/(2*n)) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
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
      ∀ p ∈ P, |partialU P Φ p-c/(|p.1|)| ≤ C*|p.1|^(1-alphaC c) := by
  obtain ⟨UC,hUC,C0,hC0,HC⟩ := riiC0B_sourceBootstrap n hn Λ hΛ A hA
  obtain ⟨UE,hUE,HE⟩ := scalarSliceEnergy_source n hn Λ hΛ A hA
  obtain ⟨E,hE,HEc⟩ := HE c hc
  obtain ⟨UG,hUG,HG⟩ := regionIISourceGeometry n hn Λ hΛ
  obtain ⟨UF,hUF,Cr,hCr,HF⟩ := radiusError_source n hn Λ hΛ A hA
  obtain ⟨US,hUS,HS⟩ := Riia291.power_absorb (a := 0) (b := 2) (by norm_num) hC0 (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨K,hK,HK⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) c hc Λ hΛ
  let S := Real.sqrt K*Real.sqrt E
  let T := A+Real.sqrt (Riid288.curveK c Λ)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UE,UG,UF,US] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,2*(S+T+2*Cr),by positivity,?_⟩
  intro uIn huIn Ω2 r φ D hSol hCurve hA34 hA1 P Φ p hp
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith [huIn.1,HU UE (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1,HU UF (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1 : ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have HB := HC c hc uIn huC Ω2 r φ hSol hCurve hA34
  have Henergy := HEc uIn huE Ω2 r φ hSol hCurve hA1
  obtain ⟨hRI,hRII,hcurve⟩ := HG c hc uIn huG Ω2 r φ hSol
  have Hfinal := HF c hc uIn huF Ω2 r φ hSol hCurve hA34
  have hn1 : 1 ≤ n := by omega
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hcn : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith [hcB.2.1],by nlinarith [hcB.2.1]⟩
  let R : ℝ × ℝ → ℝ := fun q => r (Eiib299.chartW n q)
  let b := coordV n (vCurve c Λ p.1)
  let pc : ℝ × ℝ := (p.1,b)
  have hgeo (q : ℝ × ℝ) (hq : q ∈ P) := (SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq
  have hneg (q : ℝ × ℝ) (hq : q ∈ P) : q.1 < 0 ∧ q.2 < 0 := ⟨(hgeo q hq).2.1,(hgeo q hq).2.2.2⟩
  have hX (q : ℝ × ℝ) (hq : q ∈ P) : 0 < |q.1| ∧ |q.1| ≤ 1 ∧ |q.1| ≤ US := by
    rw [abs_of_neg (hneg q hq).1]
    exact ⟨by linarith [(hgeo q hq).2.1],by linarith [(hgeo q hq).1,hu1.1],
      by linarith [(hgeo q hq).1,huIn.1,HU US (by simp)]⟩
  have hseg := regionIIV_vertical hn1 hp
  have hpc : pc ∈ P := hseg.2 b ⟨le_rfl,hseg.1⟩
  have hchart := regionII_source_chart_solution hn1 2 hRII
  have hru (q : ℝ × ℝ) (hq : q ∈ P) : |partialU P R q| ≤ 1 := by
    have hs := HS |q.1| (hX q hq).1 (hX q hq).2.2
    norm_num only [Real.rpow_zero,Real.rpow_two] at hs
    have hr := (HB.1 q hq).2.2.2.2.1
    calc
      _ = |(partialU P R q+1/2)-1/2| := by congr 1; ring
      _ ≤ |partialU P R q+1/2|+|(1/2:ℝ)| := abs_sub _ _
      _ ≤ 1 := by norm_num; linarith
  have hosc := incomingScalar_energy_oscillation hchart hseg.1 (hX p hp).1
    (fun V hV => hseg.2 V hV) (fun V hV => (regionIIV_calculus hn hc hΛ).2 (hseg.2 V hV))
    (fun V hV => (HB.1 _ (hseg.2 V hV)).1.1)
    (fun V hV => hru _ (hseg.2 V hV)) (Henergy p hp)
  have hlen : p.2-b ≤ K*|p.1|^(2-alphaC c) := by
    dsimp [b]
    rw [HK]
    linarith [(hneg p hp).2]
  have hosc' := incoming_energy_power (hX p hp).1 hK.le hE.le hlen hosc
  have hQR : MapsTo (Eiib299.chartW n) P (regionII c Λ uIn) := by
    rintro q ⟨z,hz,rfl⟩
    simpa only [Eiib299.chartW,SmallB151.negPow_coordV hn1 hz.2.2.2.le] using hz
  have hRID : regionI c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,hq.2.2.1,hq.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hq.2.1)⟩
  have hRII : regionII c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1,(hcurve q.1 ⟨hq.1,hq.2.1⟩).le.trans hq.2.2.1,hq.2.2.2⟩
  have hQD : MapsTo (Eiib299.chartW n) P D := fun q hq => hRII (hQR hq)
  have hRawRI : (p.1,vCurve c Λ p.1) ∈ regionI c Λ uIn :=
    ⟨(hgeo p hp).1,(hneg p hp).1,(hcurve _ ⟨(hgeo p hp).1,(hneg p hp).1⟩).le,le_rfl⟩
  have hpcRaw : Eiib299.chartW n pc = (p.1,vCurve c Λ p.1) := by
    refine Prod.ext ?_ ?_
    · rfl
    · exact SmallB151.negPow_coordV hn1
        (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ (hneg p hp).1).le
  have hUpc : partialU P Φ pc = partialU (regionI c Λ uIn) φ (p.1,vCurve c Λ p.1) := by
    rw [(chart_partials (regionIIV_calculus hn hc hΛ).1 (fun q hq => (hneg q hq).2)
      hQD (hSol.2.2.2.2.1.differentiableOn (by norm_num)) hpc).1,hpcRaw]
    exact (Model2.partialU_subset hRID hRI.2.1 hRawRI
      (hSol.2.2.2.2.1.differentiableOn (by norm_num) _ (hRID hRawRI))).symm
  have htrace : |partialU P Φ pc-c/(|p.1|)| ≤ T*|p.1|^(1-alphaC c) := by
    rw [hUpc]
    exact incoming_curve_trace_bound hn hc hΛ hu1 hA.le hCurve ⟨(hgeo p hp).1,(hneg p hp).1⟩
  have hrerr (q : ℝ × ℝ) (hq : q ∈ P) : |R q-|q.1|/2| ≤ Cr*|q.1|^(c^2+2) := by
    have H := Hfinal _ (hQR hq)
    change |r (Eiib299.chartW n q)+q.1/2| ≤ Cr*|q.1|^(c^2+2) at H
    simpa only [abs_of_neg (hneg q hq).1,neg_div,sub_neg_eq_add] using H
  have hdiff : |R pc-R p| ≤ 2*Cr*|p.1|^(c^2+2) := by
    have H := abs_sub_le (R pc) (|p.1|/2) (R p)
    rw [abs_sub_comm (|p.1|/2) (R p)] at H
    exact H.trans (by have Ha := hrerr pc hpc; have Hb := hrerr p hp; dsimp [pc] at Ha; linarith)
  have H := incoming_asymptotic_from_weighted (hX p hp).1 (hX p hp).2.1 (sq_nonneg c)
    (SmallB151.two_sub_alphaC_mem n hn c hc).2.le hcn
    (HB.1 pc hpc).1.1 (HB.1 p hp).1.1 (HB.1 pc hpc).1.2.1 hS hT.le hCr.le
    hdiff (by simpa only [show 2-alphaC c-1 = 1-alphaC c by ring] using htrace) hosc'
  simpa only [show 2-alphaC c-1 = 1-alphaC c by ring] using H

end CriticalCollapse.Prio1
