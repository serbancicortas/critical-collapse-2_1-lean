module

public import CriticalCollapse.Proofs.Prio1.SourceGeometry
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarSliceEnergy
public import CriticalCollapse.Proofs.RiiOwnerB.SourceChartSolution
public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds
public import CriticalCollapse.Proofs.RiiOwnerB.SourceMajorants
public import CriticalCollapse.Proofs.RiiOwnerA.ScalarBounds
public import CriticalCollapse.Proofs.RiiOwnerA.ApproxRegularity

@[expose] public section

namespace CriticalCollapse.Prio1

open Set MeasureTheory DoubleNull Riia291 RiiOwnerB

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(b), equation (5.2)): the
source scalar has a uniform finite-slice energy bound with
power 2-alpha. The source A1 and approximate-scalar estimates are
instantiated on the full fixed chart carrier. Only the source A1 bound is assumed; no centre datum is required. -/
theorem scalarSliceEnergy_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∃ E > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ p ∈ regionII c Λ uIn,
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φa := phiA c Λ θC (fun u => φ (u,vCurve c Λ u))
        RiiOwnerA.bootstrapQII n c Λ D (regionIIV n c Λ uIn) Ω2 r φ φa 0 p ≤ 1) →
      let P := regionIIV n c Λ uIn
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      ∀ p ∈ P, (∫ V in coordV n (vCurve c Λ p.1)..p.2, partialV P Φ (p.1,V) ^ 2) ≤
        E * |p.1| ^ (2 - alphaC c) := by
  obtain ⟨UG,hUG,HG⟩ := regionIISourceGeometry n hn Λ hΛ
  obtain ⟨US,hUS,C,hC,HS⟩ := RiiOwnerA.scalar_leading_bounds n hn Λ hΛ A hA
  obtain ⟨UA,hUA,HA⟩ := RiiOwnerA.approximate_field_contDiff n hn Λ hΛ A hA
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UG,US,UA] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,?_⟩
  intro c hc
  obtain ⟨K,hK,HK⟩ := SmallB151.VC_eq_neg n (by omega : 1 ≤ n) c hc Λ hΛ
  let β := 2 - alphaC c
  let E := 2 + 2 * C ^ 2 * K ^ (2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 1)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨E,hE,?_⟩
  intro uIn huIn Ω2 r φ D hSol hCurve hA1 P Φ p hp
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,HU US (by simp)],huIn.2⟩
  have huA : uIn ∈ Ico (-UA) 0 := ⟨by linarith [huIn.1,HU UA (by simp)],huIn.2⟩
  have hu1 : -1 ≤ uIn := by linarith [huIn.1,HU 1 (by simp)]
  obtain ⟨hRI,hRII,_⟩ := HG c hc uIn huG Ω2 r φ hSol
  let RI := regionI c Λ uIn
  let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
    partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
  let φa := phiA c Λ θC (fun u => φ (u,vCurve c Λ u))
  let Φa : ℝ × ℝ → ℝ := fun q => φa (Eiib299.chartW n q)
  let ψ : ℝ × ℝ → ℝ := fun q => Φ q - Φa q
  have hn1 : 1 ≤ n := by omega
  have hP : UniqueDiffOn ℝ P := (regionIIV_calculus hn hc hΛ).1
  have hneg (q : ℝ × ℝ) (hq : q ∈ P) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq).2.2.2
  have hQR : MapsTo (Eiib299.chartW n) P (regionII c Λ uIn) := by
    rintro q ⟨z,hz,rfl⟩
    simpa only [Eiib299.chartW,SmallB151.negPow_coordV hn1 hz.2.2.2.le] using hz
  have hφa : ContDiffOn ℝ 2 φa (regionII c Λ uIn) := HA c hc uIn huA Ω2 r φ hRI hCurve
  have hchart := regionII_source_chart_solution hn1 2 hRII
  have hw : ContDiffOn ℝ 2 (Eiib299.chartW n) P := by
    have H : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => (q.1,-(-q.2) ^ (2*n))) P :=
      contDiffOn_fst.prodMk ((contDiffOn_snd.neg.pow _).neg)
    exact H.congr (fun q hq => by simp only [Eiib299.chartW,abs_of_neg (hneg q hq)])
  have hΦa : ContDiffOn ℝ 2 Φa P := hφa.comp hw hQR
  have hΦ : ContDiffOn ℝ 2 Φ P := hchart.2.2.2.2.1
  have heψ (q : ℝ × ℝ) (hq : q ∈ P) : partialV P ψ q = partialV P Φ q - partialV P Φa q :=
    partialV_sub (hP q hq) (hΦ.differentiableOn (by norm_num) q hq)
      (hΦa.differentiableOn (by norm_num) q hq)
  have happrox (q : ℝ × ℝ) (hq : q ∈ P) :
      |partialV P Φa q| ≤ C * |q.1| ^ (-(1 / 2) : ℝ) * |q.2| ^ ((n : ℝ) - 1) := by
    have H := (HS c hc uIn huS Ω2 r φ hRI hCurve _ (hQR hq)).2
    have Hpart := (chart_partials hP hneg hQR (hφa.differentiableOn (by norm_num)) hq).2
    have hcast : ((2*n-1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]; push_cast; rfl
    have hcoord : coordV n (Eiib299.chartW n q).2 = q.2 := by
      exact SmallB151.coordV_negPow hn1 (hneg q hq).le
    change |partialV P Φa q| ≤ _
    rw [Hpart]
    change |2 * (n : ℝ) * |coordV n (Eiib299.chartW n q).2| ^ (2 * (n : ℝ) - 1) *
      partialV (regionII c Λ uIn) φa (Eiib299.chartW n q)| ≤
      C * (|q.1| ^ (-(1 / 2) : ℝ) * |coordV n (Eiib299.chartW n q).2| ^ ((n : ℝ) - 1)) at H
    rw [hcoord] at H
    simpa only [← hcast,Real.rpow_natCast,mul_assoc] using H
  let b := coordV n (vCurve c Λ p.1)
  have hgeo := (SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp
  have hX : 0 < |p.1| := abs_pos.mpr hgeo.2.1.ne
  have hX1 : |p.1| ≤ 1 := by rw [abs_of_neg hgeo.2.1]; linarith [hu1,hgeo.1]
  have hv : b ≤ p.2 := hgeo.2.2.1
  have hseg (V : ℝ) (hV : V ∈ Icc b p.2) : (p.1,V) ∈ P :=
    (regionIIV_vertical hn1 hp).2 V hV
  have hhor := regionIIV_horizontal hn hc hΛ hp
  have hbulk : 0 ≤ regionIntegral n c Λ p.1 p.2 (fun q => |q.1|⁻¹ * partialV P ψ q ^ 2) := by
    unfold regionIntegral
    apply intervalIntegral.integral_nonneg hhor.1
    intro t ht
    have htP := hhor.2 t ht
    apply intervalIntegral.integral_nonneg ((SmallB151.regionIIV_iff hn1 c Λ uIn (t,p.2)).1 htP).2.2.1
    intro V hV
    positivity
  have hpR := hQR hp
  have hcoord : coordV n (Eiib299.chartW n p).2 = p.2 := SmallB151.coordV_negPow hn1 (hneg p hp).le
  have Hhalf := hA1 _ hpR
  change |p.1| ^ (-delta1 n) *
    ((∫ V in coordV n (vCurve c Λ p.1)..coordV n (Eiib299.chartW n p).2, partialV P ψ (p.1,V)^2) +
      regionIntegral n c Λ p.1 (coordV n (Eiib299.chartW n p).2)
        (fun q => |q.1|⁻¹ * partialV P ψ q ^ 2)) ≤ 1 at Hhalf
  rw [hcoord] at Hhalf
  have Herr : (∫ V in b..p.2, (partialV P Φ (p.1,V) - partialV P Φa (p.1,V)) ^ 2) ≤ |p.1| ^ delta1 n := by
    have HE := (RiiOwnerA.normalized_source_bound_iff hX one_pos
      (δ := delta1 n) (K := 1)).1 (by simpa only [inv_one,mul_one] using Hhalf)
    simp only [one_mul,mul_one] at HE
    have Hflux : (∫ V in b..p.2, partialV P ψ (p.1,V) ^ 2) ≤ |p.1| ^ delta1 n := by linarith
    convert Hflux using 1
    apply intervalIntegral.integral_congr
    intro V hV
    rw [uIcc_of_le hv] at hV
    dsimp only
    rw [heψ _ (hseg V hV)]
  have hline : ContinuousOn (fun V : ℝ => (p.1,V)) (Icc b p.2) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have H := scalar_slice_energy hv (hneg p hp) hX (by linarith : (1:ℝ) < n) hC.le
    ((contDiffOn_partialV (n := 1) hΦ hP).continuousOn.comp hline hseg)
    ((contDiffOn_partialV (n := 1) hΦa hP).continuousOn.comp hline hseg) Herr
    (fun V hV => happrox _ (hseg V hV))
  have hβ := (SmallB151.two_sub_alphaC_mem n hn c hc).1
  have hδ := (choiceDelta_parameters hn hc).2.1
  have hγ : β ≤ -1 + β * (2 * (n : ℝ) - 1) := by
    have heq := (choiceDelta_parameters hn hc).1
    have hex := secondScalar_majorant_exponents (n : ℝ) hnR
    dsimp only at hex
    rw [← hc,← heq] at hex
    dsimp [β]
    nlinarith [hex.2.2.2.1]
  have hpow₁ := Real.rpow_le_rpow_of_exponent_ge hX hX1 hδ.le
  have hpow₂ := Real.rpow_le_rpow_of_exponent_ge hX hX1 hγ
  have hb : |b| = K * |p.1| ^ β := by
    dsimp [b,β]
    rw [HK,abs_neg,abs_of_nonneg (by positivity : 0 ≤ K * |p.1| ^ (2-alphaC c))]
  have he : |p.1| ^ (-1 : ℝ) * |b| ^ (2 * (n : ℝ) - 1) =
      K ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-1 + β * (2 * (n : ℝ) - 1)) := by
    rw [hb,Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hX.le,
      mul_left_comm,← Real.rpow_add hX]
  apply H.trans
  dsimp only [E]
  have H₂ := mul_le_mul_of_nonneg_left hpow₂
    (by positivity : 0 ≤ 2 * C ^ 2 * K ^ (2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 1))
  have he₂ : 2 * C ^ 2 * |p.1| ^ (-1 : ℝ) * (|b| ^ (2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 1)) =
      (2 * C ^ 2 * K ^ (2 * (n : ℝ) - 1) / (2 * (n : ℝ) - 1)) *
        |p.1| ^ (-1 + β * (2 * (n : ℝ) - 1)) := by
    calc
      _ = (2 * C ^ 2 / (2 * (n : ℝ) - 1)) *
          (|p.1| ^ (-1 : ℝ) * |b| ^ (2 * (n : ℝ) - 1)) := by ring
      _ = _ := by rw [he]; ring
  rw [he₂]
  dsimp only [β] at H₂
  nlinarith only [hpow₁,H₂]

end CriticalCollapse.Prio1
