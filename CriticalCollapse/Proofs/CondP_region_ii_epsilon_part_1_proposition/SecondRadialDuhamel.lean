module

public import CriticalCollapse.Proofs.O2Chain.BondiLocalization

@[expose] public section

/- Adapted from CriticalCollapse.Proofs.O2Chain.D2SegmentDuhamel. -/
namespace CriticalCollapse.O2Chain.FirstStripD2

open Set MeasureTheory DoubleNull

private theorem positiveRadiusPatch
    {Λ : ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hSD : S ⊆ D)
    (hS : ∀ p ∈ S, 0 < r p ∧ 0 < partialV D r p) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ S ⊆ D ∩ O ∧
      ∀ p ∈ D ∩ O, 0 < r p ∧ 0 < partialV D r p := by
  have hR := hSol.2.2.2.1.continuousOn
  have hV := (contDiffOn_partialV (n := 1)
    (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  obtain ⟨Orad, hOrad, hr⟩ := continuousOn_iff'.mp hR (Ioi 0) isOpen_Ioi
  obtain ⟨Oout, hOout, hv⟩ := continuousOn_iff'.mp hV (Ioi 0) isOpen_Ioi
  refine ⟨Orad ∩ Oout, hOrad.inter hOout, ?_, ?_⟩
  · intro p hp
    have hpD := hSD hp
    have pr : p ∈ r ⁻¹' Ioi 0 ∩ D := ⟨(hS p hp).1, hpD⟩
    have pv : p ∈ (partialV D r) ⁻¹' Ioi 0 ∩ D := ⟨(hS p hp).2, hpD⟩
    rw [hr] at pr
    rw [hv] at pv
    exact ⟨hpD, pr.1, pv.1⟩
  · intro p hp
    have pr : p ∈ Orad ∩ D := ⟨hp.2.1, hp.1⟩
    have pv : p ∈ Oout ∩ D := ⟨hp.2.2, hp.1⟩
    rw [← hr] at pr
    rw [← hv] at pv
    exact ⟨pr.1, pv.1⟩

/-- Graph node O2-D2 (RR-O2 §8.2): exact Duhamel on the fixed
characteristic, with radius and outgoing positivity needed only at
points of that segment. Relative continuity of the actual solution
supplies the open patches used to restrict the equations. -/
theorem o2D2_solutionDuhamel_of_segment
    {Λ a b v : ℝ} {D De : Set (ℝ × ℝ)}
    {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ω2e re φe)
    (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D ∩ closure (interior D) ∧
      0 < r (t, v) ∧ 0 < partialV D r (t, v))
    (hsege : ∀ t ∈ Icc a b, (t, v) ∈ De ∩ closure (interior De) ∧
      0 < re (t, v) ∧ 0 < partialV De re (t, v))
    (ε : ℝ) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial De re (bondiRadial De re φe)
    let Ψ := fun q => Θe q - (1 - ε) * Θ q
    let source := fun q =>
      (bondiSecondSource Λ De Ω2e re φe q - (1 - ε) * bondiSecondSource Λ D Ω2 r φ q) -
        (1 - ε) * (bondiSecondCoefficient Λ De Ω2e re q -
          bondiSecondCoefficient Λ D Ω2 r q) * Θ q
    Ψ (a, v) =
      (Real.sqrt (re (b, v) / re (a, v)) *
        (partialV De re (b, v) / partialV De re (a, v)) ^ 2) * Ψ (b, v) -
      ∫ t in a..b, (Real.sqrt (re (t, v) / re (a, v)) *
        (partialV De re (t, v) / partialV De re (a, v)) ^ 2) * source (t, v) := by
  let S := (fun t : ℝ => (t, v)) '' Icc a b
  have hSub : S ⊆ D := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hseg t ht).1.1
  have hSube : S ⊆ De := by
    rintro _ ⟨t, ht, rfl⟩
    exact (hsege t ht).1.1
  obtain ⟨O, hO, hDO, hpos⟩ := positiveRadiusPatch hSol hSub (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hseg t ht).2)
  obtain ⟨Oe, hOe, hDeOe, hpose⟩ := positiveRadiusPatch hSole hSube (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hsege t ht).2)
  exact o2D2_solutionDuhamel_local hSol hSole hO hOe (fun p hp => (hpos p hp).1)
    (fun p hp => (hpos p hp).2) (fun p hp => (hpose p hp).1) (fun p hp => (hpose p hp).2)
    hab (fun t ht => hDO ⟨t, ht, rfl⟩) (fun t ht => (hseg t ht).1.2)
    (fun t ht => hDeOe ⟨t, ht, rfl⟩) (fun t ht => (hsege t ht).1.2) ε

end CriticalCollapse.O2Chain.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Transport. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.O2Chain.FirstStripD2

open Set MeasureTheory DoubleNull O2Chain

private theorem d2sharp_trace_regularity
    {L u b v : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D Ω r φ)
    (hseg : ∀ t ∈ Icc u b, (t,v) ∈ D ∧ 0 < r (t,v) ∧ 0 < partialV D r (t,v)) :
    ContinuousOn (fun t => bondiRadial D r (bondiRadial D r φ) (t,v)) (Icc u b) ∧
    ContinuousOn (fun t => bondiSecondCoefficient L D Ω r (t,v)) (Icc u b) ∧
    ContinuousOn (fun t => bondiSecondSource L D Ω r φ (t,v)) (Icc u b) := by
  have cr := hsol.2.2.2.1.continuousOn
  have cd := (contDiffOn_partialV (n := 1)
    (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1).continuousOn
  obtain ⟨Or,hOr,hr⟩ := continuousOn_iff'.mp cr (Ioi 0) isOpen_Ioi
  obtain ⟨Od,hOd,hd⟩ := continuousOn_iff'.mp cd (Ioi 0) isOpen_Ioi
  have hPosR (q : ℝ × ℝ) (hq : q ∈ D) : 0 < r q ↔ q ∈ Or := by
    have h := Set.ext_iff.mp hr q
    simpa only [mem_inter_iff,mem_preimage,mem_Ioi,hq,and_true] using h
  have hPosD (q : ℝ × ℝ) (hq : q ∈ D) : 0 < partialV D r q ↔ q ∈ Od := by
    have h := Set.ext_iff.mp hd q
    simpa only [mem_inter_iff,mem_preimage,mem_Ioi,hq,and_true] using h
  have hmap : MapsTo (fun t => (t,v)) (Icc u b) (D ∩ (Or ∩ Od)) := by
    intro t ht
    obtain ⟨hD,hR,hV⟩ := hseg t ht
    exact ⟨hD,(hPosR _ hD).mp hR,(hPosD _ hD).mp hV⟩
  obtain ⟨hQ,hC,hF⟩ := o2D2_transportRegularity_local hsol (hOr.inter hOd)
    (fun q hq => ((hPosR q hq.1).mpr hq.2.1).ne')
    (fun q hq => ((hPosD q hq.1).mpr hq.2.2).ne')
  have hline : ContinuousOn (fun t : ℝ => (t,v)) (Icc u b) :=
    (continuous_id.prodMk continuous_const).continuousOn
  exact ⟨hQ.continuousOn.comp hline hmap,hC.comp hline hmap,hF.comp hline hmap⟩

/-- Bound the Duhamel expression by its terminal, source, and coefficient contributions on
the original physical derivative domains. The two domains may differ. -/
theorem d2sharp_transport_norm
    {L u b v e : ℝ} {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D Ω r φ)
    (hsole : IsDoubleNullSolution 3 L De Ωe re φe)
    (hub : u ≤ b)
    (hseg : ∀ t ∈ Icc u b, (t,v) ∈ D ∩ closure (interior D) ∧
      0 < r (t,v) ∧ 0 < partialV D r (t,v))
    (hsege : ∀ t ∈ Icc u b, (t,v) ∈ De ∩ closure (interior De) ∧
      0 < re (t,v) ∧ 0 < partialV De re (t,v)) :
    let Q := fun t : ℝ => bondiRadial D r (bondiRadial D r φ) (t,v)
    let Ψ := fun t : ℝ => bondiRadial De re (bondiRadial De re φe) (t,v) - (1-e)*Q t
    let K := fun t : ℝ => Real.sqrt (re (t,v)/re (u,v)) *
      (partialV De re (t,v)/partialV De re (u,v))^2
    let F := fun t : ℝ => bondiSecondSource L De Ωe re φe (t,v) -
      (1-e)*bondiSecondSource L D Ω r φ (t,v)
    let G := fun t : ℝ => (1-e)*(bondiSecondCoefficient L De Ωe re (t,v) -
      bondiSecondCoefficient L D Ω r (t,v))*Q t
    ContinuousOn K (Icc u b) ∧ ContinuousOn F (Icc u b) ∧ ContinuousOn G (Icc u b) ∧
      |Ψ u| ≤ |K b * Ψ b| + (∫ t in u..b, K t * |F t|) + (∫ t in u..b, K t * |G t|) := by
  intro Q Ψ K F G
  obtain ⟨cQ,cC,cF⟩ := d2sharp_trace_regularity hsol
    (fun t ht => ⟨(hseg t ht).1.1,(hseg t ht).2⟩)
  obtain ⟨_,cCe,cFe⟩ := d2sharp_trace_regularity hsole
    (fun t ht => ⟨(hsege t ht).1.1,(hsege t ht).2⟩)
  have hmap : MapsTo (fun t => (t,v)) (Icc u b) De := fun t ht => (hsege t ht).1.1
  have hline : ContinuousOn (fun t : ℝ => (t,v)) (Icc u b) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have cR := hsole.2.2.2.1.continuousOn.comp hline hmap
  have cV := (contDiffOn_partialV (n := 1)
    (hsole.2.2.2.1.of_le (by norm_num)) hsole.2.1).continuousOn.comp hline hmap
  have cK : ContinuousOn K (Icc u b) := ((cR.div_const _).sqrt).mul ((cV.div_const _).pow 2)
  have cFo : ContinuousOn F (Icc u b) := cFe.sub (cF.const_mul (1-e))
  have cG : ContinuousOn G (Icc u b) :=
    ((cCe.sub cC).const_mul (1-e)).mul cQ
  refine ⟨cK,cFo,cG,?_⟩
  have hId : Ψ u = K b * Ψ b - ∫ t in u..b, K t * (F t - G t) :=
    o2D2_solutionDuhamel_of_segment hsol hsole hub hseg hsege e
  have hBound : |∫ t in u..b, K t * (F t - G t)| ≤
      (∫ t in u..b, K t * |F t|) + (∫ t in u..b, K t * |G t|) := by
    calc
      _ ≤ ∫ t in u..b, |K t * (F t - G t)| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm
            (f := fun t => K t * (F t - G t)) hub
      _ ≤ ∫ t in u..b, K t * |F t| + K t * |G t| := by
        apply intervalIntegral.integral_mono_on hub
          ((cK.mul (cFo.sub cG)).abs.intervalIntegrable_of_Icc hub)
          (((cK.mul cFo.abs).add (cK.mul cG.abs)).intervalIntegrable_of_Icc hub)
        intro t _
        have hKt : 0 ≤ K t := by dsimp [K]; positivity
        change |K t * (F t - G t)| ≤ K t * |F t| + K t * |G t|
        rw [abs_mul,abs_of_nonneg hKt,← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) hKt
      _ = _ := intervalIntegral.integral_add
        ((cK.mul cFo.abs).intervalIntegrable_of_Icc hub)
        ((cK.mul cG.abs).intervalIntegrable_of_Icc hub)
  rw [hId]
  calc
    _ ≤ |K b * Ψ b| + |∫ t in u..b, K t * (F t - G t)| := abs_sub _ _
    _ ≤ |K b * Ψ b| + ((∫ t in u..b, K t * |F t|) + (∫ t in u..b, K t * |G t|)) :=
      add_le_add_right hBound _
    _ = _ := (add_assoc _ _ _).symm

end CriticalCollapse.Cond.FirstStripD2
