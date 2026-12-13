module

public import CriticalCollapse.Proofs.Ria279.ClippedCentreSeven
public import CriticalCollapse.Proofs.Ria279.ClippedCalculusSeven
public import CriticalCollapse.Proofs.Ria279.ClippedErrorsContinuousSeven

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull Ria279 GarfExact CentreExt LocRi191

/-- Graph node R63B-3 (RR-63B-STEPS L151–156): integration of the
energy divergence gives the two clipped outer fluxes and the one
incoming-cone datum. Only segments inside Delta are integrated. -/
theorem r63b3_clippedDivergence {D : Set (ℝ × ℝ)} {u v seam : ℝ}
    (huv : u ≤ v) (hus : u ≤ seam) (hD : UniqueDiffOn ℝ D)
    (hsub : clippedDelta7 u v seam ⊆ D)
    {F G : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F D) (hG : ContDiffOn ℝ 1 G D)
    (hΓ : ∀ t ∈ Icc u (min v seam), F (t,t) = 0 ∧ G (t,t) = 0) :
    (∫ s in u..min v seam, ∫ t in s..v, (partialV D F (s,t) - partialU D G (s,t))) =
      (∫ t in u..v, G (u,t)) + (∫ s in u..min v seam, F (s,v)) -
        ∫ t in min v seam..v, G (min v seam,t) := by
  let a := min v seam
  have hua : u ≤ a := le_min huv hus
  have hav : a ≤ v := min_le_left _ _
  have has : a ≤ seam := min_le_right _ _
  have hf := ((contDiffOn_partialV (n := 0) hF hD).continuousOn.mono hsub)
  have hg := ((contDiffOn_partialU (n := 0) hG hD).continuousOn.mono hsub)
  have hFV : (∫ s in u..a, ∫ t in s..v, partialV D F (s,t)) =
      ∫ s in u..a, F (s,v) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hua] at hs
    have hm : MapsTo (fun t => (s,t)) (Icc s v) D :=
      fun t ht => hsub ⟨hs.1,le_min ht.1 (hs.2.trans has),ht.2⟩
    dsimp only
    rw [Gt18p.integral_partialV (hs.2.trans hav) hD hF hm,(hΓ s hs).1,sub_zero]
  let g := fun t => G (min t seam,t)
  have hgC : ContinuousOn g (Icc u v) :=
    hG.continuousOn.comp ((continuous_id.min continuous_const).prodMk continuous_id).continuousOn
      (fun t ht => hsub ⟨le_min ht.1 hus,le_rfl,ht.2⟩)
  have huC : ContinuousOn (fun t => G (u,t)) (Icc u v) :=
    hG.continuousOn.comp (by fun_prop) (fun t ht => hsub ⟨le_rfl,le_min ht.1 hus,ht.2⟩)
  have hEdge : (∫ t in u..v, g t) = ∫ t in a..v, G (a,t) := by
    have hgLeft : IntervalIntegrable g volume u a :=
      (hgC.mono (Icc_subset_Icc_right hav)).intervalIntegrable_of_Icc hua
    have hgRight : IntervalIntegrable g volume a v :=
      (hgC.mono (Icc_subset_Icc_left hua)).intervalIntegrable_of_Icc hav
    rw [← intervalIntegral.integral_add_adjacent_intervals hgLeft hgRight]
    have hzero : (∫ t in u..a, g t) = 0 := by
      rw [← intervalIntegral.integral_zero (a := u) (b := a) (μ := volume) (E := ℝ)]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hua] at ht
      dsimp only [g]
      rw [min_eq_left (ht.2.trans has)]
      exact (hΓ t ht).2
    rw [hzero,zero_add]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hav] at ht
    have hmin : min t seam = a :=
      le_antisymm (le_min (min_le_left _ _ |>.trans ht.2) (min_le_right _ _))
        (le_min ht.1 has)
    simp only [g,hmin]
  have hGU : (∫ s in u..a, ∫ t in s..v, partialU D G (s,t)) =
      (∫ t in a..v, G (a,t)) - ∫ t in u..v, G (u,t) := by
    rw [r63b3srcClipped_swap7 huv hus hg, ← hEdge,
      ← intervalIntegral.integral_sub
        (hgC.intervalIntegrable_of_Icc huv) (huC.intervalIntegrable_of_Icc huv)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le huv] at ht
    have hm : MapsTo (fun s => (s,t)) (Icc u (min t seam)) D :=
      fun s hs => hsub (r63b3srcClipped_incoming7 ht hs)
    exact Gt18p.integral_partialU (le_min ht.1 hus) hD hG hm
  have hsubInt : (∫ s in u..a, ∫ t in s..v,
      (partialV D F (s,t) - partialU D G (s,t))) =
      (∫ s in u..a, ∫ t in s..v, partialV D F (s,t)) -
        ∫ s in u..a, ∫ t in s..v, partialU D G (s,t) := by
    rw [← intervalIntegral.integral_sub (r63b3srcClipped_integrable7 huv hus hf).1
      (r63b3srcClipped_integrable7 huv hus hg).1]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hua] at hs
    have hsv := hs.2.trans hav
    have hm : MapsTo (fun t => (s,t)) (Icc s v) (clippedDelta7 u v seam) :=
      fun t ht => ⟨hs.1,le_min ht.1 (hs.2.trans has),ht.2⟩
    exact intervalIntegral.integral_sub
      ((hf.comp (by fun_prop) hm).intervalIntegrable_of_Icc hsv)
      ((hg.comp (by fun_prop) hm).intervalIntegrable_of_Icc hsv)
  rw [hsubInt,hFV,hGU]
  ring

/-- Graph node R63B-3 (RR-63B-STEPS L151–156): for the scalar error
of a centre-normalised solution, the centre flux in the clipped
divergence formula vanishes by the exact Garfinkle first jets. -/
theorem r63b3_clippedScalarFlux {D : Set (ℝ × ℝ)} {u v seam Λ c : ℝ}
    (huv : u < v) (hus : u < seam)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hsub : clippedDelta7 u v seam ⊆ D) :
    let f := fun q => φ q - phi c q
    (∫ s in u..min v seam, ∫ t in s..v,
      (partialV D (fun q => (partialU D f q)^2) (s,t) -
        partialU D (fun q => (partialV D f q)^2) (s,t))) =
      clippedEnergy7 D f u v seam -
        ∫ t in min v seam..v, (partialV D f (min v seam,t))^2 := by
  intro f
  have hf : ContDiffOn ℝ 2 f D :=
    hs.2.2.2.2.1.sub (((garfExact_smooth c).2.of_le (by norm_num)).mono hD0)
  have hc := r63b3srcClipped_centre7 huv hus hs hdata hD0 hsub
  exact r63b3_clippedDivergence huv.le hus.le hs.2.1 hsub
    ((contDiffOn_partialU (n := 1) hf hs.2.1).pow 2)
    ((contDiffOn_partialV (n := 1) hf hs.2.1).pow 2)
    (fun t ht => by rw [(hc t ht).2.2.2.1,(hc t ht).2.2.2.2]; norm_num)

/-- Graph node R63B-3 (RR-63B-STEPS L151–158): the exact energy
balance on Delta has the clipped energy and nonnegative dissipation
on the left and the source cone flux and signed bulk errors on the
right. Its absolute-error inequality follows on the same domain. -/
theorem r63b3_clippedEnergyBalance {D : Set (ℝ × ℝ)} {u v seam Λ c : ℝ}
    (huv : u < v) (hus : u < seam)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hsub : clippedDelta7 u v seam ⊆ D) :
    let f := fun q => φ q - phi c q
    let flux := ∫ t in min v seam..v, (partialV D f (min v seam,t))^2
    clippedEnergy7 D f u v seam +
      (∫ s in u..min v seam, ∫ t in s..v,
        (partialU D f (s,t)-partialV D f (s,t))^2/(2*r (s,t))) =
      flux + (∫ s in u..min v seam, ∫ t in s..v,
        (riaErrorI D r f (s,t)+riaErrorII D r f c (s,t))) ∧
    clippedEnergy7 D f u v seam ≤
      flux + ∫ s in u..min v seam, ∫ t in s..v,
        (|riaErrorI D r f (s,t)|+|riaErrorII D r f c (s,t)|) := by
  intro f flux
  let Δ := clippedDelta7 u v seam
  let J := fun p => partialV D (fun q => (partialU D f q)^2) p -
    partialU D (fun q => (partialV D f q)^2) p
  let Z := fun p => (partialU D f p-partialV D f p)^2/(2*r p)
  let bulk := fun g : ℝ × ℝ → ℝ => ∫ s in u..min v seam, ∫ t in s..v, g (s,t)
  have hConv : Convex ℝ Δ := by
    show Convex ℝ (clippedDelta7 u v seam)
    rw [r63b3srcClipped_domain7]
    exact (convex_centreTriangle u v).inter
      (convex_halfSpace_le ⟨fun _ _ => rfl,fun _ _ => rfl⟩ seam)
  have hT : centreTriangle u (min v seam) ⊆ Δ := fun _ hp =>
    ⟨hp.1,le_min hp.2.1 ((hp.2.1.trans hp.2.2).trans (min_le_right _ _)),
      hp.2.2.trans (min_le_left _ _)⟩
  have hN := (interior_centreTriangle_nonempty (lt_min huv hus)).mono (interior_mono hT)
  have hcl (p : ℝ × ℝ) (hp : p ∈ Δ) : p ∈ closure (interior D) :=
    (closure_mono (interior_mono hsub)) (GT03.mem_closure_interior_of_convex hConv hN hp)
  have hf : ContDiffOn ℝ 2 f D :=
    hs.2.2.2.2.1.sub (((garfExact_smooth c).2.of_le (by norm_num)).mono hD0)
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hC := r63b3srcClipped_centre7 huv hus hs hdata hD0 hsub
  have hpos (p : ℝ × ℝ) (hp : p ∈ Δ) (hoff : p.1 < p.2) : 0 < r p := by
    have hh := hdata.1 p (hsub hp)
    exact lt_of_le_of_ne hh.1 (fun he => hoff.ne (hh.2.mp he.symm))
  have hErrors := r63b3srcClipped_errorsContinuous7 c hs.2.1 hD0 hr hf hsub hC hpos
  have hA := (contDiffOn_partialU (n := 1) hf hs.2.1).pow 2
  have hB := (contDiffOn_partialV (n := 1) hf hs.2.1).pow 2
  have hJ : ContinuousOn J Δ := ((contDiffOn_partialV (n := 0) hA hs.2.1).continuousOn.sub
    (contDiffOn_partialU (n := 0) hB hs.2.1).continuousOn).mono hsub
  have hId (p : ℝ × ℝ) (hp : p ∈ Δ) :
      J p + Z p = riaErrorI D r f p + riaErrorII D r f c p := by
    have hd := hsub hp
    by_cases he : p.1 = p.2
    · have ht : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hj := (hC p.1 ⟨hp.1,le_min (he.le.trans hp.2.2)
        ((le_min_iff.mp hp.2.1).2)⟩).2.2.2
      have hu : partialU D f p = 0 := ht ▸ hj.1
      have hv : partialV D f p = 0 := ht ▸ hj.2
      dsimp only [J,Z,riaErrorI,riaErrorII,GarfR.energyErrorI,GarfR.energyErrorII]
      rw [partialV_sq (hs.2.1 p hd) (differentiableWithinAt_partialU hf hs.2.1 hd),
        partialU_sq (hs.2.1 p hd) (differentiableWithinAt_partialV hf hs.2.1 hd)]
      simp [hu,hv]
    · exact (GarfR2.riaEi_root hs.2.1 hD0 c (hr.of_le (by norm_num)) hs.2.2.2.2.1
        (fun t ht => (hdata.1 (t,t) ht).2.mpr rfl)
        (fun q hq => (hs.2.2.2.2.2.2 q hq).1) hd (hcl p hp)
        (hpos p hp (lt_of_le_of_ne ((le_min_iff.mp hp.2.1).1) he))).1
  have hZ : ContinuousOn Z Δ := ((hErrors.1.add hErrors.2).sub hJ).congr (fun p hp => by
    change Z p = riaErrorI D r f p + riaErrorII D r f c p - J p
    linarith only [hId p hp])
  have hFlux : bulk J = clippedEnergy7 D f u v seam - flux :=
    r63b3_clippedScalarFlux huv hus hs hdata hD0 hsub
  have hBulkId : bulk (fun p => J p + Z p) =
      bulk (fun p => riaErrorI D r f p + riaErrorII D r f c p) := by
    apply intervalIntegral.integral_congr
    intro s hsI
    rw [uIcc_of_le (le_min huv.le hus.le)] at hsI
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (hsI.2.trans (min_le_left _ _))] at ht
    exact hId (s,t) ⟨hsI.1,le_min ht.1 (hsI.2.trans (min_le_right _ _)),ht.2⟩
  have hAdded : bulk (fun p => J p + Z p) = bulk J + bulk Z :=
    r63b3srcClipped_bulkAdd7 huv.le hus.le hJ hZ
  have hBalance : clippedEnergy7 D f u v seam + bulk Z =
      flux + bulk (fun p => riaErrorI D r f p + riaErrorII D r f c p) := by
    linarith only [hFlux,hBulkId,hAdded]
  refine ⟨hBalance,?_⟩
  have hZ0 : 0 ≤ bulk Z := by
    apply intervalIntegral.integral_nonneg (le_min huv.le hus.le)
    intro s hsI
    apply intervalIntegral.integral_nonneg (hsI.2.trans (min_le_left _ _))
    intro t ht
    have hp : (s,t) ∈ Δ :=
      ⟨hsI.1,le_min ht.1 (hsI.2.trans (min_le_right _ _)),ht.2⟩
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hdata.1 _ (hsub hp)).1)
  have hBound : bulk (fun p => riaErrorI D r f p + riaErrorII D r f c p) ≤
      bulk (fun p => |riaErrorI D r f p| + |riaErrorII D r f c p|) :=
    r63b3srcClipped_bulkMono7 huv.le hus.le (hErrors.1.add hErrors.2)
      (hErrors.1.abs.add hErrors.2.abs) (fun _ _ => add_le_add (le_abs_self _) (le_abs_self _))
  change clippedEnergy7 D f u v seam ≤
    flux + bulk (fun p => |riaErrorI D r f p| + |riaErrorII D r f c p|)
  linarith only [hBalance,hZ0,hBound]

end CriticalCollapse.RrChainA
