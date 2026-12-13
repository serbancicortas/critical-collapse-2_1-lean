module

public import CriticalCollapse.Proofs.NonColl.SeamInitialForcing
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter MeasureTheory
open scoped Topology Interval

private theorem integral_indicator_between {a b x y : ℝ} {f : ℝ → ℝ}
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    (∫ s in a..b, (Ioc x y).indicator f s) = ∫ s in x..y, f s := by
  rw [intervalIntegral.integral_of_le (hx.trans (hxy.trans hy)),
    intervalIntegral.integral_of_le hxy, MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc hx hy)]

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, (2.4.1)).
Both the curve endpoint and the observation point may move. Pointwise
convergence of the forcing is needed only strictly between the limiting
endpoints. The integrand can be extended by zero off the active slice. -/
theorem seamC3S1_integralWithMovingSlice {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {a b x₀ y₀ : ℝ} {x y : α → ℝ} {F : α → ℝ → ℝ} {g bound : ℝ → ℝ}
    (h₀ : a ≤ x₀ ∧ x₀ ≤ y₀ ∧ y₀ ≤ b)
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (hrange : ∀ᶠ q in l, a ≤ x q ∧ x q ≤ y q ∧ y q ≤ b)
    (hmeas : ∀ᶠ q in l,
      AEStronglyMeasurable ((Ioc (x q) (y q)).indicator (F q)) (volume.restrict (Ι a b)))
    (hbound : ∀ᶠ q in l, ∀ᵐ s ∂volume,
      s ∈ Ι a b → ‖(Ioc (x q) (y q)).indicator (F q) s‖ ≤ bound s)
    (hboundInt : IntervalIntegrable bound volume a b)
    (hlim : ∀ᵐ s ∂volume, s ∈ Ioo x₀ y₀ → Tendsto (fun q => F q s) l (𝓝 (g s))) :
    Tendsto (fun q => ∫ s in y q..x q, F q s) l (𝓝 (∫ s in y₀..x₀, g s)) := by
  let H (q : α) := (Ioc (x q) (y q)).indicator (F q)
  have hl : ∀ᵐ s ∂volume, s ∈ Ι a b →
      Tendsto (fun q => H q s) l (𝓝 ((Ioc x₀ y₀).indicator g s)) := by
    filter_upwards [hlim, volume.ae_ne x₀, volume.ae_ne y₀] with s hs hxs hys _
    rcases lt_or_gt_of_ne hxs with hleft | hleft
    · rw [indicator_of_notMem (show s ∉ Ioc x₀ y₀ from fun h => hleft.not_gt h.1)]
      apply tendsto_const_nhds.congr'
      filter_upwards [hx.eventually (Ioi_mem_nhds hleft)] with q hq
      exact (indicator_of_notMem (show s ∉ Ioc (x q) (y q) from fun h => hq.not_gt h.1) (F q)).symm
    · rcases lt_or_gt_of_ne hys with hright | hright
      · rw [indicator_of_mem (show s ∈ Ioc x₀ y₀ from ⟨hleft, hright.le⟩)]
        apply (hs ⟨hleft, hright⟩).congr'
        filter_upwards [hx.eventually (Iio_mem_nhds hleft), hy.eventually (Ioi_mem_nhds hright)]
          with q hq₁ hq₂
        exact (indicator_of_mem (show s ∈ Ioc (x q) (y q) from ⟨hq₁, hq₂.le⟩) (F q)).symm
      · rw [indicator_of_notMem (show s ∉ Ioc x₀ y₀ from fun h => hright.not_ge h.2)]
        apply tendsto_const_nhds.congr'
        filter_upwards [hy.eventually (Iio_mem_nhds hright)] with q hq
        exact (indicator_of_notMem (show s ∉ Ioc (x q) (y q) from fun h => hq.not_ge h.2) (F q)).symm
  have ht := (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    bound hmeas hbound hboundInt hl).neg
  rw [integral_indicator_between h₀.1 h₀.2.1 h₀.2.2, ← intervalIntegral.integral_symm] at ht
  apply ht.congr'
  filter_upwards [hrange] with q hq
  rw [integral_indicator_between hq.1 hq.2.1 hq.2.2, intervalIntegral.integral_symm, neg_neg]

private theorem tendsto_incomingSlice {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} {s : ℝ}
    (hs : ∀ᶠ q in 𝓝[D] p, (s,q.2) ∈ D) :
    Tendsto (fun q : ℝ × ℝ => (s,q.2)) (𝓝[D] p) (𝓝[D] (s,p.2)) := by
  change Tendsto (fun q : ℝ × ℝ => (s,q.2)) (𝓝[D] p) (𝓝 (s,p.2) ⊓ 𝓟 D)
  exact tendsto_inf.mpr
    ⟨(continuous_const.prodMk continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      tendsto_principal.mpr hs⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, second scalar transport).
On each side the C23 representation, the first-order traces and the
domination of the active integrand imply the joint second scalar trace.
The matching curve term and first-order trace functions determine the
same formula on both sides. -/
theorem seamC3S1_secondScalarJointTrace
    {Λ a b y₀ B₀ Rp : ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {endpoint C : ℝ → ℝ}
    {R O A B P Q W bound : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hpos : ∀ q ∈ D, 0 < r q)
    (hp : 0 < Rp) (hrp : Tendsto r (𝓝[D] p) (𝓝 Rp))
    (h₀ : a ≤ p.1 ∧ p.1 ≤ y₀ ∧ y₀ ≤ b)
    (hy : Tendsto (fun q : ℝ × ℝ => endpoint q.2) (𝓝[D] p) (𝓝 y₀))
    (hC : Tendsto (fun q : ℝ × ℝ => C q.2) (𝓝[D] p) (𝓝 B₀))
    (hrange : ∀ᶠ q in 𝓝[D] p, a ≤ q.1 ∧ q.1 ≤ endpoint q.2 ∧ endpoint q.2 ≤ b)
    (hSlice : ∀ s ∈ Ioo p.1 y₀, ∀ᶠ q in 𝓝[D] p, (s,q.2) ∈ D)
    (hFirst : ∀ s ∈ Ioo p.1 y₀,
      0 < R s ∧
      Tendsto r (𝓝[D] (s,p.2)) (𝓝 (R s)) ∧
      Tendsto Ω (𝓝[D] (s,p.2)) (𝓝 (O s)) ∧
      Tendsto (partialU D r) (𝓝[D] (s,p.2)) (𝓝 (A s)) ∧
      Tendsto (partialV D r) (𝓝[D] (s,p.2)) (𝓝 (B s)) ∧
      Tendsto (partialU D φ) (𝓝[D] (s,p.2)) (𝓝 (P s)) ∧
      Tendsto (partialV D φ) (𝓝[D] (s,p.2)) (𝓝 (Q s)) ∧
      Tendsto (partialV D (fun q => Real.log (Ω q))) (𝓝[D] (s,p.2)) (𝓝 (W s))) :
    let U := partialU D
    let V := partialV D
    let G := fun q => (-3 * V r q * U (V φ) q - U (V r) q * V φ q -
      V (V r) q * U φ q) / (2 * Real.sqrt (r q))
    let g := fun s =>
      let M := -(A s * Q s + B s * P s) / (2 * R s)
      let H := Λ / 2 * (O s * R s)
      let r₂ := W s * B s - R s * Q s ^ 2
      (-3 * B s * M - H * Q s - r₂ * P s) / (2 * Real.sqrt (R s))
    (∀ᶠ q in 𝓝[D] p, Real.sqrt (r q) * V (V φ) q =
      C q.2 + ∫ s in endpoint q.2..q.1, G (s,q.2)) →
    (∀ᶠ q in 𝓝[D] p, AEStronglyMeasurable
      ((Ioc q.1 (endpoint q.2)).indicator (fun s => G (s,q.2))) (volume.restrict (Ι a b))) →
    (∀ᶠ q in 𝓝[D] p, ∀ᵐ s ∂volume, s ∈ Ι a b →
      ‖(Ioc q.1 (endpoint q.2)).indicator (fun t => G (t,q.2)) s‖ ≤ bound s) →
    IntervalIntegrable bound volume a b →
    Tendsto (V (V φ)) (𝓝[D] p) (𝓝 ((B₀ + ∫ s in y₀..p.1, g s) / Real.sqrt Rp)) := by
  intro U V G g hrep hmeas hbound hboundInt
  have hlim (s : ℝ) (hs : s ∈ Ioo p.1 y₀) :
      Tendsto (fun q : ℝ × ℝ => G (s,q.2)) (𝓝[D] p) (𝓝 (g s)) := by
    obtain ⟨hRpos,hR,hO,hA,hB,hP,hQ,hW⟩ := hFirst s hs
    have hG := (seamC3S1_secondScalarForcingTrace hsol hpos hRpos hR hO hA hB hP hQ hW).2.2.2
    exact hG.comp (tendsto_incomingSlice (hSlice s hs))
  have hInt := seamC3S1_integralWithMovingSlice h₀
    (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hy hrange
    hmeas hbound hboundInt (Filter.Eventually.of_forall hlim)
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hrp
  apply ((hC.add hInt).div hSqrt (Real.sqrt_pos.mpr hp).ne').congr'
  filter_upwards [hrep, self_mem_nhdsWithin] with q hq hqD
  exact (div_eq_iff ((Real.sqrt_pos.mpr (hpos q hqD)).ne')).2 (by rw [mul_comm, hq])

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, second scalar representation).
A contained closed characteristic segment suffices for the weighted
second scalar representation and measurability of its active integrand.
The upper endpoint can be the curve itself. -/
theorem seamC3S1_secondScalarOnContainedSlice
    {Λ x y v a b : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) (hpos : ∀ q ∈ D, 0 < r q)
    (hcl : D ⊆ closure (interior D)) (hxy : x ≤ y)
    (hseg : MapsTo (fun s : ℝ => (s,v)) (Icc x y) D) :
    let U := partialU D
    let V := partialV D
    let G := fun q => (-3 * V r q * U (V φ) q - U (V r) q * V φ q -
      V (V r) q * U φ q) / (2 * Real.sqrt (r q))
    Real.sqrt (r (x,v)) * V (V φ) (x,v) =
      Real.sqrt (r (y,v)) * V (V φ) (y,v) + ∫ s in y..x, G (s,v) ∧
    AEStronglyMeasurable ((Ioc x y).indicator (fun s => G (s,v))) (volume.restrict (Ι a b)) := by
  intro U V G
  rcases Ode4.bn08_sources hsol (by norm_num) hpos with
    ⟨hφ, _, hr, hF, _, hR, heφ, _, her⟩
  have hD := hsol.2.1
  have hφv := DoubleNull.contDiffOn_partialV (n := 2) hφ hD
  have hrv := DoubleNull.contDiffOn_partialV (n := 3) hr hD
  have hG : ContinuousOn G D := by
    exact (((continuousOn_const.mul hrv.continuousOn).mul
      (hF.congr (fun p hp => heφ hp)).continuousOn).sub
      ((hR.congr (fun p hp => her hp)).continuousOn.mul hφv.continuousOn) |>.sub
      ((DoubleNull.contDiffOn_partialV (n := 2) hrv hD).continuousOn.mul
        (DoubleNull.contDiffOn_partialU (n := 2) hφ hD).continuousOn)).div
      (continuousOn_const.mul hr.continuousOn.sqrt)
      (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hpos p hp)).ne')
  have hGs : ContinuousOn (fun s => G (s,v)) (Icc x y) :=
    hG.comp (continuous_id.prodMk continuous_const).continuousOn hseg
  refine ⟨?_, ?_⟩
  · have hslice {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) {s : ℝ} (hs : s ∈ Icc x y) :
        HasDerivWithinAt (fun t => f (t,v)) (U f (s,v)) (Icc x y) s := by
      have hline := ((hasDerivAt_id s).prodMk (hasDerivAt_const s v)).hasDerivWithinAt
        (s := Icc x y)
      exact (hf.differentiableOn one_ne_zero _ (hseg hs)).hasFDerivWithinAt.comp_hasDerivWithinAt
        s hline hseg
    have hd (s : ℝ) (hs : s ∈ Icc x y) :
        HasDerivWithinAt (fun t => Real.sqrt (r (t,v)) * V (V φ) (t,v))
          (G (s,v)) (Icc x y) s := by
      have hp := hseg hs
      have hrs := hpos _ hp
      have hds := ((hslice (hr.of_le (by norm_num)) hs).sqrt hrs.ne').mul
        (hslice (DoubleNull.contDiffOn_partialV (n := 1) hφv hD) hs)
      have hcomm := DoubleNull.partialU_partialV_comm hφv hD hp (hcl hp)
      have hEq := (Ode4.bn08_phi_commuted hsol (by norm_num) hpos hcl hp).1
      convert hds using 1
      change G (s,v) = U r (s,v) / (2 * Real.sqrt (r (s,v))) * V (V φ) (s,v) +
        Real.sqrt (r (s,v)) * U (V (V φ)) (s,v)
      change U (V (V φ)) (s,v) = V (U (V φ)) (s,v) at hcomm
      rw [hcomm]
      dsimp only [G]
      field_simp [(Real.sqrt_pos.mpr hrs).ne']
      rw [Real.sq_sqrt hrs.le]
      linarith only [hEq]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => ((hd s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt)
      (hGs.intervalIntegrable_of_Icc hxy)
    rw [intervalIntegral.integral_symm, hFTC]
    ring
  · have hm := (hGs.mono Ioc_subset_Icc_self).aestronglyMeasurable
      (μ := volume) measurableSet_Ioc
    exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hm).restrict

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, second lapse transport).
The second scalar trace closes the second lapse forcing. The C23
representation and the domination of the active slice then give a
joint second lapse trace, with the same formula on both sides when
the lower-order traces and the curve term agree. -/
theorem seamC3S1_secondLapseJointTrace
    {Λ a b y₀ B₀ : ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {endpoint C : ℝ → ℝ}
    {O P Q M W Q₂ bound : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (h₀ : a ≤ p.1 ∧ p.1 ≤ y₀ ∧ y₀ ≤ b)
    (hy : Tendsto (fun q : ℝ × ℝ => endpoint q.2) (𝓝[D] p) (𝓝 y₀))
    (hC : Tendsto (fun q : ℝ × ℝ => C q.2) (𝓝[D] p) (𝓝 B₀))
    (hrange : ∀ᶠ q in 𝓝[D] p, a ≤ q.1 ∧ q.1 ≤ endpoint q.2 ∧ endpoint q.2 ≤ b)
    (hSlice : ∀ s ∈ Ioo p.1 y₀, ∀ᶠ q in 𝓝[D] p, (s,q.2) ∈ D)
    (hLower : ∀ s ∈ Ioo p.1 y₀,
      Tendsto Ω (𝓝[D] (s,p.2)) (𝓝 (O s)) ∧
      Tendsto (partialU D φ) (𝓝[D] (s,p.2)) (𝓝 (P s)) ∧
      Tendsto (partialV D φ) (𝓝[D] (s,p.2)) (𝓝 (Q s)) ∧
      Tendsto (partialU D (partialV D φ)) (𝓝[D] (s,p.2)) (𝓝 (M s)) ∧
      Tendsto (partialV D (fun q => Real.log (Ω q))) (𝓝[D] (s,p.2)) (𝓝 (W s)) ∧
      Tendsto (partialV D (partialV D φ)) (𝓝[D] (s,p.2)) (𝓝 (Q₂ s))) :
    let U := partialU D
    let V := partialV D
    let L := fun q => Real.log (Ω q)
    let N := fun q => -(U φ q * V (V φ) q + U (V φ) q * V φ q) + Λ / 2 * V Ω q
    let g := fun s => -(P s * Q₂ s + M s * Q s) + Λ / 2 * (O s * W s)
    (∀ᶠ q in 𝓝[D] p, V (V L) q = C q.2 + ∫ s in endpoint q.2..q.1, N (s,q.2)) →
    (∀ᶠ q in 𝓝[D] p, AEStronglyMeasurable
      ((Ioc q.1 (endpoint q.2)).indicator (fun s => N (s,q.2))) (volume.restrict (Ι a b))) →
    (∀ᶠ q in 𝓝[D] p, ∀ᵐ s ∂volume, s ∈ Ι a b →
      ‖(Ioc q.1 (endpoint q.2)).indicator (fun t => N (t,q.2)) s‖ ≤ bound s) →
    IntervalIntegrable bound volume a b →
    Tendsto (V (V L)) (𝓝[D] p) (𝓝 (B₀ + ∫ s in y₀..p.1, g s)) := by
  intro U V L N g hrep hmeas hbound hboundInt
  have hlim (s : ℝ) (hs : s ∈ Ioo p.1 y₀) :
      Tendsto (fun q : ℝ × ℝ => N (s,q.2)) (𝓝[D] p) (𝓝 (g s)) := by
    obtain ⟨hO,hP,hQ,hM,hW,hQ₂⟩ := hLower s hs
    have hN := seamC3S1_secondLapseForcingTrace hsol hO hP hQ hM hW hQ₂
    exact hN.comp (tendsto_incomingSlice (hSlice s hs))
  have hInt := seamC3S1_integralWithMovingSlice h₀
    (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hy hrange
    hmeas hbound hboundInt (Filter.Eventually.of_forall hlim)
  exact (hC.add hInt).congr' (hrep.mono (fun _ h => h.symm))

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, third scalar transport).
The joint second scalar and lapse traces determine the third scalar
forcing. Its moving-slice representation gives the joint third scalar
trace without assuming a limit for the third scalar jet in the forcing. -/
theorem seamC3S1_thirdScalarJointTrace
    {Λ a b y₀ B₀ Rp : ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {endpoint C : ℝ → ℝ}
    {R O A B P Q W Q₂ W₂ bound : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hpos : ∀ q ∈ D, 0 < r q)
    (hcl : D ⊆ closure (interior D))
    (hp : 0 < Rp) (hrp : Tendsto r (𝓝[D] p) (𝓝 Rp))
    (h₀ : a ≤ p.1 ∧ p.1 ≤ y₀ ∧ y₀ ≤ b)
    (hy : Tendsto (fun q : ℝ × ℝ => endpoint q.2) (𝓝[D] p) (𝓝 y₀))
    (hC : Tendsto (fun q : ℝ × ℝ => C q.2) (𝓝[D] p) (𝓝 B₀))
    (hrange : ∀ᶠ q in 𝓝[D] p, a ≤ q.1 ∧ q.1 ≤ endpoint q.2 ∧ endpoint q.2 ≤ b)
    (hSlice : ∀ s ∈ Ioo p.1 y₀, ∀ᶠ q in 𝓝[D] p, (s,q.2) ∈ D)
    (hLower : ∀ s ∈ Ioo p.1 y₀,
      0 < R s ∧
      Tendsto r (𝓝[D] (s,p.2)) (𝓝 (R s)) ∧
      Tendsto Ω (𝓝[D] (s,p.2)) (𝓝 (O s)) ∧
      Tendsto (partialU D r) (𝓝[D] (s,p.2)) (𝓝 (A s)) ∧
      Tendsto (partialV D r) (𝓝[D] (s,p.2)) (𝓝 (B s)) ∧
      Tendsto (partialU D φ) (𝓝[D] (s,p.2)) (𝓝 (P s)) ∧
      Tendsto (partialV D φ) (𝓝[D] (s,p.2)) (𝓝 (Q s)) ∧
      Tendsto (partialV D (fun q => Real.log (Ω q))) (𝓝[D] (s,p.2)) (𝓝 (W s)))
    (hSecond : ∀ s ∈ Ioo p.1 y₀,
      Tendsto (partialV D (partialV D φ)) (𝓝[D] (s,p.2)) (𝓝 (Q₂ s)) ∧
      Tendsto (partialV D (partialV D (fun q => Real.log (Ω q))))
        (𝓝[D] (s,p.2)) (𝓝 (W₂ s))) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    let H := U (V r)
    let G := fun q => (-5 * V r q * V M q - 4 * V (V r) q * M q -
      2 * H q * V (V φ) q - V H q * V φ q - V (V (V r)) q * U φ q) /
        (2 * Real.sqrt (r q))
    let g := fun s =>
      let M := -(A s * Q s + B s * P s) / (2 * R s)
      let H := Λ / 2 * (O s * R s)
      let r₂ := W s * B s - R s * Q s ^ 2
      let r₃ := W₂ s * B s + W s * r₂ - B s * Q s ^ 2 - 2 * R s * Q s * Q₂ s
      let M₁ := (-A s * Q₂ s - 3 * B s * M - H * Q s - r₂ * P s) / (2 * R s)
      let H₁ := Λ / 2 * (O s * W s * R s + O s * B s)
      (-5 * B s * M₁ - 4 * r₂ * M - 2 * H * Q₂ s - H₁ * Q s - r₃ * P s) /
        (2 * Real.sqrt (R s))
    (∀ᶠ q in 𝓝[D] p, Real.sqrt (r q) * V (V (V φ)) q =
      C q.2 + ∫ s in endpoint q.2..q.1, G (s,q.2)) →
    (∀ᶠ q in 𝓝[D] p, AEStronglyMeasurable
      ((Ioc q.1 (endpoint q.2)).indicator (fun s => G (s,q.2))) (volume.restrict (Ι a b))) →
    (∀ᶠ q in 𝓝[D] p, ∀ᵐ s ∂volume, s ∈ Ι a b →
      ‖(Ioc q.1 (endpoint q.2)).indicator (fun t => G (t,q.2)) s‖ ≤ bound s) →
    IntervalIntegrable bound volume a b →
    Tendsto (V (V (V φ))) (𝓝[D] p) (𝓝 ((B₀ + ∫ s in y₀..p.1, g s) / Real.sqrt Rp)) := by
  intro U V M H G g hrep hmeas hbound hboundInt
  have hlim (s : ℝ) (hs : s ∈ Ioo p.1 y₀) :
      Tendsto (fun q : ℝ × ℝ => G (s,q.2)) (𝓝[D] p) (𝓝 (g s)) := by
    obtain ⟨hRpos,hR,hO,hA,hB,hP,hQ,hW⟩ := hLower s hs
    obtain ⟨hQ₂,hW₂⟩ := hSecond s hs
    have hG := (seamC3S1_thirdScalarForcingTrace hsol hpos hcl
      hRpos hR hO hA hB hP hQ hW hQ₂ hW₂).2.2.2
    exact hG.comp (tendsto_incomingSlice (hSlice s hs))
  have hInt := seamC3S1_integralWithMovingSlice h₀
    (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hy hrange
    hmeas hbound hboundInt (Filter.Eventually.of_forall hlim)
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hrp
  apply ((hC.add hInt).div hSqrt (Real.sqrt_pos.mpr hp).ne').congr'
  filter_upwards [hrep, self_mem_nhdsWithin] with q hq hqD
  exact (div_eq_iff ((Real.sqrt_pos.mpr (hpos q hqD)).ne')).2 (by rw [mul_comm, hq])

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, third lapse transport).
The joint third scalar and lower-order lapse traces close the third
lapse forcing. Its moving-slice representation then fixes the joint
third lapse trace. -/
theorem seamC3S1_thirdLapseJointTrace
    {Λ a b y₀ B₀ : ℝ} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {endpoint C : ℝ → ℝ}
    {O P Q M M₁ W W₂ Q₂ Q₃ bound : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (h₀ : a ≤ p.1 ∧ p.1 ≤ y₀ ∧ y₀ ≤ b)
    (hy : Tendsto (fun q : ℝ × ℝ => endpoint q.2) (𝓝[D] p) (𝓝 y₀))
    (hC : Tendsto (fun q : ℝ × ℝ => C q.2) (𝓝[D] p) (𝓝 B₀))
    (hrange : ∀ᶠ q in 𝓝[D] p, a ≤ q.1 ∧ q.1 ≤ endpoint q.2 ∧ endpoint q.2 ≤ b)
    (hSlice : ∀ s ∈ Ioo p.1 y₀, ∀ᶠ q in 𝓝[D] p, (s,q.2) ∈ D)
    (hLower : ∀ s ∈ Ioo p.1 y₀,
      Tendsto Ω (𝓝[D] (s,p.2)) (𝓝 (O s)) ∧
      Tendsto (partialU D φ) (𝓝[D] (s,p.2)) (𝓝 (P s)) ∧
      Tendsto (partialV D φ) (𝓝[D] (s,p.2)) (𝓝 (Q s)) ∧
      Tendsto (partialU D (partialV D φ)) (𝓝[D] (s,p.2)) (𝓝 (M s)) ∧
      Tendsto (partialV D (fun q => Real.log (Ω q))) (𝓝[D] (s,p.2)) (𝓝 (W s)) ∧
      Tendsto (partialV D (partialV D φ)) (𝓝[D] (s,p.2)) (𝓝 (Q₂ s)) ∧
      Tendsto (partialV D (partialU D (partialV D φ))) (𝓝[D] (s,p.2)) (𝓝 (M₁ s)) ∧
      Tendsto (partialV D (partialV D (fun q => Real.log (Ω q))))
        (𝓝[D] (s,p.2)) (𝓝 (W₂ s)) ∧
      Tendsto (partialV D (partialV D (partialV D φ))) (𝓝[D] (s,p.2)) (𝓝 (Q₃ s))) :
    let U := partialU D
    let V := partialV D
    let L := fun q => Real.log (Ω q)
    let N := fun q => -(U φ q * V (V (V φ)) q + 2 * U (V φ) q * V (V φ) q +
      V (U (V φ)) q * V φ q) + Λ / 2 * V (V Ω) q
    let g := fun s => -(P s * Q₃ s + 2 * M s * Q₂ s + M₁ s * Q s) +
      Λ / 2 * (O s * (W s ^ 2 + W₂ s))
    (∀ᶠ q in 𝓝[D] p, V (V (V L)) q = C q.2 + ∫ s in endpoint q.2..q.1, N (s,q.2)) →
    (∀ᶠ q in 𝓝[D] p, AEStronglyMeasurable
      ((Ioc q.1 (endpoint q.2)).indicator (fun s => N (s,q.2))) (volume.restrict (Ι a b))) →
    (∀ᶠ q in 𝓝[D] p, ∀ᵐ s ∂volume, s ∈ Ι a b →
      ‖(Ioc q.1 (endpoint q.2)).indicator (fun t => N (t,q.2)) s‖ ≤ bound s) →
    IntervalIntegrable bound volume a b →
    Tendsto (V (V (V L))) (𝓝[D] p) (𝓝 (B₀ + ∫ s in y₀..p.1, g s)) := by
  intro U V L N g hrep hmeas hbound hboundInt
  have hlim (s : ℝ) (hs : s ∈ Ioo p.1 y₀) :
      Tendsto (fun q : ℝ × ℝ => N (s,q.2)) (𝓝[D] p) (𝓝 (g s)) := by
    obtain ⟨hO,hP,hQ,hM,hW,hQ₂,hM₁,hW₂,hQ₃⟩ := hLower s hs
    have hN := seamC3S1_thirdLapseForcingTrace hsol hO hP hQ hM hM₁ hW hW₂ hQ₂ hQ₃
    exact hN.comp (tendsto_incomingSlice (hSlice s hs))
  have hInt := seamC3S1_integralWithMovingSlice h₀
    (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hy hrange
    hmeas hbound hboundInt (Filter.Eventually.of_forall hlim)
  exact (hC.add hInt).congr' (hrep.mono (fun _ h => h.symm))

end CriticalCollapse.NonColl
