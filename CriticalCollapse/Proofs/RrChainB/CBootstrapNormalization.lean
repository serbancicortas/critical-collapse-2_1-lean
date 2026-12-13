module

public import CriticalCollapse.Proofs.RrChainB.CBootstrapClosure
public import CriticalCollapse.Proofs.RrChainB.TruncatedSlicing
public import CriticalCollapse.Proofs.RrChainB.CompactTaylor
public import CriticalCollapse.Proofs.GtCore148.HigherRadius

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set Filter MeasureTheory DoubleNull RiEps
open scoped Topology

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, energy bootstrap):
both truncated fluxes vary continuously with the vertex, including when
the upper incoming endpoint changes between v and the initial cone. -/
theorem rr63C_truncatedEnergyContinuous {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {uE : ℝ} {p : ℝ × ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : deltaTriangle uE p ⊆ D) :
    ContinuousOn (deltaEnergy D f uE) (deltaTriangle uE p) := by
  let T := deltaTriangle uE p
  let A : C(T,ℝ) := ⟨fun q => (partialV D f q)^2,
    (((contDiffOn_partialV (n := 1) hf hD).continuousOn.pow 2).mono hsub).domRestrict⟩
  let B : C(T,ℝ) := ⟨fun q => (partialU D f q)^2,
    (((contDiffOn_partialU (n := 1) hf hD).continuousOn.pow 2).mono hsub).domRestrict⟩
  have hTc := (rr63Dc2I2_triangleCompact uE p).isClosed
  obtain ⟨A',hA'⟩ := A.exists_restrict_eq hTc
  obtain ⟨B',hB'⟩ := B.exists_restrict_eq hTc
  have hA (q : ℝ × ℝ) (hq : q ∈ T) : A' q = (partialV D f q)^2 :=
    congrArg (fun H : C(T,ℝ) => H ⟨q,hq⟩) hA'
  have hB (q : ℝ × ℝ) (hq : q ∈ T) : B' q = (partialU D f q)^2 :=
    congrArg (fun H : C(T,ℝ) => H ⟨q,hq⟩) hB'
  let a := fun q : ℝ × ℝ => q.2-q.1
  let b := fun q : ℝ × ℝ => min q.2 uE-q.1
  let fa := fun q : ℝ × ℝ => fun t : ℝ => A' (q.1,q.1+a q*t)
  let fb := fun q : ℝ × ℝ => fun s : ℝ => B' (q.1+b q*s,q.2)
  have ha : Continuous (Function.uncurry fa) := by dsimp [fa,a]; fun_prop
  have hb : Continuous (Function.uncurry fb) := by dsimp [fb,b]; fun_prop
  have hcont {g : (ℝ × ℝ) → ℝ → ℝ} (hg : Continuous (Function.uncurry g)) :
      Continuous (fun q => ∫ t in (0:ℝ)..1, g q t) := by
    have H := continuous_parametric_integral_of_continuous (μ := volume)
      (f := g) (s := Icc (0:ℝ) 1) hg isCompact_Icc
    simpa only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
      integral_Icc_eq_integral_Ioc] using H
  have hca : Continuous a := continuous_snd.sub continuous_fst
  have hcb : Continuous b := (continuous_snd.min continuous_const).sub continuous_fst
  refine ((hca.mul (hcont ha)).add (hcb.mul (hcont hb))).continuousOn.congr ?_
  intro q hq
  symm
  have eA := intervalIntegral.smul_integral_comp_add_mul (f := fun t => A' (q.1,t))
    (a := (0:ℝ)) (b := (1:ℝ)) (a q) q.1
  have eB := intervalIntegral.smul_integral_comp_add_mul (f := fun s => B' (s,q.2))
    (a := (0:ℝ)) (b := (1:ℝ)) (b q) q.1
  simp only [a,b,mul_zero,add_zero,mul_one,add_sub_cancel,smul_eq_mul] at eA eB
  change a q*(∫ t in (0:ℝ)..1, fa q t)+b q*(∫ s in (0:ℝ)..1, fb q s) =
    deltaEnergy D f uE q
  change a q*(∫ t in (0:ℝ)..1, fa q t) = ∫ t in q.1..q.2, A' (q.1,t) at eA
  change b q*(∫ s in (0:ℝ)..1, fb q s) = ∫ s in q.1..min q.2 uE, B' (s,q.2) at eB
  rw [eA,eB,deltaEnergy]
  congr 1
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hq.2.2.1] at ht
    exact hA _ (rr63Dc2I2_triangleVertical hq ht)
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (le_min hq.2.2.1 hq.2.1)] at hs
    exact hB _ ⟨hq.1.trans hs.1,hs.2.trans (min_le_right _ _),hs.2.trans (min_le_left _ _),hq.2.2.2⟩

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, bootstrap initialization):
a weighted quotient that vanishes at least linearly with the null width
extends continuously by zero at the centre. The bound is qualitative. -/
theorem rr63C_normalizedContinuous {f W : ℝ × ℝ → ℝ} {uE K : ℝ} {p : ℝ × ℝ}
    (hf : ContinuousOn f (deltaTriangle uE p))
    (hW : ContinuousOn W (deltaTriangle uE p))
    (hpos : ∀ q ∈ deltaTriangle uE p, q.1 < q.2 → 0 < W q)
    (hzero : ∀ q ∈ deltaTriangle uE p, q.1 = q.2 → f q/W q = 0)
    (hbound : ∀ q ∈ deltaTriangle uE p, |f q/W q| ≤ K*(q.2-q.1)) :
    ContinuousOn (fun q => f q/W q) (deltaTriangle uE p) := by
  intro q hq
  rcases lt_or_eq_of_le hq.2.2.1 with hpq | hpq
  · exact (hf q hq).div (hW q hq) (hpos q hq hpq).ne'
  · show Tendsto (fun z => f z/W z) (𝓝[deltaTriangle uE p] q) (𝓝 (f q/W q))
    rw [hzero q hq hpq]
    apply squeeze_zero_norm' (a := fun z : ℝ × ℝ => K*(z.2-z.1))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa only [Real.norm_eq_abs] using hbound z hz
    · have H : Continuous (fun z : ℝ × ℝ => K*(z.2-z.1)) :=
        (continuous_snd.sub continuous_fst).const_mul _
      have Ht : Tendsto (fun z : ℝ × ℝ => K*(z.2-z.1)) (𝓝[deltaTriangle uE p] q)
          (𝓝 (K*(q.2-q.1))) := H.continuousWithinAt
      simpa only [hpq,sub_self,mul_zero] using Ht

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, bootstrap closure):
three simultaneously improved normalized inequalities close on the
entire triangle. This is the scalar first-crossing argument applied to
their pointwise maximum. -/
theorem rr63C_closeThreeBootstrap {A B C : ℝ × ℝ → ℝ} {uE : ℝ} {p : ℝ × ℝ}
    (hA : ContinuousOn A (deltaTriangle uE p))
    (hB : ContinuousOn B (deltaTriangle uE p))
    (hC : ContinuousOn C (deltaTriangle uE p))
    (hcentre : ∀ q ∈ deltaTriangle uE p,
      A (q.1,q.1) < 1 ∧ B (q.1,q.1) < 1 ∧ C (q.1,q.1) < 1)
    (hstep : ∀ q ∈ deltaTriangle uE p,
      (∀ z ∈ deltaTriangle uE q, A z ≤ 1 ∧ B z ≤ 1 ∧ C z ≤ 1) →
      A q ≤ 1/2 ∧ B q ≤ 1/2 ∧ C q ≤ 1/2) :
    ∀ q ∈ deltaTriangle uE p, A q ≤ 1/2 ∧ B q ≤ 1/2 ∧ C q ≤ 1/2 := by
  have H := rr63C_triangleBootstrapClosure (f := fun q => max (A q) (max (B q) (C q)))
    (hA.sup (hB.sup hC)) (fun q hq => by
      simpa only [max_lt_iff] using hcentre q hq) (fun q hq hboot => by
      simpa only [max_le_iff] using hstep q hq (fun z hz => by
        simpa only [max_le_iff] using hboot z hz))
  intro q hq
  simpa only [max_le_iff] using H q hq


/-- Graph node RR-63-C (P63-65-RERUNS §3.3, radius bootstrap initialization):
if the mixed radius jet and its outgoing derivative vanish at the centre,
the incoming integral from the centre or initial cone gives cubic
vanishing of the outgoing radius difference. The compact Taylor bound
is allowed to depend on the triangle and enters only initialization. -/
theorem rr63C_radiusBootstrapInitialVanishing
    {D : Set (ℝ × ℝ)} {dr : ℝ × ℝ → ℝ} {uE : ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hdr : ContDiffOn ℝ 4 dr D)
    (hsub : deltaTriangle uE p ⊆ D)
    (hcentre : ∀ s, (s,s) ∈ deltaTriangle uE p →
      partialU D (partialV D dr) (s,s) = 0 ∧
      partialV D (partialU D (partialV D dr)) (s,s) = 0)
    (hbase : ∀ q ∈ deltaTriangle uE p, partialV D dr (min q.2 uE,q.2) = 0) :
    ∃ K ≥ 0, ∀ q ∈ deltaTriangle uE p, |partialV D dr q| ≤ K*(q.2-q.1)^3 := by
  let A := partialV D dr
  let B := partialU D A
  have hA : ContDiffOn ℝ 3 A D := contDiffOn_partialV hdr hD
  have hB : ContDiffOn ℝ 2 B D := contDiffOn_partialU hA hD
  have hV : ContDiffOn ℝ 1 (partialV D B) D := contDiffOn_partialV hB hD
  have hVV : ContinuousOn (partialV D (partialV D B)) D :=
    (contDiffOn_partialV (n := 0) hV hD).continuousOn
  obtain ⟨M,hM⟩ := (rr63Dc2I2_triangleCompact uE p).bddAbove_image (hVV.abs.mono hsub)
  let K := max M 0
  have hK : 0 ≤ K := le_max_right _ _
  have hTaylor (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) :
      |B q| ≤ K*(q.2-q.1)^2 := by
    have hmaps : MapsTo (fun t : ℝ => (q.1,t)) (Icc q.1 q.2) D :=
      fun t ht => hsub (rr63Dc2I2_triangleVertical hq ht)
    have hz := hcentre q.1 (rr63Dc2I2_triangleVertical hq ⟨le_rfl,hq.2.2.1⟩)
    rcases lt_or_eq_of_le hq.2.2.1 with hlt | heq
    · have HT := rr63Dc2I2_quadraticTaylor (K := K) hlt
        (fun t ht => rr63Dc2I2_verticalDerivative
          (hB.differentiableOn (by norm_num) _ (hmaps ht)) hmaps)
        (fun t ht => rr63Dc2I2_verticalDerivative
          (hV.differentiableOn (by norm_num) _ (hmaps ht)) hmaps)
        hz.1 hz.2
        (fun t ht => (hM (mem_image_of_mem _ (rr63Dc2I2_triangleVertical hq ht))).trans
          (le_max_left M (0:ℝ))) q.2 ⟨hlt.le,le_rfl⟩
      exact HT.trans (by
        have H := mul_le_mul_of_nonneg_right (show K/2 ≤ K by linarith) (sq_nonneg (q.2-q.1))
        nlinarith only [H])
    · rcases q with ⟨u,v⟩
      dsimp only at heq hz ⊢
      subst v
      have H : B (u,u) = 0 := hz.1
      simp [H]
  refine ⟨K,hK,?_⟩
  intro q hq
  let t := min q.2 uE
  have hqt : q.1 ≤ t := le_min hq.2.2.1 hq.2.1
  have ht : t ≤ q.2 := min_le_left _ _
  have hseg (s : ℝ) (hs : s ∈ Icc q.1 t) : (s,q.2) ∈ deltaTriangle uE p :=
    ⟨hq.1.trans hs.1,hs.2.trans (min_le_right _ _),hs.2.trans ht,hq.2.2.2⟩
  have HI := Energy2.integral_partialU_segment hD (hA.of_le (by norm_num))
    (a := q.1) (b := t) (V := q.2)
    (by simpa only [uIcc_of_le hqt] using fun s hs => hsub (hseg s hs))
  change (∫ s in q.1..t, B (s,q.2)) = A (t,q.2)-A q at HI
  rw [show A (t,q.2) = 0 from hbase q hq,zero_sub] at HI
  have hcont : ContinuousOn (fun s => |B (s,q.2)|) (Icc q.1 t) :=
    hB.continuousOn.abs.comp (by fun_prop) (fun s hs => hsub (hseg s hs))
  have HM := intervalIntegral.integral_mono_on hqt (hcont.intervalIntegrable_of_Icc (μ := volume) hqt)
    (intervalIntegrable_const (c := K*(q.2-q.1)^2)) (fun s hs => by
      refine (hTaylor _ (hseg s hs)).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr (hs.2.trans ht))
        (sub_le_sub_left hs.1 _) 2) hK)
  rw [intervalIntegral.integral_const,smul_eq_mul] at HM
  change |A q| ≤ _
  calc
    _ = |∫ s in q.1..t, B (s,q.2)| := by rw [HI,abs_neg]
    _ ≤ ∫ s in q.1..t, |B (s,q.2)| := intervalIntegral.abs_integral_le_integral_abs hqt
    _ ≤ (t-q.1)*(K*(q.2-q.1)^2) := HM
    _ ≤ (q.2-q.1)*(K*(q.2-q.1)^2) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right ht _) (by positivity)
    _ = _ := by ring


/-- Graph node RR-63-C (P63-65-RERUNS §3.3, radius bootstrap initialization):
the two mixed radius jets used for the cubic startup agree at a common
normalized centre. The third radial jet follows from the differentiated
radius wave equation; only the common centre radius, lapse and outgoing
radius derivative enter. -/
theorem rr63C_radiusBootstrapCentre {D : Set (ℝ × ℝ)} {L : ℝ}
    {r rE O OE f fE : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 3 L D O r f) (hsE : IsDoubleNullSolution 3 L D OE rE fE)
    (hp : p ∈ D) (hr : r p = 0) (hrE : rE p = 0)
    (hO : O p = 1) (hOE : OE p = 1)
    (hpv : partialV D r p = 1/2) (hpvE : partialV D rE p = 1/2) :
    let dr := radiusDifference r rE
    partialU D (partialV D dr) p = 0 ∧
      partialV D (partialU D (partialV D dr)) p = 0 := by
  intro dr
  have hD := hs.2.1
  have hrV : ContDiffOn ℝ 3 (partialV D r) D :=
    contDiffOn_partialV hs.2.2.2.1 hD
  have hrVE : ContDiffOn ℝ 3 (partialV D rE) D :=
    contDiffOn_partialV hsE.2.2.2.1 hD
  have hV : EqOn (partialV D dr) (fun q => partialV D rE q-partialV D r q) D := by
    intro q hq
    exact partialV_sub (hD q hq)
      (hsE.2.2.2.1.differentiableOn (by norm_num) q hq)
      (hs.2.2.2.1.differentiableOn (by norm_num) q hq)
  have hUV : EqOn (partialU D (partialV D dr))
      (fun q => partialU D (partialV D rE) q-partialU D (partialV D r) q) D := by
    intro q hq
    rw [partialU_congr hV hq,partialU_sub (hD q hq)
      (hrVE.differentiableOn (by norm_num) q hq) (hrV.differentiableOn (by norm_num) q hq)]
  refine ⟨(hUV hp).trans ?_,?_⟩
  · dsimp only
    have hB := (hs.2.2.2.2.2.2 p hp).2.1
    have hBE := (hsE.2.2.2.2.2.2 p hp).2.1
    rw [hr,mul_zero] at hB
    rw [hrE,mul_zero] at hBE
    linarith only [hB,hBE]
  · have hu := contDiffOn_partialU (n := 2) hrV hD
    have huE := contDiffOn_partialU (n := 2) hrVE hD
    rw [partialV_congr hUV hp,partialV_sub (hD p hp)
      (huE.differentiableOn (by norm_num) p hp) (hu.differentiableOn (by norm_num) p hp),
      (GtCore148.gt22_radiusThird_mixed_equations hsE hp).2,
      (GtCore148.gt22_radiusThird_mixed_equations hs hp).2,hr,hrE,hO,hOE,hpv,hpvE]
    ring


/-- Graph node RR-63-C (P63-65-RERUNS §3.3, bootstrap initialization):
an extra power of the null width in a numerator yields continuous
normalization by a weight that bounds the lower power from below. -/
theorem rr63C_normalizedOfPowerBound {f W : ℝ × ℝ → ℝ} {uE C K : ℝ}
    {p : ℝ × ℝ} {j : ℕ} (hC : 0 < C) (hK : 0 ≤ K)
    (hf : ContinuousOn f (deltaTriangle uE p))
    (hW : ContinuousOn W (deltaTriangle uE p))
    (hlo : ∀ q ∈ deltaTriangle uE p, C*(q.2-q.1)^j ≤ W q)
    (hhi : ∀ q ∈ deltaTriangle uE p, |f q| ≤ K*(q.2-q.1)^(j+1)) :
    ContinuousOn (fun q => f q/W q) (deltaTriangle uE p) := by
  have hz (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) (heq : q.1 = q.2) : f q = 0 := by
    have H := hhi q hq
    rw [heq,sub_self,pow_succ,mul_zero,mul_zero] at H
    exact abs_nonpos_iff.mp H
  have hp (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) (hlt : q.1 < q.2) : 0 < W q :=
    (mul_pos hC (pow_pos (sub_pos.mpr hlt) _)).trans_le (hlo q hq)
  apply rr63C_normalizedContinuous (K := K/C) hf hW hp
    (fun q hq heq => by rw [hz q hq heq,zero_div])
  intro q hq
  rcases lt_or_eq_of_le hq.2.2.1 with hh | hh
  · have hdiff := sub_pos.mpr hh
    rw [abs_div,abs_of_pos (hp q hq hh),div_le_iff₀ (hp q hq hh)]
    refine (hhi q hq).trans ?_
    calc
      _ = (K/C*(q.2-q.1))*(C*(q.2-q.1)^j) := by rw [pow_succ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlo q hq) (by positivity)
  · rw [hz q hq hh,zero_div,abs_zero,hh,sub_self,mul_zero]

end CriticalCollapse.RrChainB
