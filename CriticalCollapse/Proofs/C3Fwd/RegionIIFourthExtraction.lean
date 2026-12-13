module

public import CriticalCollapse.Proofs.C3Fwd.ExteriorTraceCalculus
public import CriticalCollapse.Proofs.Upg277.H4RiiFixedCone
public import CriticalCollapse.Proofs.Bt233.Edges

@[expose] public section
namespace CriticalCollapse.C3Fwd

-- Transport integration on the solution domain.
section
open Set MeasureTheory

/-- Graph node H4-RII (H4-CHECK L165–171): the transport FTC on
an actual smooth solution domain, with no rectangular extension of the
Region II fields. The only geometry used is containment of the ray. -/
theorem h4Rii_domain_transport {D : Set (ℝ × ℝ)} {Λ u a V : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 5 Λ D Ω r φ)
    (hr : ∀ p ∈ D, 0 < r p) (hint : D ⊆ closure (interior D))
    (hua : u ≤ a) (hmap : ∀ x ∈ Icc u a, (x,V) ∈ D) :
    ((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (u,V) =
      ((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (a,V)+
        ∫ x in u..a, ((partialV D)^[3]
          (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (x,V) := by
  let F := fun p => Real.sqrt (r p)*partialV D φ p
  let S := fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p))
  have hD : UniqueDiffOn ℝ D := hsol.2.1
  have hr4 : ContDiffOn ℝ 4 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hφ5 : ContDiffOn ℝ 5 φ D := hsol.2.2.2.2.1
  have hsqrt : ContDiffOn ℝ 4 (fun p => Real.sqrt (r p)) D :=
    hr4.sqrt (fun p hp => (hr p hp).ne')
  have hF : ContDiffOn ℝ 4 F D :=
    hsqrt.mul (Calc.contDiffOn_partialV hD hφ5)
  have hS : ContDiffOn ℝ 3 S D :=
    ((Calc.contDiffOn_partialV hD hr4).mul
      (Calc.contDiffOn_partialU hD (hφ5.of_le (by norm_num)))).div
      (contDiffOn_const.mul (hsqrt.of_le (by norm_num)))
      (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hr p hp)).ne')
  have hF1 := Calc.contDiffOn_iterate_partialV hD 3 1 hF
  have hS0 := Calc.contDiffOn_iterate_partialV hD 3 0 hS
  have hFc : ContinuousOn (fun x => ((partialV D)^[3] F) (x,V)) (Icc u a) :=
    hF1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hSc : ContinuousOn (fun x => ((partialV D)^[3] S) (x,V)) (Icc u a) :=
    hS0.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hd : ∀ x ∈ Ioo u a,
      HasDerivAt (fun x => ((partialV D)^[3] F) (x,V))
        (-((partialV D)^[3] S) (x,V)) x := by
    intro x hx
    have hline : HasDerivWithinAt (fun t : ℝ => (t,V)) (1,0) (Icc u a) x :=
      (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ V)
    have hh := (hF1.differentiableOn one_ne_zero (x,V)
      (hmap x ⟨hx.1.le,hx.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt x hline hmap
    change HasDerivWithinAt _ (partialU D ((partialV D)^[3] F) (x,V)) _ _ at hh
    rw [Trans.h4Trans_commuted hsol le_rfl hr hint (hmap x ⟨hx.1.le,hx.2.le⟩)] at hh
    exact hh.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hua hFc hd
    (hSc.neg.intervalIntegrable_of_Icc hua)
  rw [intervalIntegral.integral_neg] at hi
  change ((partialV D)^[3] F) (u,V) = _
  linarith only [hi]

/-- Graph node H4-RII (H4-CHECK L196–200): identify the frozen
third transport jet with the classical within-cone jet. This holds on
any nontrivial cone parameter set contained in the smooth domain. -/
theorem h4Rii_transport_trace {D : Set (ℝ × ℝ)} {J : Set ℝ}
    {u x : ℝ} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hJ : UniqueDiffOn ℝ J)
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 4 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hmap : ∀ v ∈ J, (u,v) ∈ D) (hx : x ∈ J) :
    ((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (u,x) =
      iteratedDerivWithin 3
        (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) J v) J x := by
  have hF : ContDiffOn ℝ 3 (fun p => Real.sqrt (r p)*partialV D φ p) D :=
    (hr.sqrt (fun p hp => (hrpos p hp).ne')).mul (Calc.contDiffOn_partialV hD hf)
  rw [Bt233.iterate_partialV_trace hJ hD hmap 3 hF x hx]
  apply iteratedDerivWithin_congr _ hx
  intro v hv
  have hd := Bt233.iterate_partialV_trace hJ hD hmap 1 (hf.of_le (by norm_num)) v hv
  simpa only [Function.iterate_one,iteratedDerivWithin_one] using
    congrArg (fun z => Real.sqrt (r (u,v))*z) hd
end

-- Bounds for lower-order products on a fixed cone.
section
open Set MeasureTheory Upg277

/-- Graph node H4-RII (H4-CHECK L196–204): all lower Leibniz
products and the inverse positive square root have finite bounds on a
fixed closed cone, chosen before V. The bounds follow from the C3 trace
and positive radius supplied by B0-REG41, without a uniform epsilon bound. -/
theorem h4Rii_lower_products_bounded {a b : ℝ} {s f : ℝ → ℝ}
    (hab : a < b) (hs : ContDiffOn ℝ 3 s (Icc a b)) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < s x) :
    ∃ B Z : ℝ, 0 < B ∧ 0 < Z ∧
      (∀ x ∈ Icc a b, |(s x)⁻¹| ≤ Z) ∧
      (∀ x ∈ Icc a b,
        |3*iteratedDerivWithin 1 s (Icc a b) x*iteratedDerivWithin 3 f (Icc a b) x+
          3*iteratedDerivWithin 2 s (Icc a b) x*iteratedDerivWithin 2 f (Icc a b) x+
          iteratedDerivWithin 3 s (Icc a b) x*derivWithin f (Icc a b) x| ≤ B) := by
  have hc (g : ℝ → ℝ) (hg : ContDiffOn ℝ 3 g (Icc a b)) (j : ℕ) (hj : j ≤ 3) :
      ContinuousOn (iteratedDerivWithin j g (Icc a b)) (Icc a b) :=
    hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab)
  have hlow : ContinuousOn
      (fun x => 3*iteratedDerivWithin 1 s (Icc a b) x*iteratedDerivWithin 3 f (Icc a b) x+
        3*iteratedDerivWithin 2 s (Icc a b) x*iteratedDerivWithin 2 f (Icc a b) x+
        iteratedDerivWithin 3 s (Icc a b) x*derivWithin f (Icc a b) x) (Icc a b) := by
    have hf1 : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) := by
      simpa only [iteratedDerivWithin_one] using hc f hf 1 (by omega)
    exact (((continuousOn_const.mul (hc s hs 1 (by omega))).mul (hc f hf 3 le_rfl)).add
      ((continuousOn_const.mul (hc s hs 2 (by omega))).mul (hc f hf 2 (by omega)))).add
      ((hc s hs 3 le_rfl).mul hf1)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hlow
  obtain ⟨Z,hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hs.continuousOn.inv₀ (fun x hx => (hpos x hx).ne'))
  refine ⟨max B 0+1,max Z 0+1,by positivity,by positivity,?_,?_⟩
  · intro x hx
    have hh := hZ x hx
    rw [Real.norm_eq_abs] at hh
    exact hh.trans
      ((le_max_left Z 0).trans (by linarith))
  · intro x hx
    have hh := hB x hx
    rw [Real.norm_eq_abs] at hh
    exact hh.trans
      ((le_max_left B 0).trans (by linarith))

/-- Graph node H4-RII (H4-CHECK L165–204): combine the exact
transport identity, R1F-INIT and the physical source-integral estimate,
then subtract the bounded lower products and divide by the positive
fixed-cone square root. The coefficient is fixed before V. Each named
input is a graph predecessor conclusion, not a fourth-jet estimate. -/
theorem h4Rii_fourth_of_transport {a u n D E K : ℝ} {s f initial curve : ℝ → ℝ}
    {q : ℝ → ℝ → ℝ}
    (ha : -1 ≤ a) (ha0 : a < 0) (hn : 4 ≤ n)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hB0REG41_s : ContDiffOn ℝ 3 s (Icc a 0))
    (hB0REG41_f : ContDiffOn ℝ 3 f (Icc a 0))
    (hB0IN41_pos : ∀ x ∈ Icc a 0, 0 < s x)
    (hB0IN41_smooth : ∀ x ∈ Ico a 0, ContDiffWithinAt ℝ 4 f (Icc a 0) x)
    (hcurve : ∀ x ∈ Ico a 0, u ≤ curve x)
    (hH4TRANS : ∀ x ∈ Ico a 0,
      iteratedDerivWithin 3 (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x =
        initial x+∫ t in u..curve x, q t x)
    (hR1FINIT : ∀ x ∈ Ico a 0, |initial x| ≤ D*|x|^(n-4))
    (hH4Bookkeeping : ∀ x ∈ Ico a 0,
      (∫ t in u..curve x, |q t x|) ≤ E*(K+|x|^(h4RiiBeta n))) :
    ∃ C_u : ℝ, 0 < C_u ∧ ∀ x ∈ Ico a 0,
      |iteratedDerivWithin 4 f (Icc a 0) x| ≤
        C_u*(1+|x|^(min (0:ℝ) (h4RiiBeta n))) := by
  obtain ⟨B,Z,hB,hZ,hZbound,hBbound⟩ := h4Rii_lower_products_bounded ha0
    hB0REG41_s hB0REG41_f hB0IN41_pos
  let C_u := Z*(D+E*(K+1)+B+1)
  have hCU : 0 < C_u := by dsimp [C_u]; positivity
  refine ⟨C_u,hCU,?_⟩
  intro x hx
  have hx' : x ∈ Icc a 0 := ⟨hx.1,hx.2.le⟩
  have hxpos : 0 < |x| := abs_pos.mpr hx.2.ne
  have hx1 : |x| ≤ 1 := by rw [abs_of_neg hx.2]; linarith only [hx.1,ha]
  have hinit : |initial x| ≤ D := (hR1FINIT x hx).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one hxpos.le hx1 (by linarith only [hn])) hD)
  have hpow : |x|^(h4RiiBeta n) ≤ |x|^(min (0:ℝ) (h4RiiBeta n)) :=
    Real.rpow_le_rpow_of_exponent_ge hxpos hx1 (min_le_right _ _)
  have hint := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t => q t x) (μ := volume) (hcurve x hx)
  simp only [Real.norm_eq_abs] at hint
  have hY : |iteratedDerivWithin 3
      (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x| ≤
        D+E*(K+|x|^(min (0:ℝ) (h4RiiBeta n))) := by
    rw [hH4TRANS x hx]
    exact (abs_add_le _ _).trans (add_le_add hinit
      ((hint.trans (hH4Bookkeeping x hx)).trans (by gcongr)))
  let L := 3*iteratedDerivWithin 1 s (Icc a 0) x*iteratedDerivWithin 3 f (Icc a 0) x+
    3*iteratedDerivWithin 2 s (Icc a 0) x*iteratedDerivWithin 2 f (Icc a 0) x+
    iteratedDerivWithin 3 s (Icc a 0) x*derivWithin f (Icc a 0) x
  have hid := h4Rii_fourth_identity ha0 hx' (hB0REG41_s x hx') (hB0IN41_smooth x hx)
  have heq : iteratedDerivWithin 4 f (Icc a 0) x = (s x)⁻¹*
      (iteratedDerivWithin 3 (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x-L) := by
    rw [hid]
    dsimp [L]
    field_simp [(hB0IN41_pos x hx').ne']
    ring
  rw [heq,abs_mul]
  calc _ ≤ Z*(|iteratedDerivWithin 3
          (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x|+|L|) := by
         exact mul_le_mul (hZbound x hx') (abs_sub _ _) (abs_nonneg _) hZ.le
       _ ≤ Z*(D+E*(K+|x|^(min (0:ℝ) (h4RiiBeta n)))+B) := by
         gcongr
         exact hBbound x hx'
       _ ≤ C_u*(1+|x|^(min (0:ℝ) (h4RiiBeta n))) := by
         dsimp [C_u]
         rw [mul_assoc]
         apply mul_le_mul_of_nonneg_left _ hZ.le
         have hv : 0 ≤ |x|^(min (0:ℝ) (h4RiiBeta n)) := by positivity
         have hN : 0 ≤ D+E*K+B+1 := by positivity
         nlinarith only [mul_nonneg hN hv,hE]
end

-- The fourth scalar estimate on a fixed Region II cone.
section
open Set MeasureTheory Upg277 Filter Topology

/-- Graph node H4-RII (H4-CHECK L165–204): the full fixed-cone
fourth-scalar estimate from the exact R1F-INIT boundary bound and the
physical source-integral conclusion of H4-RII#exponent-bookkeeping.
Transport, lower products, division by sqrt(r), and agreement between
frozen and classical within-cone jets are proved here. The smooth
B0-SOL input is on the actual domain; no rectangular extension is used.
The R1F-U restriction remains explicit, and constants precede V. -/
theorem h4Rii_of_inputs {D : Set (ℝ × ℝ)} {Λ a u UF A E K : ℝ}
    {n : ℕ} {Ω r φ : ℝ × ℝ → ℝ} {curve : ℝ → ℝ}
    (hn : 4 ≤ n) (ha : -1 ≤ a) (ha0 : a < 0)
    (_hR1FU : -UF ≤ u) (_hUF : 0 < UF)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hB0SOL : IsDoubleNullSolution 5 Λ D Ω r φ)
    (hD : D ⊆ closure (interior D)) (hr : ∀ p ∈ D, 0 < r p)
    (hcone : ∀ x ∈ Ico a 0, (u,x) ∈ D)
    (hcurve : ∀ x ∈ Ico a 0, u ≤ curve x)
    (hray : ∀ x ∈ Ico a 0, ∀ t ∈ Icc u (curve x), (t,x) ∈ D)
    (hB0REG41_r : ContDiffOn ℝ 4 (fun x => r (u,x)) (Icc a 0))
    (hB0REG41_phi : ContDiffOn ℝ 3 (fun x => φ (u,x)) (Icc a 0))
    (hB0IN41_pos : ∀ x ∈ Icc a 0, 0 < r (u,x))
    (hR1FINIT : ∀ x ∈ Ico a 0,
      |((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (curve x,x)| ≤
        A*|x|^((n:ℝ)-4))
    (hH4Bookkeeping : ∀ x ∈ Ico a 0,
      (∫ t in u..curve x, |((partialV D)^[3]
        (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (t,x)|) ≤
          E*(K+|x|^(h4RiiBeta n))) :
    ∃ C_u : ℝ, 0 < C_u ∧ ∀ x ∈ Ico a 0,
      |iteratedDerivWithin 4 (fun v => φ (u,v)) (Icc a 0) x| ≤
        C_u*(1+|x|^(min (0:ℝ) (h4RiiBeta n))) := by
  let f := fun x => φ (u,x)
  let s := fun x => Real.sqrt (r (u,x))
  let F := fun p => Real.sqrt (r p)*partialV D φ p
  let q := fun t x => ((partialV D)^[3]
    (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (t,x)
  let initial := fun x => ((partialV D)^[3] F) (curve x,x)
  have hunique : UniqueDiffOn ℝ D := hB0SOL.2.1
  have hφ4 : ContDiffOn ℝ 4 φ D := hB0SOL.2.2.2.2.1.of_le (by norm_num)
  have hr3 : ContDiffOn ℝ 3 r D := hB0SOL.2.2.2.1.of_le (by norm_num)
  have hset (x : ℝ) (hx : x ∈ Ico a 0) : Ico a 0 =ᶠ[𝓝 x] Icc a 0 := by
    filter_upwards [Iio_mem_nhds hx.2] with y hy
    apply propext
    exact ⟨fun h => ⟨h.1,h.2.le⟩,fun h => ⟨h.1,hy⟩⟩
  have hfneg : ContDiffOn ℝ 4 f (Ico a 0) :=
    hφ4.comp (contDiffOn_const.prodMk contDiffOn_id) hcone
  have htrace (x : ℝ) (hx : x ∈ Ico a 0) :
      ((partialV D)^[3] F) (u,x) =
        iteratedDerivWithin 3 (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x := by
    have ht := h4Rii_transport_trace hunique (uniqueDiffOn_Ico a 0) hr3 hφ4 hr hcone hx
    change ((partialV D)^[3] F) (u,x) =
      iteratedDerivWithin 3 (fun v => s v*derivWithin f (Ico a 0) v) (Ico a 0) x at ht
    rw [ht]
    have he : EqOn (fun v => s v*derivWithin f (Ico a 0) v)
        (fun v => s v*derivWithin f (Icc a 0) v) (Ico a 0) := by
      intro y hy
      exact congrArg (fun z => s y*z) (derivWithin_congr_set (f := f) (hset y hy))
    rw [iteratedDerivWithin_congr he hx]
    exact congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ℝ) ℝ => M (fun _ => 1))
      (iteratedFDerivWithin_congr_set (𝕜 := ℝ) (hset x hx) 3)
  have htransport : ∀ x ∈ Ico a 0,
      iteratedDerivWithin 3 (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x =
        initial x+∫ t in u..curve x, q t x := by
    intro x hx
    rw [← htrace x hx]
    exact h4Rii_domain_transport hB0SOL hr hD (hcurve x hx) (hray x hx)
  exact h4Rii_fourth_of_transport ha ha0 (by exact_mod_cast hn) hA hE hK
    ((hB0REG41_r.of_le (by norm_num)).sqrt (fun x hx => (hB0IN41_pos x hx).ne'))
    hB0REG41_phi (fun x hx => Real.sqrt_pos.mpr (hB0IN41_pos x hx))
    (fun x hx => (hfneg x hx).congr_set (hset x hx)) hcurve htransport hR1FINIT hH4Bookkeeping

/-- Graph nodes H4-RII/H4-GLUE (H4-CHECK L196–204,259–262):
the pointwise Region II exponent is exactly the exponent consumed by
pasting: minus 9/23 at n=4 and zero for every integer n at least five. -/
theorem h4Rii_bound_for_pasting {n : ℕ} {a : ℝ} {f : ℝ → ℝ}
    (hn : 4 ≤ n)
    (hH4RII : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ico a 0,
      |iteratedDerivWithin 4 f (Icc a 0) x| ≤
        C*(1+|x|^(min (0:ℝ) (h4RiiBeta n)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ico a 0,
      |iteratedDerivWithin 4 f (Icc a 0) x| ≤
        C*(1+|x|^(CextO.forwardHolderExponent n-1)) := by
  obtain ⟨C,hC,hbound⟩ := hH4RII
  exact ⟨C,hC.le,by simpa only [h4Rii_source_exponent hn] using hbound⟩
end

end CriticalCollapse.C3Fwd
