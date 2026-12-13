module

public import CriticalCollapse.Proofs.RrChainB.WeightedDeltaBounds

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set Filter Topology DoubleNull

/-- Graph node RR-63-DC2, D2v (RR-63D-C2 §3.5–3.6): the exact
second outgoing derivative of sqrt(r) f at a positive-radius point.
Regularity is local within D, so no differentiability of sqrt at the
centre is required. -/
theorem rr63Dc2_weightedSecondIdentity {D : Set (ℝ × ℝ)}
    {r f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < r p) :
    partialV D (partialV D (fun q => Real.sqrt (r q)*f q)) p =
      Real.sqrt (r p)*partialV D (partialV D f) p+
      partialV D r p*partialV D f p/Real.sqrt (r p)+
      f p*partialV D (partialV D r) p/(2*Real.sqrt (r p))-
      f p*(partialV D r p)^2/(4*(Real.sqrt (r p))^3) := by
  let S := fun q => Real.sqrt (r q)
  let A := fun q => partialV D r q/(2*S q)
  have dr := hr.differentiableOn (by norm_num) p hp
  have df := hf.differentiableOn (by norm_num) p hp
  have dS : DifferentiableWithinAt ℝ S D p := dr.sqrt hrp.ne'
  have drv := differentiableWithinAt_partialV hr hD hp
  have dfv := differentiableWithinAt_partialV hf hD hp
  have hSp : S p ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have dA : DifferentiableWithinAt ℝ A D p :=
    Cont180.dwa_div drv (dS.const_mul 2) (mul_ne_zero (by norm_num) hSp)
  have eS : partialV D S p = partialV D r p/(2*S p) :=
    Rij276.partialV_sqrt (hD p hp) dr hrp.ne'
  have eA : partialV D A p = partialV D (partialV D r) p/(2*S p)-
      (partialV D r p)^2/(4*(S p)^3) := by
    rw [show A = (fun q => partialV D r q/(2*S q)) from rfl,
      Cont180.partialV_div' (hD p hp) (mul_ne_zero (by norm_num) hSp) drv (dS.const_mul 2),
      GT03.partialV_const_mul 2 (hD p hp) dS,eS]
    field_simp
    ring
  have heq : (partialV D (fun q => S q*f q)) =ᶠ[𝓝[D] p]
      (fun q => A q*f q+S q*partialV D f q) := by
    filter_upwards [self_mem_nhdsWithin,(hr.continuousOn p hp).eventually_const_lt hrp] with q hq hpos
    rw [partialV_mul (hD q hq) ((hr.differentiableOn (by norm_num) q hq).sqrt hpos.ne')
      (hf.differentiableOn (by norm_num) q hq),Rij276.partialV_sqrt (hD q hq)
      (hr.differentiableOn (by norm_num) q hq) hpos.ne']
  have H := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
    (heq.fderivWithin_eq_of_mem hp)
  change partialV D (partialV D (fun q => S q*f q)) p =
    partialV D (fun q => A q*f q+S q*partialV D f q) p at H
  rw [H,partialV_add (f := fun q => A q*f q) (g := fun q => S q*partialV D f q)
      (hD p hp) (dA.mul df) (dS.mul dfv),
    partialV_mul (hD p hp) dA df,partialV_mul (hD p hp) dS dfv,eA,eS]
  dsimp only [A,S]
  ring

/-- Graph node RR-63-DC2, centre limit (RR-63D-C2 §3.5): quadratic
scalar vanishing and linear first-jet vanishing remove every apparent
singularity in the second weighted derivative expression. -/
theorem rr63Dc2_secondTrace_bound {R f b c p a F B P A : ℝ}
    (hR : 0 ≤ R) (hF : 0 ≤ F) (_hB : 0 ≤ B) (hP : 0 ≤ P)
    (_hA : 0 ≤ A) (hf : |f| ≤ F*R^2) (hb : |b| ≤ B*R)
    (hp : |p| ≤ P) (ha : |a| ≤ A) :
    |Real.sqrt R*c+p*b/Real.sqrt R+f*a/(2*Real.sqrt R)-
      f*p^2/(4*(Real.sqrt R)^3)| ≤
      Real.sqrt R*(|c|+P*B+F*A*R/2+F*P^2/4) := by
  by_cases hz : R = 0
  · simp [hz]
  have hS : 0 < Real.sqrt R := Real.sqrt_pos.mpr (lt_of_le_of_ne hR (Ne.symm hz))
  have hsq := Real.sq_sqrt hR
  have hpb : |p*b/Real.sqrt R| ≤ Real.sqrt R*(P*B) := by
    rw [abs_div,abs_mul,abs_of_pos hS]
    apply (div_le_iff₀ hS).2
    have H := mul_le_mul hp hb (abs_nonneg b) hP
    calc
      _ ≤ P*(B*R) := H
      _ = P*B*(Real.sqrt R)^2 := by rw [hsq]; ring
      _ = _ := by ring
  have hfa : |f*a/(2*Real.sqrt R)| ≤ Real.sqrt R*(F*A*R/2) := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.sqrt R)]
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.sqrt R)).2
    have H := mul_le_mul hf ha (abs_nonneg a) (by positivity)
    calc
      _ ≤ F*R^2*A := H
      _ = F*A*R*(Real.sqrt R)^2 := by rw [hsq]; ring
      _ = _ := by ring
  have hfp : |f*p^2/(4*(Real.sqrt R)^3)| ≤ Real.sqrt R*(F*P^2/4) := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < 4*(Real.sqrt R)^3)]
    apply (div_le_iff₀ (by positivity : 0 < 4*(Real.sqrt R)^3)).2
    have H := mul_le_mul hf (pow_le_pow_left₀ (abs_nonneg p) hp 2)
      (by positivity) (by positivity)
    have hpow : (Real.sqrt R)^4 = R^2 := by nlinarith only [sq_nonneg ((Real.sqrt R)^2-R),hsq]
    calc
      _ ≤ F*R^2*P^2 := H
      _ = _ := by rw [← hpow]; ring
  have H0 := abs_sub (Real.sqrt R*c+p*b/Real.sqrt R+f*a/(2*Real.sqrt R))
    (f*p^2/(4*(Real.sqrt R)^3))
  have H1 := abs_add_le (Real.sqrt R*c+p*b/Real.sqrt R) (f*a/(2*Real.sqrt R))
  have H2 := abs_add_le (Real.sqrt R*c) (p*b/Real.sqrt R)
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg R)] at H2
  linarith only [H0,H1,H2,hpb,hfa,hfp]

/-- Graph node RR-63-DC2, centre endpoint (RR-63D-C2 §3.5): the
second weighted expression is continuous on the closed null segment,
including any zero-radius endpoint. This proves the endpoint limit from
the displayed scalar/first-jet vanishing; no second derivative of sqrt
at zero is asserted. -/
theorem rr63Dc2_secondTraceContinuous {I : Set ℝ}
    {r f b c p a : ℝ → ℝ} {F B P A : ℝ}
    (hr : ContinuousOn r I) (hf : ContinuousOn f I) (hb : ContinuousOn b I)
    (hc : ContinuousOn c I) (hp : ContinuousOn p I) (ha : ContinuousOn a I)
    (hF : 0 ≤ F) (hB : 0 ≤ B) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hr0 : ∀ t ∈ I, 0 ≤ r t)
    (hfbound : ∀ t ∈ I, |f t| ≤ F*(r t)^2)
    (hbbound : ∀ t ∈ I, |b t| ≤ B*r t)
    (hpbound : ∀ t ∈ I, |p t| ≤ P) (habound : ∀ t ∈ I, |a t| ≤ A) :
    ContinuousOn (fun t => Real.sqrt (r t)*c t+p t*b t/Real.sqrt (r t)+
      f t*a t/(2*Real.sqrt (r t))-f t*(p t)^2/(4*(Real.sqrt (r t))^3)) I := by
  intro t ht
  by_cases hz : r t = 0
  · have hlim : Tendsto
        (fun s => Real.sqrt (r s)*(|c s|+P*B+F*A*r s/2+F*P^2/4))
        (𝓝[I] t) (𝓝 0) := by
      have H := ((hr t ht).sqrt.mul
        ((((hc t ht).abs.add (continuousWithinAt_const (b := P*B))).add
          (((hr t ht).const_mul (F*A)).div_const 2)).add
          (continuousWithinAt_const (b := F*P^2/4)))).tendsto
      simpa only [Pi.mul_def,Pi.add_def,hz,Real.sqrt_zero,zero_mul] using H
    have hbound : ∀ᶠ s in 𝓝[I] t,
        ‖Real.sqrt (r s)*c s+p s*b s/Real.sqrt (r s)+
          f s*a s/(2*Real.sqrt (r s))-f s*(p s)^2/(4*(Real.sqrt (r s))^3)‖ ≤
          Real.sqrt (r s)*(|c s|+P*B+F*A*r s/2+F*P^2/4) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact rr63Dc2_secondTrace_bound (hr0 s hs) hF hB hP hA
        (hfbound s hs) (hbbound s hs) (hpbound s hs) (habound s hs)
    have H := squeeze_zero_norm' hbound hlim
    change Tendsto _ _ _
    simpa only [hz,Real.sqrt_zero,mul_zero,zero_mul,div_zero,add_zero,
      zero_pow (by decide : 3 ≠ 0),sub_zero] using H
  · have hs : 0 < Real.sqrt (r t) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (hr0 t ht) (Ne.symm hz))
    have hroot := (hr t ht).sqrt
    exact (((hroot.mul (hc t ht)).add (((hp t ht).mul (hb t ht)).div hroot hs.ne')).add
      (((hf t ht).mul (ha t ht)).div (hroot.const_mul 2) (by positivity))).sub
      (((hf t ht).mul ((hp t ht).pow 2)).div ((hroot.pow 3).const_mul 4) (by positivity))

end CriticalCollapse.RrChainB
