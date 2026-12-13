module

public import CriticalCollapse.Proofs.RrChainB.TruncatedEnergy

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3, RR-63D-C2 §2.4):
continuity on Delta gives integrability of its incoming slices, including
the moving min(t,u_eps) endpoint. -/
theorem rr63C_truncatedIncomingIntegrable {u v uE : ℝ} (huv : u ≤ v) (huE : u ≤ uE)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (deltaTriangle uE (u,v))) :
    IntervalIntegrable (fun t => ∫ s in u..min t uE, f (s,t)) volume u v := by
  let T := deltaTriangle uE (u,v)
  let F : C(T,ℝ) := ⟨fun q => f q,hf.domRestrict⟩
  obtain ⟨H,hH⟩ := F.exists_restrict_eq (rr63Dc2I2_triangleCompact uE (u,v)).isClosed
  have he : ∀ q ∈ T, H q = f q := by
    intro q hq
    exact congrArg (fun G : C(T,ℝ) => G ⟨q,hq⟩) hH
  let I := fun t : ℝ => (min t uE-u)*∫ x in (0:ℝ)..1, H (u+(min t uE-u)*x,t)
  have hIc : Continuous I := by
    have hc : Continuous (fun q : ℝ × ℝ => H (u+(min q.1 uE-u)*q.2,q.1)) := by fun_prop
    have hi := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun t : ℝ => fun x : ℝ => H (u+(min t uE-u)*x,t)) (s := Icc (0:ℝ) 1)
      hc isCompact_Icc
    have hi' : Continuous (fun t : ℝ => ∫ x in (0:ℝ)..1, H (u+(min t uE-u)*x,t)) := by
      simpa only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
        integral_Icc_eq_integral_Ioc] using hi
    exact ((continuous_id.min continuous_const).sub continuous_const).mul hi'
  have hIe : ∀ t ∈ Icc u v, I t = ∫ s in u..min t uE, f (s,t) := by
    intro t ht
    have hh := intervalIntegral.smul_integral_comp_add_mul (f := fun s => H (s,t))
      (a := (0:ℝ)) (b := (1:ℝ)) (min t uE-u) u
    simp only [mul_zero,add_zero,mul_one,add_sub_cancel,smul_eq_mul] at hh
    change I t = ∫ s in u..min t uE, H (s,t) at hh
    rw [hh]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (le_min ht.1 huE)] at hs
    exact he (s,t) ⟨hs.1,hs.2.trans (min_le_right _ _),hs.2.trans (min_le_left _ _),ht.2⟩
  exact (hIc.continuousOn.congr (fun t ht => (hIe t ht).symm)).intervalIntegrable_of_Icc huv

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3, RR-63D-C2 §2.4):
the sum of the two continuous source densities integrates linearly. -/
theorem rr63C_truncatedIntegralAdd {u v uE : ℝ} (huv : u ≤ v) (huE : u ≤ uE)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (deltaTriangle uE (u,v)))
    (hg : ContinuousOn g (deltaTriangle uE (u,v))) :
    (∫ s in u..min v uE, ∫ t in s..v, (f (s,t)+g (s,t))) =
      (∫ s in u..min v uE, ∫ t in s..v, f (s,t))+
        ∫ s in u..min v uE, ∫ t in s..v, g (s,t) := by
  simpa only [Pi.neg_apply,sub_neg_eq_add,intervalIntegral.integral_neg] using
    rr63C_truncatedIntegralSub huv huE hf hg.neg

/-- Graph nodes RR-63-C/RR-63-DC2-I2 (P63 §3.3, RR-63D-C2 §2.4):
slicing the actual two truncated fluxes bounds the density integral by
twice the triangle width times an energy upper bound on that triangle. -/
theorem rr63C_truncatedDensityBound {D : Set (ℝ × ℝ)} {u v uE B : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (huv : u ≤ v) (huE : u ≤ uE) (hsub : deltaTriangle uE (u,v) ⊆ D)
    (hE : ∀ q ∈ deltaTriangle uE (u,v), deltaEnergy D f uE q ≤ B) :
    (∫ s in u..min v uE, ∫ t in s..v,
      ((partialV D f (s,t))^2+(partialU D f (s,t))^2)) ≤ 2*(v-u)*B := by
  let A := fun q => (partialV D f q)^2
  let C := fun q => (partialU D f q)^2
  have hA : ContinuousOn A (deltaTriangle uE (u,v)) :=
    ((contDiffOn_partialV (n := 1) hf hD).continuousOn.pow 2).mono hsub
  have hC : ContinuousOn C (deltaTriangle uE (u,v)) :=
    ((contDiffOn_partialU (n := 1) hf hD).continuousOn.pow 2).mono hsub
  have hB : 0 ≤ B := by
    have H := hE (u,u) ⟨le_rfl,huE,le_rfl,huv⟩
    simpa only [deltaEnergy,min_eq_left huE,intervalIntegral.integral_same,zero_add] using H
  have hIA := intervalIntegral.integral_mono_on (le_min huv huE)
    (rr63C_truncatedIntegrable huv huE hA) (intervalIntegrable_const (c := B))
    (fun s hs => by
      have H := hE (s,v) ⟨hs.1,hs.2.trans (min_le_right _ _),
        hs.2.trans (min_le_left _ _),le_rfl⟩
      have hn : 0 ≤ ∫ x in s..min v uE, (partialU D f (x,v))^2 :=
        intervalIntegral.integral_nonneg hs.2 (fun _ _ => sq_nonneg _)
      dsimp only [deltaEnergy] at H
      dsimp only [A]
      linarith only [H,hn])
  have hIC := intervalIntegral.integral_mono_on huv
    (rr63C_truncatedIncomingIntegrable huv huE hC) (intervalIntegrable_const (c := B))
    (fun t ht => by
      have H := hE (u,t) ⟨le_rfl,huE,ht.1,ht.2⟩
      have hn : 0 ≤ ∫ x in u..t, (partialV D f (u,x))^2 :=
        intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
      dsimp only [deltaEnergy] at H
      dsimp only [C]
      linarith only [H,hn])
  rw [← rr63C_truncatedSwap huv huE hC] at hIC
  rw [rr63C_truncatedIntegralAdd huv huE hA hC]
  rw [intervalIntegral.integral_const] at hIA hIC
  simp only [smul_eq_mul] at hIA hIC
  have H := mul_le_mul_of_nonneg_right (min_le_left v uE) hB
  linarith only [hIA,hIC,H]

/-- Graph node RR-63-DC2-I2, F-term (RR-63D-C2 §2.4): the exact
truncated triangle area is at most half the square of its null width. -/
theorem rr63Dc2I2_triangleArea {u v uE M : ℝ} (hM : 0 ≤ M) :
    (∫ s in u..min v uE, ∫ _ in s..v, M) ≤ M*(v-u)^2/2 := by
  have hInt : (∫ s in u..min v uE, ∫ _ in s..v, M) =
      M*((v-u)^2-(v-min v uE)^2)/2 := by
    simp_rw [intervalIntegral.integral_const,smul_eq_mul]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (f := fun _ : ℝ => v) (g := fun x : ℝ => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const,smul_eq_mul,integral_id]
    ring
  rw [hInt]
  nlinarith only [mul_nonneg hM (sq_nonneg (v-min v uE))]

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §2.4): the cubic density and
forcing majorants integrate with the precise source width and area costs. -/
theorem rr63Dc2I2_majorantIntegral {D : Set (ℝ × ℝ)} {u v uE B L G : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (huv : u ≤ v) (huE : u ≤ uE) (hsub : deltaTriangle uE (u,v) ⊆ D)
    (hE : ∀ q ∈ deltaTriangle uE (u,v), deltaEnergy D f uE q ≤ B)
    (hL : 0 ≤ L) (hG : 0 ≤ G) :
    (∫ s in u..min v uE, ∫ t in s..v,
      (L*((partialV D f (s,t))^2+(partialU D f (s,t))^2)+G)) ≤
      2*L*(v-u)*B+G*(v-u)^2/2 := by
  have hc : ContinuousOn (fun q => (partialV D f q)^2+(partialU D f q)^2)
      (deltaTriangle uE (u,v)) :=
    (((contDiffOn_partialV (n := 1) hf hD).continuousOn.pow 2).add
      ((contDiffOn_partialU (n := 1) hf hD).continuousOn.pow 2)).mono hsub
  rw [rr63C_truncatedIntegralAdd huv huE (hc.const_mul L) continuousOn_const]
  simp_rw [intervalIntegral.integral_const_mul]
  have H := add_le_add
    (mul_le_mul_of_nonneg_left (rr63C_truncatedDensityBound hD hf huv huE hsub hE) hL)
    (rr63Dc2I2_triangleArea (u := u) (v := v) (uE := uE) hG)
  nlinarith only [H]

/-- Graph node RR-63-DC2-I2, F-term (RR-63D-C2 §2.4): the source
forcing majorant gives C1=24 CF squared after the width-to-radius
comparison. This constant is independent of the qualitative Taylor K. -/
theorem rr63Dc2I2_forcingArea {u v uE R Z CF eps theta : ℝ}
    (huv : u ≤ v) (hR : 0 ≤ R) (hgap : v-u ≤ 4*R) :
    (∫ s in u..min v uE, ∫ _ in s..v, 3*CF^2*eps^2*theta⁻¹^2*R^3*Z^2) ≤
      24*CF^2*eps^2*theta⁻¹^2*R^5*Z^2 := by
  have H := rr63Dc2I2_triangleArea (u := u) (v := v) (uE := uE)
    (show 0 ≤ 3*CF^2*eps^2*theta⁻¹^2*R^3*Z^2 by positivity)
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr huv) hgap 2
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 3*CF^2*eps^2*theta⁻¹^2*R^3*Z^2/2 by positivity)
  nlinarith only [H,hm]

end CriticalCollapse.RrChainB
