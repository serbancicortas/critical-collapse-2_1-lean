module

public import CriticalCollapse.Proofs.RrChainA.FirstLapseTransport
public import CriticalCollapse.Proofs.Rij276.LapseKernels
public import CriticalCollapse.Proofs.Rij276.LapseWeights

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory Rij276

/-- R63B-4 K2a–K2b and RR-F1-L1 (arXiv v1 L.1203–1204):
the clean K1 derivatives and crude lapse bound give the three kernels
for the first-jet lapse forcing, before a boundary term is added. -/
theorem rrF1L1_firstForcingMajorant {U V d δ A C Λ O fu fv gu gv : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hδ : 0 ≤ δ)
    (hA : 0 ≤ A) (hO : 0 ≤ O)
    (hΩ : O ≤ C*(U/V)^d)
    (hu : |fu-gu| ≤ A*U^δ)
    (hv : |fv-gv| ≤ A*(U*(U/V)^d+U^δ))
    (hgu : |gu| ≤ U⁻¹) (hgv : |gv| ≤ (U*V)^(-(1:ℝ)/2)) :
    |-(fu*fv-gu*gv)+(Λ/2)*O| ≤
      ((1+A)*A+|Λ|/2*C)*(U/V)^d+
      ((1+A)*A)*U^(δ-1)+A*(U^δ*(U*V)^(-(1:ℝ)/2)) := by
  have hpow : U^δ ≤ U⁻¹ := (Real.rpow_le_one hU.le hU1 hδ).trans
    ((one_le_inv₀ hU).2 hU1)
  have hfu : |fu| ≤ (1+A)/U := by
    have htri := abs_add_le (fu-gu) gu
    rw [sub_add_cancel] at htri
    rw [div_eq_mul_inv]
    nlinarith only [htri,hu,hgu,mul_le_mul_of_nonneg_left hpow hA]
  have hsum : fu*fv-gu*gv = fu*(fv-gv)+(fu-gu)*gv := by ring
  have hfirst := mul_le_mul hfu hv (abs_nonneg _) (show 0 ≤ (1+A)/U by positivity)
  have hsecond := mul_le_mul hu hgv (abs_nonneg _) (show 0 ≤ A*U^δ by positivity)
  have hthird := mul_le_mul_of_nonneg_left hΩ (show 0 ≤ |Λ|/2 by positivity)
  have htri := abs_add_le (-(fu*fv-gu*gv)) ((Λ/2)*O)
  have hprod := abs_add_le (fu*(fv-gv)) ((fu-gu)*gv)
  rw [abs_neg,hsum,abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hO] at htri
  rw [abs_mul,abs_mul] at hprod
  have heq : ((1+A)/U)*(A*(U*(U/V)^d+U^δ)) =
      (1+A)*A*(U/V)^d+(1+A)*A*U^(δ-1) := by
    rw [Real.rpow_sub_one hU.ne']
    field_simp
  rw [heq] at hfirst
  rw [hsum]
  nlinarith only [htri,hprod,hfirst,hsecond,hthird]

/-- R63B-4 K2a and RR-F1-L1, Rule U (RR-63B-STEPS L195):
the integral of the absolute forcing over the clipped incoming segment
is bounded by the full nonnegative kernel integral. -/
theorem rrF1L1_firstForcingClippedIntegral {u b v d δ A B C : ℝ}
    (hub : u ≤ b) (hbv : b ≤ v) (hv : v < 0) (hd : 0 ≤ d) (hδ : 0 < δ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume u b)
    (hBound : ∀ s ∈ Icc u b,
      |F s| ≤ A*(|s|/|v|)^d+B*|s|^(δ-1)+C*(|s|^δ*|s*v|^(-(1:ℝ)/2))) :
    |∫ s in u..b, F s| ≤
      A*|u| *(|u|/|v|)^d+(B/δ)*|u|^δ+2*C*|u|^δ*Real.sqrt (|u|/|v|) := by
  let K := fun s : ℝ => A*(|s|/|v|)^d+B*|s|^(δ-1)+C*(|s|^δ*|s*v|^(-(1:ℝ)/2))
  have huv := hub.trans hbv
  have hK : ContinuousOn K (Icc u v) := by
    have hratio : ContinuousOn (fun s => (|s|/|v|)^d) (Icc u v) :=
      (continuous_abs.continuousOn.div_const _).rpow_const (fun s hs =>
        Or.inl (div_pos (abs_pos.mpr (hs.2.trans_lt hv).ne) (abs_pos.mpr hv.ne)).ne')
    have hprod : ContinuousOn (fun s => |s*v|^(-(1:ℝ)/2)) (Icc u v) :=
      ((continuous_abs.comp (continuous_id.mul continuous_const)).continuousOn).rpow_const
        (fun s hs => Or.inl (abs_ne_zero.mpr (mul_ne_zero (hs.2.trans_lt hv).ne hv.ne)))
    exact (((hratio.const_mul A).add
      ((negative_segment_power_continuous hv).const_mul B)).add
      (((negative_segment_power_continuous hv).mul hprod).const_mul C))
  have hKuv := hK.intervalIntegrable_of_Icc (μ := volume) huv
  have hKub := (hK.mono (Icc_subset_Icc_right hbv)).intervalIntegrable_of_Icc (μ := volume) hub
  have hKbv := (hK.mono (Icc_subset_Icc_left hub)).intervalIntegrable_of_Icc (μ := volume) hbv
  have hnonneg : 0 ≤ ∫ s in b..v, K s :=
    intervalIntegral.integral_nonneg hbv (fun s _ => by dsimp [K]; positivity)
  have hmono := intervalIntegral.integral_mono_on hub hF.abs hKub hBound
  calc
    _ ≤ ∫ s in u..b, |F s| := intervalIntegral.abs_integral_le_integral_abs hub
    _ ≤ ∫ s in u..b, K s := hmono
    _ ≤ ∫ s in u..v, K s := by
      have heq := intervalIntegral.integral_add_adjacent_intervals hKub hKbv
      linarith only [heq,hnonneg]
    _ ≤ _ := incoming_lapse_kernel_integral huv hv hd hδ hA hB hC

open DoubleNull GarfExact Ri211 Riabc272

/-- R63B-4 K2a and RR-F1-L1 (arXiv v1 L.1203, RR-F1-DOWNSTREAM L50–58):
on the clipped off-centre segment the actual first lapse wave forcing
has the incoming source weight. The scalar K1 bounds and crude lapse
comparison refer to the same solution and its within-domain derivatives. -/
theorem rrF1L1_firstForcingOnSegment {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {c K uIn Λ A C : ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hG : G ⊆ regionK (c^2) K uIn) (hK : 0 < K)
    (hc : 1/2 ≤ c^2) (hc1 : c^2 < 1) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    let δ := (1-c^2)*(3+2*c^2)/2
    let f := fun q => φ q-phi c q
    let L := logLapseError Ω c
    (∀ q ∈ G, |q.1| ≤ 1 ∧
      Ω q ≤ C*(|q.1|/|q.2|)^(c^2) ∧
      |partialU G f q| ≤ A*|q.1|^δ ∧
      |partialV G f q| ≤ A*(|q.1| *(|q.1|/|q.2|)^(c^2)+|q.1|^δ)) →
    ∀ p ∈ G, ∀ b, p.1 ≤ b → b ≤ p.2 →
      (∀ s ∈ Icc p.1 b, (s,p.2) ∈ G) →
      |∫ s in p.1..b, partialU G (partialV G L) (s,p.2)| ≤
        ((((1+A)*A+|Λ|/2*C)*K^(1/2-c^2))+((1+A)*A)/δ+2*A)*
          (|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) := by
  intro δ f L hRows p hp b hub hbv hseg
  have hD0 := hG.trans (regionK_subset_D0 hK)
  have hsG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (mul_pos (sub_pos.mpr hc1) (by positivity)) (by norm_num)
  have hcAbs : |c| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg c) zero_le_one,sq_abs,one_pow]
    exact hc1.le
  have hQ (q : ℝ × ℝ) (hq : q ∈ G) :
      |partialU G (partialV G L) q| ≤
        ((1+A)*A+|Λ|/2*C)*(|q.1|/|q.2|)^(c^2) +
        ((1+A)*A)*|q.1|^(δ-1)+A*(|q.1|^δ*|q.1*q.2|^(-(1:ℝ)/2)) := by
    have hp0 := hD0 hq
    obtain ⟨hu1,hΩ,hu,hv⟩ := hRows q hq
    have hGDiff := (garfExact_smooth c).2.differentiableOn (by norm_num)
    have eU := Model2.partialU_subset hD0 hs.2.1 hq (hGDiff _ hp0)
    have eV := Model2.partialV_subset hD0 hs.2.1 hq (hGDiff _ hp0)
    have eFu : partialU G f q = partialU G φ q-partialU G (phi c) q :=
      partialU_sub (hs.2.1 q hq) (hs.2.2.2.2.1.differentiableOn (by norm_num) q hq)
        ((hGDiff.mono hD0) q hq)
    have eFv : partialV G f q = partialV G φ q-partialV G (phi c) q :=
      partialV_sub (hs.2.1 q hq) (hs.2.2.2.2.1.differentiableOn (by norm_num) q hq)
        ((hGDiff.mono hD0) q hq)
    have hGarf := riaEs_background_weights hcAbs hp0
    have hGu : |partialU G (phi c) q| ≤ |q.1|⁻¹ := by rw [eU]; exact hGarf.1
    have hGv : |partialV G (phi c) q| ≤ (|q.1| * |q.2|)^(-(1:ℝ)/2) := by
      rw [eV,← abs_mul]
      exact hGarf.2.1
    rw [eFu] at hu
    rw [eFv] at hv
    rw [show partialU G (partialV G L) q = _ from rrF1L1_firstJetForcing hs hsG hq]
    simpa only [abs_mul] using (rrF1L1_firstForcingMajorant
      (abs_pos.mpr (hp0.1.trans_lt hp0.2).ne) hu1 hδ.le
      hA (hs.2.2.2.2.2.1 q hq).le hΩ hu hv hGu hGv)
  have hlog : ContDiffOn ℝ 2 L G :=
    (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
      (hsG.2.2.1.log (fun q hq => (hsG.2.2.2.2.2.1 q hq).ne'))
  have hcont : ContinuousOn (partialU G (partialV G L)) G :=
    (contDiffOn_partialU (n := 0) (contDiffOn_partialV (n := 1) hlog hs.2.1) hs.2.1).continuousOn
  have hF := (hcont.comp (by fun_prop) hseg).intervalIntegrable_of_Icc (μ := volume) hub
  let a := (1+A)*A+|Λ|/2*C
  let w := |p.1|^δ*Real.sqrt (|p.1|/|p.2|)
  have hBig := rrF1L1_firstForcingClippedIntegral hub hbv (hD0 hp).2 (sq_nonneg c) hδ
    (show 0 ≤ a by dsimp [a]; positivity) (show 0 ≤ (1+A)*A by positivity) hA
    hF (fun s h => hQ (s,p.2) (hseg s h))
  have hKbound := rr63aC1_lapse_weight hc hK (hG hp)
  have hW : |p.1|^δ ≤ w := by
    have hpos := abs_pos.mpr (hD0 hp).2.ne
    have hden : |p.2| ≤ |p.1| := by
      rw [abs_of_neg (hD0 hp).2,abs_of_neg ((hD0 hp).1.trans_lt (hD0 hp).2)]
      exact neg_le_neg (hD0 hp).1
    have hroot : 1 ≤ Real.sqrt (|p.1|/|p.2|) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hpos).2 (by simpa using hden))
    exact le_mul_of_one_le_right (by positivity) hroot
  have hl := mul_le_mul_of_nonneg_left hKbound (show 0 ≤ a by dsimp [a]; positivity)
  have hm := mul_le_mul_of_nonneg_left hW (show 0 ≤ ((1+A)*A)/δ by positivity)
  simp only [mul_assoc] at hl
  change a*(|p.1| *(|p.1|/|p.2|)^(c^2)) ≤ a*(K^(1/2-c^2)*w) at hl
  change _ ≤ (a*K^(1/2-c^2)+((1+A)*A)/δ+2*A)*w
  calc
    _ ≤ a*(|p.1| *(|p.1|/|p.2|)^(c^2))+((1+A)*A)/δ*|p.1|^δ+2*A*w := by
      simpa only [Function.comp_apply, w, mul_assoc] using hBig
    _ ≤ a*(K^(1/2-c^2)*w)+((1+A)*A)/δ*w+2*A*w :=
      add_le_add (add_le_add hl hm) le_rfl
    _ = _ := by ring

end CriticalCollapse.RrChainA
