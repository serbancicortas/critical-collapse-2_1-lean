module

public import CriticalCollapse.Proofs.RrChainD.ScalarKernel
public import CriticalCollapse.Proofs.RrChainD.KernelContraction
public import CriticalCollapse.Proofs.RrChainD.ScalarFreeData

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 DoubleNull

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the two positive
scalar transport kernels follow from the actual radius size, radial
Jacobian and ingoing radius rows. -/
theorem strip2G_radiusKernels {U V a m B r ru rv : ℝ}
    (hU : 0 < U) (hV : 0 ≤ V) (hB : 1 ≤ B) (hr : 0 < r)
    (hRadius : U ≤ B*r) (hRu : |ru| ≤ B)
    (hRv : |rv| ≤ B*(U^(a+2)+V^(2*m-1))) :
    |rv|/(2*r) ≤ B^2*(U^(a+1)+V^(2*m-1)*U^(-1 : ℝ)) ∧
      |ru|/(2*r) ≤ B^2*U^(-1 : ℝ) := by
  let G := U^(a+1)+V^(2*m-1)*U^(-1 : ℝ)
  have hB0 : 0 ≤ B := by linarith
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have ht : U*U^(-1 : ℝ) = 1 := by rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hU.ne'
  have hpow : U*U^(a+1) = U^(a+2) := by
    calc
      _ = U^(1 : ℝ)*U^(a+1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hU]; congr 1; ring
  have he : U*G = U^(a+2)+V^(2*m-1) := by
    dsimp only [G]
    calc
      _ = U*U^(a+1)+V^(2*m-1)*(U*U^(-1 : ℝ)) := by ring
      _ = _ := by rw [hpow,ht,mul_one]
  have hden : 0 < 2*r := by positivity
  constructor
  · apply (div_le_iff₀ hden).mpr
    have H := mul_le_mul_of_nonneg_left hRadius (mul_nonneg hB0 hG)
    have Hrv := hRv
    rw [← he] at Hrv
    have H0 : 0 ≤ B^2*r*G := by positivity
    change |rv| ≤ B^2*G*(2*r)
    nlinarith only [H,Hrv,H0]
  · apply (div_le_iff₀ hden).mpr
    have H := mul_le_mul_of_nonneg_left hRadius (mul_nonneg hB0 (Real.rpow_nonneg hU.le (-1)))
    have H' : B ≤ B^2*r*U^(-1 : ℝ) := by
      have he1 : B*U^(-1 : ℝ)*U = B := by
        calc
          _ = B*(U*U^(-1 : ℝ)) := by ring
          _ = B := by rw [ht,mul_one]
      nlinarith only [H,he1]
    have H0 : 0 ≤ B^2*r*U^(-1 : ℝ) := by positivity
    nlinarith only [hRu,H',H0]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the full finite
weighted absorption for the actual scalar, from radius rows and the two
allowed initial-edge scalar data. A single small cone threshold precedes
all fields, cone sizes and outgoing widths. Neither a scalar bound nor a
finite supremum is an input. The conclusion is the exact G1 weight.
This analytic theorem leaves complete graph-predecessor instantiation
explicit; it is not a replacement for the STRIP2-G root. -/
theorem strip2G_scalarWeightedBound {K B C a m : ℝ}
    (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) :
    ∃ R > 0, R ≤ 1 ∧
    ∀ {Λ uIn uEnd wEnd : ℝ} {Ω r φ : ℝ × ℝ → ℝ},
      uIn < uEnd → uEnd < 0 → wEnd < 0 → |uIn| ≤ R →
      IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ →
      (∀ p ∈ strip2 uIn uEnd wEnd, 0 < r p) →
      |wEnd| ≤ K*|uEnd|^((a+2)/(2*m)) →
      (∀ p ∈ strip2 uIn uEnd wEnd, |p.1| ≤ B*r p) →
      (∀ p ∈ strip2 uIn uEnd wEnd, |partialU (strip2 uIn uEnd wEnd) r p| ≤ B) →
      (∀ p ∈ strip2 uIn uEnd wEnd,
        |partialV (strip2 uIn uEnd wEnd) r p| ≤ B*(|p.1|^(a+2)+|p.2|^(2*m-1))) →
      (∀ w ∈ Icc wEnd 0,
        |Real.sqrt (r (uEnd,w))*partialV (strip2 uIn uEnd wEnd) φ (uEnd,w)| ≤
          C*(|uEnd|^(a+(3 : ℝ)/2)+|w|^(m-1))) →
      (∀ u ∈ Icc uIn uEnd,
        |Real.sqrt (r (u,wEnd))*partialU (strip2 uIn uEnd wEnd) φ (u,wEnd)| ≤
          C*|u|^(-(1 : ℝ)/2)) →
      ∀ p ∈ strip2 uIn uEnd wEnd,
        |Real.sqrt (r p)*partialV (strip2 uIn uEnd wEnd) φ p| ≤
          2*(C+B^2*C*(1+2*K^m))*(|p.1|^(a+(3 : ℝ)/2)+|p.2|^(m-1)) ∧
        |partialV (strip2 uIn uEnd wEnd) φ p| ≤
          2*(C+B^2*C*(1+2*K^m))*Real.sqrt B*
            (|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) := by
  obtain ⟨R,hR,hR1,hsmall⟩ := strip2G_scalarConeThreshold (H := B^2) (K := K) ha hm
  refine ⟨R,hR,hR1,?_⟩
  intro Λ uIn uEnd wEnd Ω r φ hu hEnd hw hCone hsol hrpos hwidth hRadius hRu hRv hXdata hYdata
  let D := strip2 uIn uEnd wEnd
  let A := fun p => |partialV D r p|/(2*r p)
  let E := fun p => |partialU D r p|/(2*r p)
  let W := fun p : ℝ × ℝ => |p.1|^(a+(3 : ℝ)/2)+|p.2|^(m-1)
  let F := C+B^2*C*(1+2*K^m)
  have hB0 : 0 ≤ B := by linarith
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hD := hsol.2.1
  have hf := hsol.2.2.2.2.1
  have hr := hsol.2.2.2.1
  have hAc : ContinuousOn A D :=
    (contDiffOn_partialV (n := 3) hr hD).continuousOn.abs.div
      (hr.continuousOn.const_mul 2) (fun p hp => (mul_pos (by norm_num : (0 : ℝ) < 2) (hrpos p hp)).ne')
  have hEc : ContinuousOn E D :=
    (contDiffOn_partialU (n := 3) hr hD).continuousOn.abs.div
      (hr.continuousOn.const_mul 2) (fun p hp => (mul_pos (by norm_num : (0 : ℝ) < 2) (hrpos p hp)).ne')
  have hEp : ∀ p ∈ D, 0 ≤ E p := fun p hp =>
    div_nonneg (abs_nonneg _) (mul_pos (by norm_num : (0 : ℝ) < 2) (hrpos p hp)).le
  have hYu : ContinuousOn (fun p => Real.sqrt (r p)*partialU D φ p) D :=
    hr.continuousOn.sqrt.mul (contDiffOn_partialU (n := 2) hf hD).continuousOn
  have hWc : ContinuousOn W D :=
    (continuous_fst.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (abs_ne_zero.mpr (hp.2.1.trans_lt hEnd).ne))).add
      (continuous_snd.abs.continuousOn.rpow_const (fun _ _ => Or.inr (by linarith)))
  have hWp : ∀ p ∈ D, 0 < W p := by
    intro p hp
    dsimp only [W]
    have H := Real.rpow_pos_of_pos (abs_pos.mpr (hp.2.1.trans_lt hEnd).ne) (a+(3 : ℝ)/2)
    positivity
  have hrows : ∀ p ∈ D,
      A p ≤ B^2*(|p.1|^(a+1)+|p.2|^(2*m-1)*|p.1|^(-1 : ℝ)) ∧
      E p ≤ B^2*|p.1|^(-1 : ℝ) := by
    intro p hp
    exact strip2G_radiusKernels (abs_pos.mpr (hp.2.1.trans_lt hEnd).ne) (abs_nonneg _) hB
      (hrpos p hp) (hRadius p hp) (hRu p hp) (hRv p hp)
  have hFree := strip2G_scalarFreeData
    (X := fun p => Real.sqrt (r p)*partialV D φ p) hEnd hw hCone hR1 (by linarith : 0 ≤ K) (sq_nonneg B) hC ha hm
    hwidth hAc hYu (fun p hp => (hrows p hp).1) hXdata hYdata
  have hAwidth : ∀ p ∈ D, A p ≤
      B^2*(|p.1|^(a+1)+|wEnd|^(2*m-1)*|p.1|^(-1 : ℝ)) := by
    intro p hp
    have hW : |p.2| ≤ |wEnd| := by
      rw [abs_of_nonpos hp.2.2.2,abs_of_neg hw]
      linarith only [hp.2.2.1]
    exact ((hrows p hp).1).trans (by gcongr; linarith)
  have hKernel := strip2G_kernelContraction hEnd hw hCone hR1 hK (sq_nonneg B) ha hm hwidth
    hsmall hAc hEc hEp hAwidth (fun p hp => (hrows p hp).2)
  have hX := strip2G_scalarKernelBound hu hw hsol hrpos hWc hWp hFree hKernel
  intro p hp
  refine ⟨hX p hp,?_⟩
  have HX := hX p hp
  have hU : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
  have hs : 0 < Real.sqrt (r p) := Real.sqrt_pos.mpr (hrpos p hp)
  let P := |p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have he : W p = Real.sqrt |p.1| *P := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [W,P]
    have t1 : |p.1|^((1 : ℝ)/2)*|p.1|^(a+1) = |p.1|^(a+(3 : ℝ)/2) := by
      rw [← Real.rpow_add hU]
      congr 1
      ring
    have t2 : |p.1|^((1 : ℝ)/2)*|p.1|^(-(1 : ℝ)/2) = 1 := by
      rw [← Real.rpow_add hU]
      norm_num
    calc
      _ = |p.1|^((1 : ℝ)/2)*|p.1|^(a+1)+|p.2|^(m-1)*
          (|p.1|^((1 : ℝ)/2)*|p.1|^(-(1 : ℝ)/2)) := by rw [t1,t2,mul_one]
      _ = _ := by ring
  have hSQ := Real.sqrt_le_sqrt (hRadius p hp)
  rw [Real.sqrt_mul hB0] at hSQ
  have HM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSQ hP) (by positivity : 0 ≤ 2*F)
  change |Real.sqrt (r p)*partialV D φ p| ≤ 2*F*W p at HX
  rw [abs_mul,abs_of_pos hs,he] at HX
  change |partialV D φ p| ≤ 2*F*Real.sqrt B*P
  apply (mul_le_mul_iff_right₀ hs).mp
  calc
    Real.sqrt (r p)*|partialV D φ p| ≤ 2*F*(Real.sqrt |p.1| *P) := HX
    _ ≤ 2*F*(Real.sqrt B*Real.sqrt (r p)*P) := HM
    _ = Real.sqrt (r p)*(2*F*Real.sqrt B*P) := by ring

end CriticalCollapse.RrChainD
