module

public import CriticalCollapse.Proofs.H4Glue.RadiusComparisonWeights
public import CriticalCollapse.Proofs.H4Glue.DomainRadius

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-R4II, quantitative calculation helper (H4-CHECK
L87–106). The lower pointwise quantities are generic arguments here,
not named predecessor surrogates. The source-family export supplies
these internally from its full predecessor. No fourth-radius bound is
an argument, and the scalar keeps its printed square-root weight. -/
theorem h4R4II_lower_pointwise_calculation
    {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) {n c U V W C K : ℝ}
    (hn : 4 ≤ n) (hc : c = (2*n-1)/(2*n))
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hC : 0 < C)
    (hrlo : C⁻¹*U ≤ r p) (hrhi : r p ≤ C*U)
    (hr1lo : C⁻¹*(U^(c+2)+V^(2*n-1)) ≤ partialV D r p)
    (hr1hi : partialV D r p ≤ C*(U^(c+2)+V^(2*n-1)))
    (hr2 : |partialV D (partialV D r) p| ≤ C*(U^(2*c+3)+U^(c+2)*V^(n-1)*W^(-(1/2:ℝ))+V^(2*n-2)))
    (hr3 : |partialV D (partialV D (partialV D r)) p| ≤ C*(U^(3*c+4)+U^(c+2)*V^(n-2)*W^(-(1/2:ℝ))+V^(2*n-3)))
    (hp1 : |partialV D φ p| ≤ C*(V^(n-1)*U^(-(1/2:ℝ))+U^(c+1)))
    (hp2 : |Real.sqrt (r p)*partialV D (partialV D φ) p| ≤ C*(V^(n-2)+U^(2*c+5/2)))
    (hp3 : |Real.sqrt (r p)*partialV D (partialV D (partialV D φ)) p| ≤
      C*(U^(3*c+7/2)+V^(n-3)+V^(n-2)*W^(-(1/2:ℝ))*U^(c+3/2)))
    (hl1 : |partialV D (fun q => Real.log (Ω q)) p| ≤ C*(U^(c+1)+V^(n-1)*W^(-(1/2:ℝ))))
    (hl2 : |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ C*(U^(2*c+2)+V^(n-2)*W^(-(1/2:ℝ))))
    (hl3 : |partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p| ≤
      C*(U^(3*c+3)+V^(n-2)*W^(-(1/2:ℝ))+V^(n-3)*U^(-(1/2:ℝ)))) :
    |((partialV D)^[4] r) p| ≤
      1000*((2*C+2)^2)^4*K^4*(U^(4*c+5)+U^(c+2)*V^(n-2)*W^(-(1/2:ℝ))+V^(n-3)) := by
  let B := 2*C+2
  let F := B^2
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hC]
  have hBC : C ≤ B := by dsimp only [B]; linarith only [hC]
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hF : 1 ≤ F := by dsimp only [F]; nlinarith only [hB]
  have hCF : C ≤ F := by dsimp only [F]; nlinarith only [hBC,hB]
  have hBCF : B*C ≤ F := by dsimp only [F]; nlinarith only [hBC,hBp]
  have hr0 : 0 < r p := (mul_pos (inv_pos.mpr hC) hU).trans_le hrlo
  have hs2 := h4R4II_second_scalar_comparison (W:=W) hU hB hBC hC hrlo hp2
  have hs3 := h4R4II_third_scalar_comparison hU hB hBC hC hrlo hp3
  have hr1pos : 0 < partialV D r p :=
    (mul_pos (inv_pos.mpr hC) (by positivity)).trans_le hr1lo
  rw [← abs_of_pos hr1pos] at hr1hi
  rw [← abs_of_pos hr0] at hrhi
  have hl1' := hl1
  have hf_r : |r p| ≤ F*(sourceMonomial U V W ((1),(0),(0))) := by
    have hh : |r p| ≤ (C)*(sourceMonomial U V W ((1),(0),(0))) := by
      simpa only [sourceMonomial, Prod.fst, Prod.snd, Real.rpow_zero, Real.rpow_one, mul_one, one_mul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, neg_div, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hrhi
    exact hh.trans (mul_le_mul_of_nonneg_right hCF
      (by unfold sourceMonomial; positivity))
  have hf_r1 : |((partialV D)^[1] r) p| ≤ F*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0))) := by
    have hh : |((partialV D)^[1] r) p| ≤ (C)*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0))) := by
      simpa only [sourceMonomial, Prod.fst, Prod.snd, Real.rpow_zero, Real.rpow_one, mul_one, one_mul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, neg_div, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hr1hi
    exact hh.trans (mul_le_mul_of_nonneg_right hCF
      (by unfold sourceMonomial; positivity))
  have hf_r2 : |((partialV D)^[2] r) p| ≤ F*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0))) := by
    have hh : |((partialV D)^[2] r) p| ≤ (C)*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0))) := by
      simpa only [sourceMonomial, Prod.fst, Prod.snd, Real.rpow_zero, Real.rpow_one, mul_one, one_mul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, neg_div, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hr2
    exact hh.trans (mul_le_mul_of_nonneg_right hCF
      (by unfold sourceMonomial; positivity))
  have hf_r3 : |((partialV D)^[3] r) p| ≤ F*(sourceMonomial U V W ((3*c + 4),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(2*n - 3),(0))) := by
    have hh : |((partialV D)^[3] r) p| ≤ (C)*(sourceMonomial U V W ((3*c + 4),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(2*n - 3),(0))) := by
      simpa only [sourceMonomial, Prod.fst, Prod.snd, Real.rpow_zero, Real.rpow_one, mul_one, one_mul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, neg_div, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hr3
    exact hh.trans (mul_le_mul_of_nonneg_right hCF
      (by unfold sourceMonomial; positivity))
  have hf_p1 : |((partialV D)^[1] φ) p| ≤ F*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))) := by
    have hh : |((partialV D)^[1] φ) p| ≤ (C)*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))) := by
      simpa only [sourceMonomial, Prod.fst, Prod.snd, Real.rpow_zero, Real.rpow_one, mul_one, one_mul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, neg_div, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hp1
    exact hh.trans (mul_le_mul_of_nonneg_right hCF
      (by unfold sourceMonomial; positivity))
  have hf_p2 : |((partialV D)^[2] φ) p| ≤ F*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))) := by
    have hh : |((partialV D)^[2] φ) p| ≤ (B*C)*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))) := by
      simpa only [sourceMonomial, Prod.fst, Prod.snd, Real.rpow_zero, Real.rpow_one, mul_one, one_mul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, neg_div, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hs2
    exact hh.trans (mul_le_mul_of_nonneg_right hBCF
      (by unfold sourceMonomial; positivity))
  have hf_p3 : |((partialV D)^[3] φ) p| ≤ F*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((-1/2),(n - 3),(0))+sourceMonomial U V W ((c + 1),(n - 2),(-1/2))) := by
    have hh : |((partialV D)^[3] φ) p| ≤ (B*C)*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((-1/2),(n - 3),(0))+sourceMonomial U V W ((c + 1),(n - 2),(-1/2))) := by
      simpa only [sourceMonomial, Prod.fst, Prod.snd, Real.rpow_zero, Real.rpow_one, mul_one, one_mul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, neg_div, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hs3
    exact hh.trans (mul_le_mul_of_nonneg_right hBCF
      (by unfold sourceMonomial; positivity))
  have hf_l1 : |((partialV D)^[1] (fun q => Real.log (Ω q))) p| ≤ F*(sourceMonomial U V W ((c + 1),(0),(0))+sourceMonomial U V W ((0),(n - 1),(-1/2))) := by
    have hh : |((partialV D)^[1] (fun q => Real.log (Ω q))) p| ≤ (C)*(sourceMonomial U V W ((c + 1),(0),(0))+sourceMonomial U V W ((0),(n - 1),(-1/2))) := by
      simpa only [sourceMonomial, Prod.fst, Prod.snd, Real.rpow_zero, Real.rpow_one, mul_one, one_mul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, neg_div, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hl1'
    exact hh.trans (mul_le_mul_of_nonneg_right hCF
      (by unfold sourceMonomial; positivity))
  have hf_l2 : |((partialV D)^[2] (fun q => Real.log (Ω q))) p| ≤ F*(sourceMonomial U V W ((2*c + 2),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))) := by
    have hh : |((partialV D)^[2] (fun q => Real.log (Ω q))) p| ≤ (C)*(sourceMonomial U V W ((2*c + 2),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))) := by
      simpa only [sourceMonomial, Prod.fst, Prod.snd, Real.rpow_zero, Real.rpow_one, mul_one, one_mul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, neg_div, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hl2
    exact hh.trans (mul_le_mul_of_nonneg_right hCF
      (by unfold sourceMonomial; positivity))
  have hf_l3 : |((partialV D)^[3] (fun q => Real.log (Ω q))) p| ≤ F*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))+sourceMonomial U V W ((-1/2),(n - 3),(0))) := by
    have hh : |((partialV D)^[3] (fun q => Real.log (Ω q))) p| ≤ (C)*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))+sourceMonomial U V W ((-1/2),(n - 3),(0))) := by
      simpa only [sourceMonomial, Prod.fst, Prod.snd, Real.rpow_zero, Real.rpow_one, mul_one, one_mul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, neg_div, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using hl3
    exact hh.trans (mul_le_mul_of_nonneg_right hCF
      (by unfold sourceMonomial; positivity))
  have hh := h4R4II_domain_of_inputs hsol hp hn hc
    hU hV hW hU1 hV1 hWU hK hcurve hF
    hf_r hf_r1 hf_r2 hf_r3 hf_p1 hf_p2 hf_p3 hf_l1 hf_l2 hf_l3
  simpa only [hc,sourceMonomial,Real.rpow_zero,mul_one,one_mul,neg_div,B,F] using hh

end CriticalCollapse.H4Glue
