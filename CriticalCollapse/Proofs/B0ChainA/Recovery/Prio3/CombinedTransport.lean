module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedTraceCalculus
public import CriticalCollapse.Proofs.RiiOwnerC.LapseSourceIdentities

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set DoubleNull RiiOwnerC

/-- Twice differentiated scalar equation for the cancellation at paper
L.1797--1810. Differentiate the undivided equation first, retaining the exact
coefficients 5 and 4; this avoids differentiating inverse-radius coefficients. -/
theorem scalarThird_undivided_wave {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {O r φ : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution 4 Λ D O r φ)
    (hcl : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    2*r p*partialU D (partialV D (partialV D (partialV D φ))) p =
      -partialU D r p*partialV D (partialV D (partialV D φ)) p-
      2*partialU D (partialV D r) p*partialV D (partialV D φ) p-
      partialU D (partialV D (partialV D r)) p*partialV D φ p-
      5*partialV D r p*partialU D (partialV D (partialV D φ)) p-
      4*partialV D (partialV D r) p*partialU D (partialV D φ) p-
      partialV D (partialV D (partialV D r)) p*partialU D φ p := by
  have hr : ContDiffOn ℝ 3 r D := h.2.2.2.1.of_le (by norm_num)
  have hf : ContDiffOn ℝ 3 φ D := h.2.2.2.2.1.of_le (by norm_num)
  have hru : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_partialU hr h.2.1
  have hrv : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr h.2.1
  have hpu : ContDiffOn ℝ 2 (partialU D φ) D := contDiffOn_partialU hf h.2.1
  have hpv : ContDiffOn ℝ 3 (partialV D φ) D := contDiffOn_partialV h.2.2.2.2.1 h.2.1
  have hpuv : ContDiffOn ℝ 2 (partialU D (partialV D φ)) D := contDiffOn_partialU hpv h.2.1
  have he : EqOn (fun q => 2*(r q*partialU D (partialV D φ) q))
      (fun q => 0-(partialU D r q*partialV D φ q+partialV D r q*partialU D φ q)) D := by
    intro q hq
    have H := (h.2.2.2.2.2.2 q hq).1
    dsimp only
    linarith only [H]
  have H := Calc.iterate_partialV_congr 2 he hp
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at H
  rw [partialV2_const_mul h.2.1 2 ((hr.of_le (by norm_num)).mul hpuv) hp,
    partialV2_mul h.2.1 (hr.of_le (by norm_num)) hpuv hp] at H
  have hadd : partialV D (partialV D (fun q => partialU D r q*partialV D φ q+
      partialV D r q*partialU D φ q)) p =
      partialV D (partialV D (fun q => partialU D r q*partialV D φ q)) p+
      partialV D (partialV D (fun q => partialV D r q*partialU D φ q)) p := by
    have HE := outgoingJet_linear h.2.1 (hru.mul (hpv.of_le (by norm_num)))
      (hrv.mul hpu) 1 (k:=2) hp
    simpa only [one_mul,Function.iterate_succ_apply,Function.iterate_zero_apply] using HE
  have hz0 : partialV D (fun _ : ℝ × ℝ => (0:ℝ)) = fun _ => 0 := by
    funext q; simp [partialV]
  have hz : partialV D (partialV D (fun _ : ℝ × ℝ => (0:ℝ))) p=0 := by rw [hz0]; simp [partialV]
  rw [partialV2_sub h.2.1 contDiffOn_const
    ((hru.mul (hpv.of_le (by norm_num))).add (hrv.mul hpu)) hp,hz,hadd,
    partialV2_mul h.2.1 hru (hpv.of_le (by norm_num)) hp,
    partialV2_mul h.2.1 hrv hpu hp] at H
  have r1 := Calc.iterate_partialV_partialU_comm h.2.1 hcl 1 (hr.of_le (by norm_num)) hp
  have r2 := Calc.iterate_partialV_partialU_comm h.2.1 hcl 2 hr hp
  have f1 := Calc.iterate_partialV_partialU_comm h.2.1 hcl 1 (hf.of_le (by norm_num)) hp
  have f2 := Calc.iterate_partialV_partialU_comm h.2.1 hcl 2 hf hp
  have v1 := Calc.iterate_partialV_partialU_comm h.2.1 hcl 1 (hpv.of_le (by norm_num)) hp
  have v2 := Calc.iterate_partialV_partialU_comm h.2.1 hcl 2 hpv hp
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at r1 r2 f1 f2 v1 v2
  rw [r1,r2,f1,f2,v1,v2] at H
  linarith only [H]

/-- Exact cancelled transport source for graph node
P:main-proposition-region-ii#dV3-lapse-cancellation (arXiv v1 L.1852--1813).
The top scalar coefficient is the small combination phi_u+c*r_u/r.
All other terms use only the established lower scalar and radius jets. -/
theorem lapseThird_combined_source {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {O r φ : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution 4 Λ D O r φ)
    (hcl : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) (hr : r p ≠ 0) :
    let J := fun q => Real.log (O q)+2*c*φ q
    partialU D ((partialV D)^[3] J) p =
      (Λ/2)*partialV D (partialV D O) p-
      (partialU D φ p+c*partialU D r p/r p)*partialV D (partialV D (partialV D φ)) p-
      (partialU D (partialV D (partialV D φ)) p+c*partialU D (partialV D (partialV D r)) p/r p)*partialV D φ p-
      (2*partialU D (partialV D φ) p+2*c*partialU D (partialV D r) p/r p)*partialV D (partialV D φ) p-
      (5*c*partialV D r p/r p)*partialU D (partialV D (partialV D φ)) p-
      (4*c*partialV D (partialV D r) p/r p)*partialU D (partialV D φ) p-
      (c*partialV D (partialV D (partialV D r)) p/r p)*partialU D φ p := by
  intro J
  let ℓ := fun q => Real.log (O q)
  have hl : ContDiffOn ℝ 4 ℓ D := h.2.2.1.log (fun q hq => (h.2.2.2.2.2.1 q hq).ne')
  have HE := RrChainB.mixedJet_sub_constMul h.2.1 4 hl h.2.2.2.2.1 (-2*c) 1 3 (by norm_num) p hp
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,neg_mul,sub_neg_eq_add] at HE
  change partialU D ((partialV D)^[3] J) p = _ at HE
  rw [HE]
  have hw : EqOn (partialU D (partialV D ℓ))
      (fun q => (Λ/2)*O q-partialU D φ q*partialV D φ q) D := by
    intro q hq
    have H := (h.2.2.2.2.2.2 q hq).2.2.1
    dsimp only [ℓ]
    linarith only [H]
  have hcomm := Calc.iterate_partialV_partialU_comm h.2.1 hcl 2
    (contDiffOn_partialV hl h.2.1) hp
  have hcongr := Calc.iterate_partialV_congr 2 hw hp
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hcomm hcongr
  rw [← hcomm,hcongr,lapseThird_source
    (show IsDoubleNullSolution 3 Λ D O r φ from
      ⟨by norm_num,h.2.1,h.2.2.1.of_le (by norm_num),h.2.2.2.1.of_le (by norm_num),
        h.2.2.2.2.1.of_le (by norm_num),h.2.2.2.2.2⟩) hcl hp]
  have H := scalarThird_undivided_wave h hcl hp
  field_simp
  linear_combination 2*c*H

end CriticalCollapse.B0ChainARecovery.Prio3
