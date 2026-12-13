module

public import CriticalCollapse.Proofs.Mgi284.H2SecondSlices
public import CriticalCollapse.Proofs.Mgi284.SharpLinear
public import CriticalCollapse.Proofs.Mgi284.SharpH2
public import CriticalCollapse.Proofs.Mgi284.Shrink2Owner

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134; H4MG-CLOSE
L155–156 consumer clauses: construct positive global sharp constants for both
scalar bounds and all three full-slice H2 bounds. Every tail estimate is derived
from the original source data and the proved H2 identity/absorption argument. -/
theorem mgPsiPrime_sharp_consumer_constants {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A At : ℝ} (hA : 0 < A) (hAt : 0 < At)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000)
    (hinitw : (∫ y in (0 : ℝ)..r (u₀,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ At ^ 2 / 1000) :
    ∃ Asharp ≥ A, ∃ Atsharp ≥ At, ∃ Esharp > 0, ∃ Ssharp > 0,
      0 < Asharp ∧ 0 < Atsharp ∧
      (∀ q ∈ bondiDomain D r 0 a, |q.2 * bondiX D r φ a q| ≤ Asharp ∧
        |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ Asharp + Atsharp) ∧
      (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
        |bondiX D r φ a q| ≤ (Asharp + Atsharp) * q.2 ^ (-1 + (1 / 100 : ℝ) / 2)) ∧
      (∀ t ∈ Ico 0 a,
        (∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y) ^ 2) ≤ Esharp ^ 2 ∧
        (∫ y in (0 : ℝ)..r (t,a), (bondiW D r φ a (uB D r t,y) -
          bondiGamBar D r a (uB D r t,y) * bondiX D r φ a (uB D r t,y)) ^ 2 / y) ≤ Esharp ^ 2 ∧
        (∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y) ^ 2) ≤ Ssharp) := by
  let hd := hmax.1
  have hc := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
  have hDp : deltaP a ⊆ D := fun _ hq => (hc.2.2.2.1 hq).1
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q (hc.2.2.2.1 hq).1 (hc.2.2.2.1 hq).2).1
  have ha2 : a ≤ 2 * ρ₀ := hc.2.2.2.2.1
  obtain ⟨u₂,hu₂,_hS2,hpt,_hi,_he,himp,hibulk,hebulk,_hnum,hWr,hδsqrt⟩ :=
    mgH2Shrink2 hmax hΛ hf hρ₀ hm haFirst hvFirst hu hδ hS1 hA hAt hinit hinitw
  have hu₂0 : u₂ ∈ Ico 0 a := ⟨hu.1.trans hu₂.1,hu₂.2⟩
  have hrad := radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 hu₂ hu₂.2.le le_rfl
  have hS1₂ : r (u₂,a) ≤ (1 - Elem.dataMass Λ R φd ρ₀) ^ 3 / (2000 * (1 + |Λ|)) := by
    rw [← hδ]; exact hrad.trans hS1
  have hS2small : (|Λ| / (1 - Elem.dataMass Λ R φd ρ₀) * (A + At + 1) ^ 2 /
      Real.sqrt (1 / 100 : ℝ)) * r (u₂,a) ≤ 1 / 2000 := by
    have hh := hWr.trans hδsqrt
    rw [hδ] at hh
    (convert hh using 1; simp only [div_eq_mul_inv,mul_inv_rev]; ring)
  have hwrTail := mgH2_slice_bound_of_inputs hΛ hd hf hρ₀ hm hDp hv ha2 hu₂0 hA hAt
    himp hibulk hebulk hS1₂ hS2small
  have hxrTail := mgH2_second_slice_bound_of_inputs hΛ hd hf hρ₀ hm hDp hv ha2 hu₂0 hA hAt
    himp hibulk hebulk hS1₂ hS2small
  obtain ⟨Asharp,hAsharp,Atsharp,hAtsharp,hAs0,hAts0,hscalar,hoff⟩ :=
    mgPsiPrime_sharp_scalar_of_inputs hΛ hd hDp hv hu₂0 hA hAt (fun q hq => (hpt q hq).2.2) himp
  let I0 := ∫ y in (0 : ℝ)..r (u₂,a),
    y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r u₂,y) ^ 2
  let E := Real.sqrt ((10001 / 10000 : ℝ) * I0) + 1
  let S := 10 * I0 + 1
  have hrs : 0 ≤ r (u₂,a) := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu₂0 ⟨hu₂.2.le,le_rfl⟩)).1
  have hI0 : 0 ≤ I0 := intervalIntegral.integral_nonneg hrs (fun y hy => mul_nonneg hy.1 (sq_nonneg _))
  have hE : 0 < E := by dsimp only [E]; linarith only [Real.sqrt_nonneg ((10001 / 10000 : ℝ) * I0)]
  have hS : 0 < S := by dsimp only [S]; linarith only [hI0]
  have hEsq : (10001 / 10000 : ℝ) * I0 ≤ E ^ 2 := by
    have hn : 0 ≤ (10001 / 10000 : ℝ) * I0 := mul_nonneg (by norm_num) hI0
    have hs := Real.sq_sqrt hn
    have hs0 := Real.sqrt_nonneg ((10001 / 10000 : ℝ) * I0)
    dsimp only [E]; nlinarith only [hs,hs0]
  obtain ⟨Esharp,_hEe,Ssharp,_hSs,hEs0,hSs0,henergies⟩ :=
    mgPsiPrime_sharp_h2_of_slice_inputs hΛ hd hDp hv hu₂0 hE hS
      (fun t ht => (hwrTail t ht).trans hEsq) hxrTail
  exact ⟨Asharp,hAsharp,Atsharp,hAtsharp,Esharp,hEs0,Ssharp,hSs0,hAs0,hAts0,hscalar,hoff,henergies⟩

end CriticalCollapse.Mgi284
