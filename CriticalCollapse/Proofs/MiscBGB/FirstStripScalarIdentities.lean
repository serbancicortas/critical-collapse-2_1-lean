module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripGammaIdentity

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 NCData

/-- IIF-PHI (II-F-CLOSE §4.2). On the negative common chart the
outgoing-coordinate Jacobian is differentiable and independent of u. -/
theorem firstStrip_multiplier_partialU {n : ℕ} {eps : ℝ} {D : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hp : p.2 ≠ 0)
    (hD : UniqueDiffWithinAt ℝ D p) :
    let μ := fun q : ℝ × ℝ => vEpsFactor n eps q.2
    DifferentiableWithinAt ℝ μ D p ∧ partialU D μ p = 0 := by
  intro μ
  have hbase : DifferentiableAt ℝ (fun x : ℝ => |x| ^ (2 * (n : ℝ))) p.2 :=
    (differentiableAt_abs hp).rpow_const (.inl (abs_ne_zero.mpr hp))
  have hne : |p.2| ^ (2 * (n : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr hp) _).ne'
  have hd : DifferentiableAt ℝ (vEpsFactor n eps) p.2 := by
    unfold vEpsFactor B0.b0vOfV
    simp only [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact (hbase.rpow_const (.inl hne)).const_mul _
  have hderiv := hd.hasFDerivAt.comp p (hasFDerivAt_snd : HasFDerivAt
    (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p)
  refine ⟨hderiv.differentiableAt.differentiableWithinAt,?_⟩
  change fderivWithin ℝ (vEpsFactor n eps ∘ Prod.snd) D p (1, 0) = 0
  rw [hderiv.hasFDerivWithinAt.fderivWithin hD]
  simp

/-- IIF-PHI (II-F-CLOSE §4.2). The two exact transport identities
hold for the frozen difference operators on the same common chart.
Only the outgoing partial carries the epsilon multiplier. -/
theorem iifPhi_common_chart_identities {n : ℕ} {Lambda eps : ℝ}
    {D : Set (ℝ × ℝ)} {O r φ Oe re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hV : p.2 ≠ 0)
    (hs : IsDoubleNullSolution 2 Lambda D O r φ)
    (hse : IsDoubleNullSolution 2 Lambda D Oe re φe)
    (hp : p ∈ D) (hi : p ∈ closure (interior D))
    (hr : r p ≠ 0) (hre : re p ≠ 0) (hmu : vEpsFactor n eps p.2 ≠ 0) :
    let μ := vEpsFactor n eps p.2
    let scaled := fun q => (1-eps)*φ q
    let P := differenceV D n eps φe scaled
    let Q := differenceU D φe scaled
    let Ae := partialU D re p/re p
    let Be := μ*partialV D re p/re p
    let Bc := partialV D re p/re p
    let Ab := partialU D r p/r p
    let Bb := partialV D r p/r p
    let G := -(1-eps)*((Ae-Ab)*partialV D φ p+(Be-Bb)*partialU D φ p)
    let H := -Ae*μ⁻¹*P p -(1-eps)*((Ae*μ⁻¹-Ab)*partialV D φ p+(Bc-Bb)*partialU D φ p)
    2*partialU D P p + Ae*P p = -Be*Q p+G ∧
    2*partialV D Q p + Bc*Q p = H := by
  intro μ scaled P Q Ae Be Bc Ab Bb G H
  let m := fun q : ℝ × ℝ => vEpsFactor n eps q.2
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1
  have hφe2 : ContDiffOn ℝ 2 φe D := hse.2.2.2.2.1
  have hφ1 : ContDiffOn ℝ 1 φ D := hφ2.of_le (by norm_num)
  have hD := hs.2.1 p hp
  have hPU : EqOn P (fun q => m q * partialV D φe q - (1-eps) * partialV D φ q) D := by
    intro q hq
    unfold P differenceV
    rw [GT03.partialV_const_mul (1-eps) (hs.2.1 q hq) (hφ1.differentiableOn one_ne_zero q hq)]
  have hQV : EqOn Q (fun q => partialU D φe q - (1-eps) * partialU D φ q) D := by
    intro q hq
    unfold Q differenceU
    rw [GT03.partialU_const_mul (1-eps) (hs.2.1 q hq) (hφ1.differentiableOn one_ne_zero q hq)]
  have hφV := (Calc.contDiffOn_partialV hs.2.1 (n := 1) hφ2).differentiableOn one_ne_zero p hp
  have hφU := (Calc.contDiffOn_partialU hs.2.1 (n := 1) hφ2).differentiableOn one_ne_zero p hp
  have hφeV := (Calc.contDiffOn_partialV hs.2.1 (n := 1) hφe2).differentiableOn one_ne_zero p hp
  have hφeU := (Calc.contDiffOn_partialU hs.2.1 (n := 1) hφe2).differentiableOn one_ne_zero p hp
  have ⟨hm, hmU⟩ := firstStrip_multiplier_partialU (n := n) (eps := eps) hV hD
  have hPDeriv : partialU D P p =
      μ * partialU D (partialV D φe) p - (1-eps) * partialU D (partialV D φ) p := by
    have hm' : DifferentiableWithinAt ℝ m D p := hm
    have hmU' : partialU D m p = 0 := hmU
    have hmφ : DifferentiableWithinAt ℝ (fun q => m q * partialV D φe q) D p :=
      hm'.mul hφeV
    rw [Calc.partialU_congr hPU hp, DoubleNull.partialU_sub hD hmφ
      (hφV.const_mul (1-eps)), DoubleNull.partialU_mul hD hm' hφeV,
      GT03.partialU_const_mul _ hD hφV, hmU', zero_mul, zero_add]
  have hQDeriv : partialV D Q p =
      partialV D (partialU D φe) p - (1-eps) * partialV D (partialU D φ) p := by
    rw [Calc.partialV_congr hQV hp, DoubleNull.partialV_sub hD hφeU (hφU.const_mul _),
      GT03.partialV_const_mul _ hD hφU]
  have hWave := (hs.2.2.2.2.2.2 p hp).1
  have hWaveE := (hse.2.2.2.2.2.2 p hp).1
  constructor
  · dsimp only [Ae,Be,Ab,Bb,G]
    rw [hPDeriv, hPU hp, hQV hp]
    simp only [m, μ] at *
    field_simp [hr, hre]
    linear_combination r p * vEpsFactor n eps p.2 * hWaveE - (1-eps) * re p * hWave
  · dsimp only [Ae,Bc,Ab,Bb,H]
    rw [hQDeriv, hPU hp, hQV hp, ← DoubleNull.partialU_partialV_comm hφ2 hs.2.1 hp hi,
      ← DoubleNull.partialU_partialV_comm hφe2 hs.2.1 hp hi]
    simp only [m, μ] at *
    field_simp [hr, hre, hmu]
    linear_combination r p * vEpsFactor n eps p.2 * hWaveE -
      (1-eps) * re p * vEpsFactor n eps p.2 * hWave

end CriticalCollapse.MiscBGB
