module

public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.Rii283.WaveAlgebra

@[expose] public section

namespace CriticalCollapse.Prio12
open Set DoubleNull EpsChainB

/-- Supporting step for RR-64-B1 (RR-64-B §3.0, S2). The real-index
outgoing power cancels from the second summand of the normalized
approximate radius slope. -/
theorem strip2B_realFirstStripWaveCoefficient {c Λ m u V : ℝ}
    (hu : u < 0) (hV : V < 0) (hindex : 2*m*(1-c^2) = 1) :
    let J := 2*m*|V|^(2*m-1)
    let κ := m*(4 : ℝ)^(-2*c^2)*|Λ| *(c^2+2)⁻¹
    2*J*dvRA c Λ (u, negativePowerChart (2*m) V)/|u| =
      |u|⁻¹*J+κ*|u|^(c^2+1) := by
  intro J κ
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hW : 0 < |V| := abs_pos.mpr hV.ne
  have hpow : |negativePowerChart (2*m) V|^(-c^2) = |V|^(-(2*m*c^2)) := by
    rw [negativePowerChart, abs_neg, abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hV.le) (2*m)),
      ← abs_of_neg hV, ← Real.rpow_mul hW.le]
    congr 1
    ring
  have hout : |V|^(2*m-1)*|V|^(-(2*m*c^2)) = 1 := by
    rw [← Real.rpow_add hW]
    rw [show 2*m-1+ -(2*m*c^2) = 0 by nlinarith only [hindex], Real.rpow_zero]
  have hin : |u|^(c^2+2)/|u| = |u|^(c^2+1) := by
    rw [← Real.rpow_sub_one hU.ne']
    congr 1
    ring
  have hfour : (4 : ℝ)^(-2*c^2-1/2) = (4 : ℝ)^(-2*c^2)/2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), ← Real.sqrt_eq_rpow]
    norm_num
  calc
    _ = |u|⁻¹*J +
        (2*m*(4:ℝ)^(-2*c^2-1/2)*(|Λ|/(c^2+2))) *
          (|V|^(2*m-1)*|V|^(-(2*m*c^2)))*(|u|^(c^2+2)/|u|) := by
      simp only [dvRA, hpow, div_eq_mul_inv, J]
      ring
    _ = _ := by rw [hout, hin, hfour]; dsimp [κ]; ring

/-- Supporting step for RR-64-B1 (RR64B-CLOSE §3.4). In the real-power
null chart the frozen wave equation gives the exact difference equation,
including the approximate residual and both coefficient errors. -/
theorem strip2B_realFirstStripErrorWave {D : Set (ℝ × ℝ)} {c Λ m : ℝ}
    {Ω r φ φa : ℝ × ℝ → ℝ} (hindex : 2*m*(1-c^2) = 1)
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hφa : ContDiffOn ℝ 2 φa D)
    (hneg : ∀ p ∈ D, p.1 < 0 ∧ p.2 < 0)
    (hr : ∀ p ∈ D, r p ≠ 0) :
    let ψ : ℝ × ℝ → ℝ := fun q => φ q-φa q
    let J : ℝ × ℝ → ℝ := fun q => 2*m*|q.2|^(2*m-1)
    let κ := m*(4 : ℝ)^(-2*c^2)*|Λ| *(c^2+2)⁻¹
    let C : ℝ × ℝ → ℝ := fun q => |q.1|⁻¹*J q+κ*|q.1|^(c^2+1)
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2*partialU D (partialV D φa) q-|q.1|⁻¹*partialV D φa q+C q*partialU D φa q
    ContDiffOn ℝ 2 ψ D ∧
    ∀ p ∈ D,
      2*partialU D (partialV D ψ) p-|p.1|⁻¹*partialV D ψ p+C p*partialU D ψ p =
        -Fa p-(partialU D r p/r p+|p.1|⁻¹)*partialV D φ p-
          (partialV D r p/r p-2*J p*dvRA c Λ (p.1, negativePowerChart (2*m) p.2)/|p.1|)*
            partialU D φ p := by
  intro ψ J κ C Fa
  have hφ := hSol.2.2.2.2.1
  have hD := hSol.2.1
  refine ⟨hφ.sub hφa,?_⟩
  intro p hp
  have hd := hφ.differentiableOn (by norm_num)
  have hda := hφa.differentiableOn (by norm_num)
  have hv : EqOn (partialV D ψ) (fun q => partialV D φ q-partialV D φa q) D :=
    fun q hq => partialV_sub (hD q hq) (hd q hq) (hda q hq)
  have hU : partialU D ψ p = partialU D φ p-partialU D φa p :=
    partialU_sub (hD p hp) (hd p hp) (hda p hp)
  have hM : partialU D (partialV D ψ) p =
      partialU D (partialV D φ) p-partialU D (partialV D φa) p := by
    rw [partialU_congr hv hp]
    exact partialU_sub (hD p hp) (differentiableWithinAt_partialV hφ hD hp)
      (differentiableWithinAt_partialV hφa hD hp)
  have hWave : 2*partialU D (partialV D φ) p =
      -(partialU D r p/r p)*partialV D φ p-(partialV D r p/r p)*partialU D φ p := by
    field_simp [hr p hp]
    nlinarith only [(hSol.2.2.2.2.2.2 p hp).1]
  have hC : 2*J p*dvRA c Λ (p.1, negativePowerChart (2*m) p.2)/|p.1| = C p :=
    strip2B_realFirstStripWaveCoefficient (hneg p hp).1 (hneg p hp).2 hindex
  rw [hM,hU,hv hp,hC]
  dsimp only [Fa]
  linear_combination hWave

end CriticalCollapse.Prio12
