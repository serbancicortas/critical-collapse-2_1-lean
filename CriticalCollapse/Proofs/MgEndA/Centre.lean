module

public import CriticalCollapse.Proofs.MgEndA.PaperChart

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 DoubleNull Elem

section
variable {n : ℕ} {Λ κ uIn V0 ε : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hV0 : 0 < V0)
variable
    (hB0Sol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)


include hn hV0 hB0Sol

/-- Graph node MG-APP-DATA#gauge-lapse, and
MG-APP-MASS#gamma-asymptotics (L845): derive centre lapse normalization
from the FULL SOL conclusion, its centre mass, radius and paper derivative.
In the V chart Omega squared equals dv/dV and gamma equals two. -/
theorem mgAppData_centreNormalization_of_inputs :
    ∀ u ∈ Ico uIn 0,
      let J := 2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)
      Ω2 (u,b0VGamma n u) = J ∧
      Ω2 (u,b0VGamma n u) / partialV (b0P n uIn V0) r (u,b0VGamma n u) = 2 := by
  intro u hu J
  let I := Ico uIn 0
  let P := b0P n uIn V0
  let Γ := fun w => (w, b0VGamma n w)
  let d := deriv (b0VGamma n) u
  obtain ⟨hJ, hVGd, hJd⟩ := centreChartJacobian hn hu.2
  have hmaps : MapsTo Γ I P := fun w hw =>
    ⟨hw.1, hw.2, le_rfl, (b0Vchart_neg (n := n) hw.2).le.trans hV0.le⟩
  have hr : ContDiffOn ℝ 4 r P := hB0Sol.1.2.2.2.1
  have hD := hB0Sol.1.2.1
  have hp : Γ u ∈ P := hmaps hu
  have hG : HasDerivWithinAt Γ ((1 : ℝ), d) I u :=
    (hasDerivWithinAt_id u I).prodMk hVGd.hasDerivWithinAt
  have hcomp := (hr.differentiableOn (by norm_num) _ hp).hasFDerivWithinAt.comp_hasDerivWithinAt
    u hG hmaps
  have hzero : HasDerivWithinAt (fun w => r (Γ w)) 0 I u :=
    (hasDerivWithinAt_const u I (0 : ℝ)).congr
      (fun w hw => (hB0Sol.2.2 w hw).1) (hB0Sol.2.2 u hu).1
  have hsum := (uniqueDiffOn_Ico uIn 0 u hu).eq_deriv _ hcomp hzero
  have hlin : fderivWithin ℝ r P (Γ u) (1,d) =
      partialU P r (Γ u) + d * partialV P r (Γ u) := by
    rw [show ((1 : ℝ), d) = (1,0) + d • ((0 : ℝ),1) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, partialU, partialV]
  rw [hlin] at hsum
  have htrace := hB0Sol.2.2 u hu
  have hrv : partialV P r (Γ u) = J / 2 := by
    have hh := (div_eq_iff hJ.ne').mp htrace.2.2.2
    change partialV P r (Γ u) = J / 2
    nlinarith
  have hru : partialU P r (Γ u) = -(1 / 2) := by
    rw [hrv] at hsum
    nlinarith [hJd]
  have hΩne : Ω2 (Γ u) ≠ 0 := (hB0Sol.1.2.2.2.2.2.1 _ hp).ne'
  have hm := htrace.2.1
  change hawkingMass Λ P Ω2 r (Γ u) = 0 at hm
  unfold hawkingMass at hm
  rw [hru, hrv, htrace.1] at hm
  field_simp [hΩne] at hm
  have hΩJ : Ω2 (Γ u) = J := by nlinarith
  refine ⟨hΩJ,?_⟩
  change Ω2 (Γ u) / partialV P r (Γ u) = 2
  rw [hΩJ,hrv]
  field_simp [hJ.ne']
  exact div_self (show J ≠ 0 from hJ.ne')

end
end CriticalCollapse.MgEndA
