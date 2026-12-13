module

public import CriticalCollapse.Proofs.AxcEU.UniquenessIF
public import CriticalCollapse.Proofs.BnChainD.UniformAlgebra
public import CriticalCollapse.Proofs.GtCt14b.Picard

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set AxcK3Verified AxcGeo2 AxcEU GtCt14

/-- Graph node BNC09-06 (CTMAIN-ORDER B.5
uniform-size correction): a common C1 field bound gives explicit
common source bounds for AXC-U. These constants depend only on C
and abs(Lambda), and can be fixed before any subsequential limit. -/
theorem bnc0906_uniform_source_bounds {η Λ C : ℝ} {r ω φ : ℝ × ℝ → ℝ}
    (hC : 0 ≤ C)
    (br : JetDist 1 (quadrant η) r (fun _ => 0) C)
    (bw : JetDist 1 (quadrant η) ω (fun _ => 0) C)
    (bp : JetDist 1 (quadrant η) φ (fun _ => 0) C) :
    SourceBounds η Λ r ω φ C
      (|Λ|/2*Real.exp C*C+C^2+|Λ|/2*Real.exp C) := by
  have hb (z : ℝ × ℝ) (hz : z ∈ quadrant η) :
      |r z| ≤ C ∧ |ω z| ≤ C ∧ |scalarP η φ z| ≤ C ∧ |scalarQ η φ z| ≤ C := by
    exact ⟨by simpa using br.1 z hz,by simpa using bw.1 z hz,
      by simpa [scalarP,partialU] using bp.2.1 z hz,
      by simpa [scalarQ,partialV] using bp.2.2 z hz⟩
  refine ⟨fun z hz => (hb z hz).2.2.1,?_,?_⟩
  · intro z hz
    have heq : |radiusSource Λ r ω z| = |Λ|/2*Real.exp (ω z)*|r z| := by
      simp [radiusSource,abs_mul,abs_div,abs_of_pos (Real.exp_pos _)]
    rw [heq]
    calc
      _ ≤ |Λ|/2*Real.exp C*C := by
        gcongr
        · exact (le_abs_self _).trans (hb z hz).2.1
        · exact (hb z hz).1
      _ ≤ _ := by nlinarith [sq_nonneg C,Real.exp_pos C,abs_nonneg Λ]
  · intro z hz
    calc
      |omegaSource η Λ ω φ z| ≤ |scalarP η φ z| * |scalarQ η φ z|+|Λ|/2*Real.exp (ω z) := by
        dsimp only [omegaSource]
        grw [abs_add_le]
        simp [abs_mul,abs_div,abs_of_pos (Real.exp_pos _)]
      _ ≤ C*C+|Λ|/2*Real.exp C := by
        gcongr
        · exact (hb z hz).2.2.1
        · exact (hb z hz).2.2.2
        · exact (le_abs_self _).trans (hb z hz).2.1
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0 ≤ |Λ|/2*Real.exp C) hC]

end CriticalCollapse.BnChainD
