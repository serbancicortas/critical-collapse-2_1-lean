module

public import CriticalCollapse.Proofs.RiEps.GammaRadialCalculus
public import CriticalCollapse.Proofs.RiEps.GammaMixedSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): uniform outgoing gamma
weights through order three from the three source coefficient jets. -/
theorem gammaTransport_radial_bounds
    {D : Set (ℝ × ℝ)} {G S : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hG : ContDiffOn ℝ 3 G D)
    (hS : ContDiffOn ℝ 2 S D)
    (heq : EqOn (partialV D G) (fun q => G q*S q) D)
    {p : ℝ × ℝ} (hp : p ∈ D) {A B w V : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : 0 ≤ w) (hV : 0 < V)
    (hg : |G p| ≤ A*w) (hs : |S p| ≤ B/V)
    (hsv : |partialV D S p| ≤ B/V^(2 : ℕ))
    (hsvv : |partialV D (partialV D S) p| ≤ B/V^(3 : ℕ)) :
    |partialV D G p| ≤ A*B*w/V ∧
    |partialV D (partialV D G) p| ≤ A*(B+B^(2 : ℕ))*w/V^(2 : ℕ) ∧
    |partialV D (partialV D (partialV D G)) p| ≤ A*(B+3*B^(2 : ℕ)+B^(3 : ℕ))*w/V^(3 : ℕ) := by
  obtain ⟨h2,h3⟩ := gammaTransport_radialJets hD hG hS heq hp
  rw [heq hp,h2,h3]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    calc
      _ ≤ (A*w)*(B/V) := by gcongr
      _ = _ := by ring
  · rw [abs_mul]
    calc
      _ ≤ (A*w)*(|partialV D S p|+|S p|^(2 : ℕ)) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_pow])
      _ ≤ (A*w)*(B/V^(2 : ℕ)+(B/V)^(2 : ℕ)) := by gcongr
      _ = _ := by ring
  · rw [abs_mul]
    calc
      _ ≤ (A*w)*(|partialV D (partialV D S) p|+3*|S p| *|partialV D S p|+|S p|^(3 : ℕ)) := by
        gcongr
        have h1 := abs_add_le (partialV D (partialV D S) p) (3*S p*partialV D S p)
        have h2 := abs_add_le (partialV D (partialV D S) p+3*S p*partialV D S p) ((S p)^(3 : ℕ))
        simp only [abs_mul,abs_pow,show |(3:ℝ)| = 3 by norm_num] at h1 h2
        linarith only [h1,h2]
      _ ≤ (A*w)*(B/V^(3 : ℕ)+3*(B/V)*(B/V^(2 : ℕ))+(B/V)^(3 : ℕ)) := by gcongr
      _ = _ := by ring

end CriticalCollapse.RiEps
