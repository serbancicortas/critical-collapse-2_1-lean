module

public import CriticalCollapse.Proofs.RiEps.GammaPureUJets

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.9, U11): the actual
u-u-v gamma jet follows from differentiating G_v=G S twice in u.
Only finite C3 gamma and C2 source regularity is used. -/
theorem gammaTransport_secondU_firstV
    {D : Set (ℝ × ℝ)} {G S : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hG : ContDiffOn ℝ 3 G D) (hS : ContDiffOn ℝ 2 S D)
    (heq : EqOn (partialV D G) (fun q => G q*S q) D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (partialV D G)) p =
      partialU D (partialU D G) p*S p+2*partialU D G p*partialU D S p+
      G p*partialU D (partialU D S) p := by
  have he : EqOn (partialU D (partialV D G)) (partialU D (fun q => G q*S q)) D :=
    fun q hq => partialU_congr heq hq
  rw [partialU_congr he hp,partialU_secondProduct hD (hG.of_le (by norm_num)) hS hp]

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.9, U11): all four
registered u gamma weights follow in their noncircular order from the
log-gamma jets and the source coefficient. The common coefficient is
fixed before domains, fields and scales. -/
theorem gamma_pureU_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {G S : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → ContDiffOn ℝ 3 G D → ContDiffOn ℝ 2 S D →
      (∀ q ∈ D, 0 < G q) → EqOn (partialV D G) (fun q => G q*S q) D →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U V X A : ℝ}, 0 < U → 0 < V → 1 ≤ X → 0 ≤ A →
      let H := fun q => Real.log (G q)
      |G p| ≤ B*A → |partialU D H p| ≤ B/U →
      |partialU D (partialU D H) p| ≤ B/U^2*(1+Real.log X) →
      |partialU D (partialU D (partialU D H)) p| ≤ B/U^3*X →
      |S p| ≤ B/V → |partialU D S p| ≤ B/(U*V) →
      |partialU D (partialU D S) p| ≤ B/(U^2*V)*X →
      |partialU D G p| ≤ C*A/U ∧
      |partialU D (partialU D G) p| ≤ C*A/U^2*(1+Real.log X) ∧
      |partialU D (partialU D (partialU D G)) p| ≤ C*A/U^3*X ∧
      |partialU D (partialU D (partialV D G)) p| ≤ C*A/(U^2*V)*X := by
  let C1 := B^2
  let C2 := B^2+B^3
  let C3 := B^2+3*B^3+B^4
  let C4 := B*C2+2*B*C1+B^2
  let C := 1+C1+C2+C3+C4
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  have hC3 : 0 ≤ C3 := by dsimp [C3]; positivity
  have hC4 : 0 ≤ C4 := by dsimp [C4]; positivity
  have hCC1 : C1 ≤ C := by dsimp only [C]; linarith only [hC2,hC3,hC4]
  have hCC2 : C2 ≤ C := by dsimp only [C]; linarith only [hC1,hC3,hC4]
  have hCC3 : C3 ≤ C := by dsimp only [C]; linarith only [hC1,hC2,hC4]
  have hCC4 : C4 ≤ C := by dsimp only [C]; linarith only [hC1,hC2,hC3]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D G S hD hG hS hpos heq p hp U V X A hU hV hX hA H h0 h1 h2 h3 hs hsu hsuu
  have hXp : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hL : 1 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hLX : 1+Real.log X ≤ X := by
    simpa using one_add_log_le_rpow hX (t := 1) (by norm_num) (by norm_num)
  have hj := gamma_pureU_log_jets hD hG hpos hp
  change (partialU D G p = G p*partialU D H p) ∧
    (partialU D (partialU D G) p = G p*(partialU D (partialU D H) p+(partialU D H p)^2)) ∧
    (partialU D (partialU D (partialU D G)) p = G p*(partialU D (partialU D (partialU D H)) p+
      3*partialU D H p*partialU D (partialU D H) p+(partialU D H p)^3)) at hj
  have hGu : |partialU D G p| ≤ C1*A/U := by
    rw [hj.1,abs_mul]
    calc
      _ ≤ (B*A)*(B/U) := by gcongr
      _ = _ := by dsimp only [C1]; ring
  have hGuu : |partialU D (partialU D G) p| ≤ C2*A/U^2*(1+Real.log X) := by
    rw [hj.2.1,abs_mul]
    calc
      _ ≤ |G p| *(|partialU D (partialU D H) p|+|partialU D H p|^2) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_pow])
      _ ≤ (B*A)*(B/U^2*(1+Real.log X)+(B/U)^2) := by gcongr
      _ = B^2*A/U^2*(1+Real.log X)+B^3*A/U^2 := by ring
      _ ≤ C2*A/U^2*(1+Real.log X) := by
        have hh := le_mul_of_one_le_right (show 0 ≤ B^3*A/U^2 by positivity) hL
        dsimp only [C2]
        simp only [div_eq_mul_inv] at hh ⊢
        nlinarith only [hh]
  have hGuuu : |partialU D (partialU D (partialU D G)) p| ≤ C3*A/U^3*X := by
    rw [hj.2.2,abs_mul]
    calc
      _ ≤ |G p| *(|partialU D (partialU D (partialU D H)) p|+
          3*|partialU D H p| *|partialU D (partialU D H) p|+|partialU D H p|^3) := by
        gcongr
        have h1 := abs_add_le (partialU D (partialU D (partialU D H)) p)
          (3*partialU D H p*partialU D (partialU D H) p)
        have h2 := abs_add_le (partialU D (partialU D (partialU D H)) p+
          3*partialU D H p*partialU D (partialU D H) p) ((partialU D H p)^3)
        simp only [abs_mul,abs_pow,show |(3:ℝ)| = 3 by norm_num] at h1 h2
        linarith only [h1,h2]
      _ ≤ (B*A)*(B/U^3*X+3*(B/U)*(B/U^2*(1+Real.log X))+(B/U)^3) := by gcongr
      _ = B^2*A/U^3*X+3*B^3*A/U^3*(1+Real.log X)+B^4*A/U^3 := by ring
      _ ≤ B^2*A/U^3*X+3*B^3*A/U^3*X+B^4*A/U^3*X := by
        exact add_le_add (add_le_add le_rfl (by gcongr)) (le_mul_of_one_le_right (by positivity) hX)
      _ = _ := by dsimp only [C3]; ring
  have hGuuv : |partialU D (partialU D (partialV D G)) p| ≤ C4*A/(U^2*V)*X := by
    rw [gammaTransport_secondU_firstV hD hG hS heq hp]
    calc
      _ ≤ |partialU D (partialU D G) p| *|S p|+
          2*|partialU D G p| *|partialU D S p|+|G p| *|partialU D (partialU D S) p| := by
        have h1 := abs_add_le (partialU D (partialU D G) p*S p) (2*partialU D G p*partialU D S p)
        have h2 := abs_add_le (partialU D (partialU D G) p*S p+2*partialU D G p*partialU D S p)
          (G p*partialU D (partialU D S) p)
        simp only [abs_mul,show |(2:ℝ)| = 2 by norm_num] at h1 h2
        linarith only [h1,h2]
      _ ≤ (C2*A/U^2*(1+Real.log X))*(B/V)+2*(C1*A/U)*(B/(U*V))+(B*A)*(B/(U^2*V)*X) := by gcongr
      _ = (B*C2)*A/(U^2*V)*(1+Real.log X)+(2*B*C1)*A/(U^2*V)+B^2*A/(U^2*V)*X := by ring
      _ ≤ (B*C2)*A/(U^2*V)*X+(2*B*C1)*A/(U^2*V)*X+B^2*A/(U^2*V)*X := by
        exact add_le_add (add_le_add (by gcongr) (le_mul_of_one_le_right (by positivity) hX)) le_rfl
      _ = _ := by dsimp only [C4]; ring
  exact ⟨hGu.trans (by gcongr),hGuu.trans (by gcongr),hGuuu.trans (by gcongr),hGuuv.trans (by gcongr)⟩

end CriticalCollapse.RiEps
