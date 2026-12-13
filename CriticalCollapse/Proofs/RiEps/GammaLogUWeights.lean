module

public import CriticalCollapse.Proofs.RiEps.GammaPureUJets

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.9, U10): actual first,
second and third-u log-gamma weights and the mixed u-v weight, derived
in the reviewed noncircular order from U1/U5/U8 and primitive scale
absorptions. A is X to the background exponent; A times the logarithmic
factor is absorbed by the earlier integrable-exponent lemma.
The common coefficient is fixed before solutions, points and scales. -/
theorem gamma_logU_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → D ⊆ closure (interior D) →
      (∀ q ∈ D, 0 < partialV D r q) → |Lambda/2| ≤ B →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U V X A : ℝ},
      0 < U → U ≤ 1 → 0 < V → V ≤ U → 1 ≤ X → 0 ≤ A →
      0 ≤ r p → r p ≤ U → r p*U*A ≤ B → A*U^2 ≤ B →
      A*(1+Real.log X) ≤ B*X →
      let G := fun q => O q/partialV D r q
      let L := fun q => Real.log (O q)
      let H := fun q => Real.log (G q)
      |G p| ≤ B*A → |partialV D G p| ≤ B*A/V →
      |partialU D r p| ≤ B → |partialV D r p| ≤ B →
      |partialU D (partialU D r) p| ≤ B*U →
      |partialU D L p| ≤ B/U →
      |partialU D (partialU D L) p| ≤ B/U^2*(1+Real.log X) →
      |partialU D (partialU D (partialU D L)) p| ≤ B/U^3*X →
      |partialU D (partialV D L) p| ≤ B/(U*V) →
      |partialU D H p| ≤ C/U ∧
      |partialU D (partialU D H) p| ≤ C/U^2*(1+Real.log X) ∧
      |partialU D (partialU D (partialU D H)) p| ≤ C/U^3*X ∧
      |partialU D (partialV D H) p| ≤ C/(U*V) := by
  let c1 := B+B^3
  let g1 := B*c1
  let c2 := B+B^2*g1+B^4
  let g2 := B*(c2+c1^2)
  let K := B*g2+2*B^2*g1+B^3
  let c3 := B+B*K
  let cm := B+B^3+B^4
  let C := 1+c1+c2+c3+cm
  have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
  have hg1 : 0 ≤ g1 := by dsimp [g1]; positivity
  have hc2 : 0 ≤ c2 := by dsimp [c2]; positivity
  have hg2 : 0 ≤ g2 := by dsimp [g2]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc3 : 0 ≤ c3 := by dsimp [c3]; positivity
  have hcm : 0 ≤ cm := by dsimp [cm]; positivity
  have hC1 : c1 ≤ C := by dsimp only [C]; linarith only [hc2,hc3,hcm]
  have hC2 : c2 ≤ C := by dsimp only [C]; linarith only [hc1,hc3,hcm]
  have hC3 : c3 ≤ C := by dsimp only [C]; linarith only [hc1,hc2,hcm]
  have hCm : cm ≤ C := by dsimp only [C]; linarith only [hc1,hc2,hc3]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D O r phi Lambda hs hclosure hP hlam p hp U V X A hU hU1 hV hVU hX hA
    hr0 hrU hrUA hAU hAL G L H hG hGv hru hrv hruu hLu hLuu hLuuu hLuv
  have hL : 1 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hUinv : U ≤ 1/U := by
    apply (le_div_iff₀ hU).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hU1) (by positivity : 0 ≤ 1+U)]
  have hUi3 : 1/U ≤ 1/U^3 := by
    apply (div_le_div_iff₀ hU (pow_pos hU 3)).2
    have H := mul_nonneg (sub_nonneg.mpr hU1) (by positivity : 0 ≤ 1+U)
    nlinarith only [mul_nonneg hU.le H]
  have hRA : r p*A ≤ B/U := (le_div_iff₀ hU).2 (by nlinarith only [hrUA])
  have hAb : A ≤ B/U^2 := (le_div_iff₀ (pow_pos hU 2)).2 hAU
  have hruu' : |partialU D (partialU D r) p| ≤ B/U := by
    simpa only [mul_one_div] using hruu.trans (mul_le_mul_of_nonneg_left hUinv hB)
  have hPv : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV hs.2.2.2.1 hs.2.1
  have hGc : ContDiffOn ℝ 3 G D := hs.2.2.1.div hPv (fun q hq => (hP q hq).ne')
  have hGpos : ∀ q ∈ D, 0 < G q := fun q hq => div_pos (hs.2.2.2.2.2.1 q hq) (hP q hq)
  have hj := gamma_pureU_log_jets hs.2.1 hGc hGpos hp
  change (partialU D G p = G p*partialU D H p) ∧
    (partialU D (partialU D G) p = G p*(partialU D (partialU D H) p+(partialU D H p)^2)) ∧ _ at hj
  have hlog := gamma_logU_higher_jets hs hclosure hP hp
  change (partialU D (partialU D H) p = partialU D (partialU D L) p-
      (Lambda/2)*(r p*partialU D G p+G p*partialU D r p)) ∧
    (partialU D (partialU D (partialU D H)) p = partialU D (partialU D (partialU D L)) p-
      (Lambda/2)*(r p*partialU D (partialU D G) p+2*partialU D r p*partialU D G p+
        G p*partialU D (partialU D r) p)) ∧
    (partialU D (partialV D H) p = partialU D (partialV D L) p-
      (Lambda/2)*(r p*partialV D G p+G p*partialV D r p)) at hlog
  have hH1 : |partialU D H p| ≤ c1/U := by
    rw [gamma_logU_of_solution hs hP hp]
    calc
      _ ≤ |partialU D L p|+|Lambda/2| *|G p| *r p := by
        simpa only [abs_mul,abs_of_nonneg hr0] using
          abs_sub (partialU D L p) ((Lambda/2)*G p*r p)
      _ ≤ B/U+B*((B*A)*r p) := by
        apply add_le_add hLu
        calc
          _ ≤ B*(B*A)*r p := mul_le_mul_of_nonneg_right
            (mul_le_mul hlam hG (abs_nonneg _) hB) hr0
          _ = _ := by ring
      _ = B/U+B*(B*(r p*A)) := by ring
      _ ≤ B/U+B*(B*(B/U)) := by gcongr
      _ = _ := by dsimp only [c1]; ring
  have hGu : |partialU D G p| ≤ g1*A/U := by
    rw [hj.1,abs_mul]
    calc
      _ ≤ (B*A)*(c1/U) := by gcongr
      _ = _ := by dsimp only [g1]; ring
  have hH2 : |partialU D (partialU D H) p| ≤ c2/U^2*(1+Real.log X) := by
    rw [hlog.1]
    calc
      _ ≤ |partialU D (partialU D L) p|+|Lambda/2| *(r p*|partialU D G p|+|G p| *|partialU D r p|) := by
        exact (abs_sub _ _).trans (by rw [abs_mul]; gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg hr0]))
      _ ≤ B/U^2*(1+Real.log X)+B*(U*(g1*A/U)+(B*A)*B) := by gcongr
      _ = B/U^2*(1+Real.log X)+(B*g1+B^3)*A := by field_simp
      _ ≤ B/U^2*(1+Real.log X)+(B*g1+B^3)*(B/U^2) := by gcongr
      _ = B/U^2*(1+Real.log X)+(B^2*g1+B^4)/U^2 := by ring
      _ ≤ c2/U^2*(1+Real.log X) := by
        have hh := le_mul_of_one_le_right (show 0 ≤ (B^2*g1+B^4)/U^2 by positivity) hL
        dsimp only [c2]
        simp only [div_eq_mul_inv] at hh ⊢
        nlinarith only [hh]
  have hGuu : |partialU D (partialU D G) p| ≤ g2*A/U^2*(1+Real.log X) := by
    rw [hj.2.1,abs_mul]
    calc
      _ ≤ |G p| *(|partialU D (partialU D H) p|+|partialU D H p|^2) := by
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_pow])
      _ ≤ (B*A)*(c2/U^2*(1+Real.log X)+(c1/U)^2) := by gcongr
      _ = (B*c2)*A/U^2*(1+Real.log X)+(B*c1^2)*A/U^2 := by ring
      _ ≤ g2*A/U^2*(1+Real.log X) := by
        have hh := le_mul_of_one_le_right (show 0 ≤ (B*c1^2)*A/U^2 by positivity) hL
        dsimp only [g2]
        simp only [div_eq_mul_inv] at hh ⊢
        nlinarith only [hh]
  have hH3 : |partialU D (partialU D (partialU D H)) p| ≤ c3/U^3*X := by
    rw [hlog.2.1]
    calc
      _ ≤ |partialU D (partialU D (partialU D L)) p|+|Lambda/2| *
          (r p*|partialU D (partialU D G) p|+2*|partialU D r p| *|partialU D G p|+
            |G p| *|partialU D (partialU D r) p|) := by
        apply (abs_sub _ _).trans
        rw [abs_mul]
        gcongr
        have h1 := abs_add_le (r p*partialU D (partialU D G) p) (2*partialU D r p*partialU D G p)
        have h2 := abs_add_le (r p*partialU D (partialU D G) p+2*partialU D r p*partialU D G p)
          (G p*partialU D (partialU D r) p)
        simp only [abs_mul,abs_of_nonneg hr0,show |(2:ℝ)| = 2 by norm_num] at h1 h2
        linarith only [h1,h2]
      _ ≤ B/U^3*X+B*(U*(g2*A/U^2*(1+Real.log X))+2*B*(g1*A/U)+(B*A)*(B/U)) := by gcongr
      _ = B/U^3*X+(B*g2)*A/U*(1+Real.log X)+(2*B^2*g1+B^3)*A/U := by field_simp; ring
      _ ≤ B/U^3*X+K*A/U*(1+Real.log X) := by
        have hh := le_mul_of_one_le_right (show 0 ≤ (2*B^2*g1+B^3)*A/U by positivity) hL
        dsimp only [K]
        simp only [div_eq_mul_inv] at hh ⊢
        nlinarith only [hh]
      _ = B/U^3*X+(K/U)*(A*(1+Real.log X)) := by ring
      _ ≤ B/U^3*X+(K/U)*(B*X) := by gcongr
      _ = B/U^3*X+(B*K*X)*(1/U) := by ring
      _ ≤ B/U^3*X+(B*K*X)*(1/U^3) := by gcongr
      _ = _ := by dsimp only [c3]; ring
  have hHm : |partialU D (partialV D H) p| ≤ cm/(U*V) := by
    rw [hlog.2.2]
    calc
      _ ≤ |partialU D (partialV D L) p|+|Lambda/2| *(r p*|partialV D G p|+|G p| *|partialV D r p|) := by
        exact (abs_sub _ _).trans (by rw [abs_mul]; gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg hr0]))
      _ ≤ B/(U*V)+B*(r p*(B*A/V)+(B*A)*B) := by gcongr
      _ = B/(U*V)+B*(B/V*(r p*A)+B^2*A) := by ring
      _ ≤ B/(U*V)+B*(B/V*(B/U)+B^2*(B/U^2)) := by gcongr
      _ = B/(U*V)+B^3/(U*V)+B^4/U^2 := by ring
      _ ≤ B/(U*V)+B^3/(U*V)+B^4/(U*V) := by
        gcongr
        nlinarith only [mul_le_mul_of_nonneg_left hVU hU.le]
      _ = _ := by dsimp only [cm]; ring
  exact ⟨hH1.trans (by gcongr),hH2.trans (by gcongr),hH3.trans (by gcongr),hHm.trans (by gcongr)⟩

end CriticalCollapse.RiEps
