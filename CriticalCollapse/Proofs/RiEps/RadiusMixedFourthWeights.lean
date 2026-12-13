module

public import CriticalCollapse.Proofs.RiEps.RadiusMixedFourth

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.6, U6): the two
remaining fourth-radius weights follow from the primitive squared-lapse
jets and the radius scale absorption. A represents X to the background
exponent. C(B) precedes the solution, point and scales. -/
theorem radius_mixedFourth_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → D ⊆ closure (interior D) →
      |Lambda/2| ≤ B → ∀ {p : ℝ × ℝ}, p ∈ D →
      ∀ {U V A : ℝ}, 0 < U → 0 < V → V ≤ U → 0 ≤ A →
      0 ≤ r p → r p ≤ U → r p*U*A ≤ B →
      |partialU D r p| ≤ B → |partialV D r p| ≤ B →
      |partialU D (partialV D r) p| ≤ B*r p*A →
      |partialV D (partialV D r) p| ≤ B*r p*A*(U/V) →
      |O p| ≤ B*A → |partialU D O p| ≤ B*A/U → |partialV D O p| ≤ B*A/V →
      |partialU D (partialV D O) p| ≤ B*A/(U*V) →
      |partialV D (partialV D O) p| ≤ B*A/V^2 →
      |partialU D (partialU D (partialV D (partialV D r))) p| ≤ C*A/V ∧
      |partialU D (partialV D (partialV D (partialV D r))) p| ≤ C*A*(U/V)/V := by
  let K := B^2+2*B^3+B^4
  let C := 1+K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKC : K ≤ C := by dsimp [C]; linarith only []
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D O r phi Lambda hs hclosure hlam p hp U V A hU hV hVU hA hr0 hrU hscale
    hru hrv hruv hrvv hO hOu hOv hOuv hOvv
  have hRA : r p*A ≤ B/V := by
    apply (le_div_iff₀ hV).2
    calc
      _ ≤ r p*A*U := by gcongr
      _ = r p*U*A := by ring
      _ ≤ B := hscale
  have hruv' : |partialU D (partialV D r) p| ≤ B^2/V := by
    calc
      _ ≤ B*(r p*A) := by simpa only [mul_assoc] using hruv
      _ ≤ B*(B/V) := by gcongr
      _ = _ := by ring
  have hrvv' : |partialV D (partialV D r) p| ≤ B^2/V*(U/V) := by
    calc
      _ ≤ B*(r p*A)*(U/V) := by simpa only [mul_assoc] using hrvv
      _ ≤ B*(B/V)*(U/V) := by gcongr
      _ = _ := by ring
  have hOu' : |partialU D O p| ≤ B*A/V :=
    hOu.trans (div_le_div_of_nonneg_left (by positivity) hV hVU)
  have H := radius_mixedFourth_equations hs hclosure hp
  constructor
  · rw [H.2.2.1,abs_mul]
    calc
      _ ≤ |Lambda/2| *(r p*|partialU D (partialV D O) p|+
          |partialV D r p| *|partialU D O p|+|partialU D r p| *|partialV D O p|+
          |O p| *|partialU D (partialV D r) p|) := by
        gcongr
        have h1 := abs_add_le (r p*partialU D (partialV D O) p) (partialV D r p*partialU D O p)
        have h2 := abs_add_le (r p*partialU D (partialV D O) p+partialV D r p*partialU D O p)
          (partialU D r p*partialV D O p)
        have h3 := abs_add_le (r p*partialU D (partialV D O) p+partialV D r p*partialU D O p+
          partialU D r p*partialV D O p) (O p*partialU D (partialV D r) p)
        simp only [abs_mul,abs_of_nonneg hr0] at h1 h2 h3
        linarith only [h1,h2,h3]
      _ ≤ B*(U*(B*A/(U*V))+B*(B*A/V)+B*(B*A/V)+(B*A)*(B^2/V)) := by gcongr
      _ = K*A/V := by dsimp only [K]; field_simp; ring
      _ ≤ C*A/V := by gcongr
  · rw [H.2.2.2,abs_mul]
    calc
      _ ≤ |Lambda/2| *(r p*|partialV D (partialV D O) p|+
          2*|partialV D r p| *|partialV D O p|+|O p| *|partialV D (partialV D r) p|) := by
        gcongr
        have h1 := abs_add_le (r p*partialV D (partialV D O) p) (2*partialV D r p*partialV D O p)
        have h2 := abs_add_le (r p*partialV D (partialV D O) p+2*partialV D r p*partialV D O p)
          (O p*partialV D (partialV D r) p)
        simp only [abs_mul,abs_of_nonneg hr0,show |(2:ℝ)| = 2 by norm_num] at h1 h2
        linarith only [h1,h2]
      _ ≤ B*(U*(B*A/V^2)+2*B*(B*A/V)+(B*A)*(B^2/V*(U/V))) := by gcongr
      _ = (B^2+B^4)*A*(U/V)/V+2*B^3*A/V := by field_simp; ring
      _ ≤ (B^2+B^4)*A*(U/V)/V+2*B^3*A/V*(U/V) := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) ((one_le_div hV).2 hVU)
      _ = K*A*(U/V)/V := by dsimp only [K]; ring
      _ ≤ C*A*(U/V)/V := by gcongr

end CriticalCollapse.RiEps
