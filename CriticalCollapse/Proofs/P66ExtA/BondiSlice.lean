module

public import CriticalCollapse.Proofs.P66ExtA.RadialTransport
public import CriticalCollapse.Proofs.P66ExtA.MetricRadial
public import CriticalCollapse.Proofs.P66ExtA.ScalarRadial

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node EXT-B3 (EXTE-CLOSE §4, gamma comparability): the lapse
and radial slope size rows imply gamma comparable to x^-2. The positive
parameter t is the outgoing weight x^(c^2+1). -/
theorem bondiGamma_ratio_bounds {x t C Ω R : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hC : 0 < C)
    (hΩL : t/(C*x) ≤ Ω) (hΩU : Ω ≤ C*t/x)
    (hRL : x*t/C ≤ R) (hRU : R ≤ C*x*t) :
    1/(C^2*x^2) ≤ Ω/R ∧ Ω/R ≤ C^2/x^2 := by
  have hΩ0 : 0 < Ω := (div_pos ht (mul_pos hC hx)).trans_le hΩL
  have hR0 : 0 < R := (div_pos (mul_pos hx ht) hC).trans_le hRL
  constructor
  · calc
      _ = (t/(C*x))/(C*x*t) := by field_simp
      _ ≤ Ω/R := by gcongr
  · calc
      _ ≤ (C*t/x)/(x*t/C) := by gcongr
      _ = _ := by field_simp

/-- Graph node P:exterior-region-epsilon-proposition#bondi-c3-exterior
(EXT-B3, TeX L.2809–2814, corrected C3): analytic
assembly of every printed Bondi C3 size row on a radial slice. The size
input for phi is supplied by scalarRadial_three_bounds after conversion.
The three first-order equations are the Bondi form of the source system.
The single constant is chosen before x, the radial domain, and all fields;
thus applying this result to an epsilon family preserves uniformity.
This is a radial analytic reduction, not an actual-spacetime node export. -/
theorem bondiSlice_three_bounds {C L : ℝ} (hC : 1 ≤ C) (hL : 0 ≤ L) :
    ∃ K > 0, ∀ (x : ℝ), 0 < x → ∀ (S : Set ℝ), UniqueDiffOn ℝ S →
    ∀ (γ g φ N : ℝ → ℝ),
    ContDiffOn ℝ 3 γ S → ContDiffOn ℝ 3 g S →
    ContDiffOn ℝ 3 φ S → ContDiffOn ℝ 2 N S →
    (∀ ρ ∈ S, x/C ≤ ρ ∧ |ρ| ≤ C*x ∧
      C⁻¹/x^2 ≤ γ ρ ∧ |γ ρ| ≤ C/x^2 ∧ |g ρ| ≤ C ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φ S ρ| ≤ C/x^j) ∧
      |N ρ| ≤ C/x) →
    (∀ ρ ∈ S, derivWithin γ S ρ = γ ρ*ρ*(derivWithin φ S ρ)^2) →
    (∀ ρ ∈ S, derivWithin g S ρ = L*ρ*γ ρ) →
    (∀ ρ ∈ S, derivWithin N S ρ = (g ρ*derivWithin φ S ρ/2-N ρ)/(2*ρ)) →
    ContDiffOn ℝ 3 N S ∧ ∀ ρ ∈ S,
      K⁻¹/x^2 ≤ γ ρ ∧ γ ρ ≤ K/x^2 ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j γ S ρ| ≤ K/x^(j+2)) ∧
      |g ρ| ≤ K ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j g S ρ| ≤ K/x^j) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φ S ρ| ≤ K/x^j) ∧
      |N ρ| ≤ K/x ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j N S ρ| ≤ K/x^(j+1)) := by
  let A := C^7+C^3+2*C^4
  let B := C^10+3*C^6+6*C^7+4*C^3+4*C^4
  let D := 1+C+L*C^2+L*(C+C^5)
  let K := 1+C+C^4+A+B+L*C^2+L*(C+C^5)+L*(2*C^4+C^8+C^4+2*C^5)+6*D^5
  have hC0 : 0 < C := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 1 ≤ D := by
    apply le_of_sub_nonneg
    dsimp only [D]
    ring_nf
    positivity
  have hCD : C ≤ D := by
    apply le_of_sub_nonneg
    dsimp only [D]
    ring_nf
    positivity
  have hD1 : L*C^2 ≤ D := by
    apply le_of_sub_nonneg
    dsimp only [D]
    ring_nf
    positivity
  have hD2 : L*(C+C^5) ≤ D := by
    apply le_of_sub_nonneg
    dsimp only [D]
    ring_nf
    positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hCK : C ≤ K := by
    apply le_of_sub_nonneg
    dsimp only [K]
    ring_nf
    positivity
  have hγ1K : C^4 ≤ K := by
    apply le_of_sub_nonneg
    dsimp only [K]
    ring_nf
    positivity
  have hγ2K : A ≤ K := by
    apply le_of_sub_nonneg
    dsimp only [K]
    ring_nf
    positivity
  have hγ3K : B ≤ K := by
    apply le_of_sub_nonneg
    dsimp only [K]
    ring_nf
    positivity
  have hg1K : L*C^2 ≤ K := by
    apply le_of_sub_nonneg
    dsimp only [K]
    ring_nf
    positivity
  have hg2K : L*(C+C^5) ≤ K := by
    apply le_of_sub_nonneg
    dsimp only [K]
    ring_nf
    positivity
  have hg3K : L*(2*C^4+C^8+C^4+2*C^5) ≤ K := by
    apply le_of_sub_nonneg
    dsimp only [K]
    ring_nf
    positivity
  have hNK : 6*D^5 ≤ K := by
    apply le_of_sub_nonneg
    dsimp only [K]
    ring_nf
    positivity
  refine ⟨K,hK,?_⟩
  intro x hx S hS γ g φ N hγ hg hφ hN hSize hGammaEquation hGammaBarEquation hNEquation
  let p := derivWithin φ S
  have hp : ContDiffOn ℝ 2 p S := hφ.derivWithin hS (by norm_num)
  have hp₁ : derivWithin p S = iteratedDerivWithin 2 φ S := by
    rw [show 2 = 1+1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hp₂ : iteratedDerivWithin 2 p S = iteratedDerivWithin 3 φ S := by
    exact (iteratedDerivWithin_succ' (n := 2) (f := φ) (s := S)).symm
  have hγIds := bondiGamma_secondThird_identities hS hγ hp hGammaEquation
  have hgIds := bondiGammaBar_secondThird_identities hS hg (hγ.of_le (by norm_num))
    hGammaBarEquation
  have hMetric (ρ : ℝ) (hρ : ρ ∈ S) :
      |derivWithin γ S ρ| ≤ C^4/x^3 ∧
      |iteratedDerivWithin 2 γ S ρ| ≤ A/x^4 ∧
      |iteratedDerivWithin 3 γ S ρ| ≤ B/x^5 ∧
      |derivWithin g S ρ| ≤ L*C^2/x ∧
      |iteratedDerivWithin 2 g S ρ| ≤ L*(C+C^5)/x^2 ∧
      |iteratedDerivWithin 3 g S ρ| ≤ L*(2*C^4+C^8+C^4+2*C^5)/x^3 := by
    obtain ⟨hr,hrU,hγL,hγU,hg0,hφRows,hN0⟩ := hSize ρ hρ
    have hp0 : |p ρ| ≤ C/x := by
      simpa only [iteratedDerivWithin_one, pow_one] using hφRows 1 (by constructor <;> omega)
    have hp1 : |derivWithin p S ρ| ≤ C/x^2 := by
      rw [hp₁]
      exact hφRows 2 (by constructor <;> omega)
    have hp2 : |iteratedDerivWithin 2 p S ρ| ≤ C/x^3 := by
      rw [hp₂]
      exact hφRows 3 (by constructor <;> omega)
    obtain ⟨b₁,b₂,b₃⟩ := bondiGamma_polynomial_bounds hx hC0.le hγU hrU hp0 hp1 hp2
    have bg₁ : |derivWithin γ S ρ| ≤ C^4/x^3 := by
      rw [hGammaEquation ρ hρ]
      exact b₁
    have bg₂ : |iteratedDerivWithin 2 γ S ρ| ≤ A/x^4 := by
      rw [(hγIds ρ hρ).1]
      exact b₂
    have bg₃ : |iteratedDerivWithin 3 γ S ρ| ≤ B/x^5 := by
      rw [(hγIds ρ hρ).2]
      exact b₃
    obtain ⟨c₁,c₂,c₃⟩ := bondiGammaBar_polynomial_bounds hx hC0.le hL hrU hγU bg₁ bg₂
    exact ⟨bg₁,bg₂,bg₃, by rw [hGammaBarEquation ρ hρ]; exact c₁,
      by rw [(hgIds ρ hρ).1]; exact c₂, by rw [(hgIds ρ hρ).2]; exact c₃⟩
  have hSizeD (ρ : ℝ) (hρ : ρ ∈ S) :
      x/D ≤ ρ ∧ |g ρ| ≤ D ∧ |derivWithin g S ρ| ≤ D/x ∧
      |iteratedDerivWithin 2 g S ρ| ≤ D/x^2 ∧
      |p ρ| ≤ D/x ∧ |derivWithin p S ρ| ≤ D/x^2 ∧
      |iteratedDerivWithin 2 p S ρ| ≤ D/x^3 ∧ |N ρ| ≤ D/x := by
    obtain ⟨hr,hrU,hγL,hγU,hg0,hφRows,hN0⟩ := hSize ρ hρ
    obtain ⟨bγ1,bγ2,bγ3,bg1,bg2,bg3⟩ := hMetric ρ hρ
    have mono {z d : ℝ} {j : ℕ} (hb : |z| ≤ d/x^j) (hd : d ≤ D) :
        |z| ≤ D/x^j := hb.trans (div_le_div_of_nonneg_right hd (by positivity))
    refine ⟨(div_le_div_of_nonneg_left hx.le hC0 hCD).trans hr,
      hg0.trans hCD, ?_, mono bg2 hD2, ?_, ?_, ?_, ?_⟩
    · simpa only [pow_one] using mono (j := 1) (by simpa only [pow_one] using bg1) hD1
    · simpa only [p, iteratedDerivWithin_one, pow_one] using
        mono (hφRows 1 (by constructor <;> omega)) hCD
    · rw [hp₁]
      exact mono (hφRows 2 (by constructor <;> omega)) hCD
    · rw [hp₂]
      exact mono (hφRows 3 (by constructor <;> omega)) hCD
    · simpa only [pow_one] using mono (j := 1) (by simpa only [pow_one] using hN0) hCD
  obtain ⟨hN3,hNRows⟩ := bondiN_radial_bounds hS hx hD hN
    (hg.of_le (by norm_num)) hp hSizeD hNEquation
  refine ⟨hN3,?_⟩
  intro ρ hρ
  obtain ⟨hr,hrU,hγL,hγU,hg0,hφRows,hN0⟩ := hSize ρ hρ
  obtain ⟨bγ1,bγ2,bγ3,bg1,bg2,bg3⟩ := hMetric ρ hρ
  have mono {z d : ℝ} {j : ℕ} (hb : |z| ≤ d/x^j) (hd : d ≤ K) :
      |z| ≤ K/x^j := hb.trans (div_le_div_of_nonneg_right hd (by positivity))
  have casesJ {j : ℕ} (hj : j ∈ Icc (1 : ℕ) 3) : j = 1 ∨ j = 2 ∨ j = 3 := by
    obtain ⟨hj1,hj3⟩ := hj
    omega
  refine ⟨(div_le_div_of_nonneg_right ((inv_le_inv₀ hK hC0).mpr hCK)
      (by positivity)).trans hγL,
    (le_abs_self _).trans (mono hγU hCK), ?_, hg0.trans hCK, ?_,
    (fun j hj => mono (hφRows j hj) hCK), ?_, (fun j hj => mono (hNRows ρ hρ j hj) hNK)⟩
  · intro j hj
    rcases casesJ hj with rfl | rfl | rfl
    · simpa only [iteratedDerivWithin_one] using mono bγ1 hγ1K
    · exact mono bγ2 hγ2K
    · exact mono bγ3 hγ3K
  · intro j hj
    rcases casesJ hj with rfl | rfl | rfl
    · simpa only [iteratedDerivWithin_one, pow_one] using
        mono (j := 1) (by simpa only [pow_one] using bg1) hg1K
    · exact mono bg2 hg2K
    · exact mono bg3 hg3K
  · simpa only [pow_one] using mono (j := 1) (by simpa only [pow_one] using hN0) hCK

end CriticalCollapse.P66ExtA
