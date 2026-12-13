module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Mgi284

/-- Graph node `MG-H1-IMP#weighted-energy`:
the weighted Hardy and exact integration-by-parts formulas imply coercivity.
Here B,P,Q,G,T are the boundary value and integrals in those source formulas. -/
theorem mgH1Imp_coercivity {ρ B P Q G T : ℝ}
    (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hH : B + (1 + ρ) * Q ≤ P + G)
    (hI : T = 3 / 8 * B + (3 * (2 + ρ) * Q - 3 * G) / 8) :
    (1 - ρ / 2) * P - T ≥
      (1 - ρ / 2 - (7 + 3 * ρ) / (8 * (1 + ρ))) * P + Q / 8 - G / 2 := by
  have hd : 0 < 8 * (1 + ρ) := by positivity
  have hc : 0 ≤ (7 + 3 * ρ) / (8 * (1 + ρ)) := by positivity
  have hc3 : 3 / 8 ≤ (7 + 3 * ρ) / (8 * (1 + ρ)) := by
    rw [le_div_iff₀ hd]; nlinarith
  have hc7 : (7 + 3 * ρ) / (8 * (1 + ρ)) ≤ 7 / 8 := by
    rw [div_le_iff₀ hd]; nlinarith
  have he : (7 + 3 * ρ) / (8 * (1 + ρ)) * (1 + ρ) = (7 + 3 * ρ) / 8 := by
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hH hc
  have heQ := congrArg (fun z : ℝ => z * Q) he
  nlinarith only [hI, hmul, heQ,mul_nonneg (sub_nonneg.mpr hc3) hB,
    mul_nonneg (sub_nonneg.mpr hc7) hG]

/-- Graph node `MG-H1-IMP#weighted-energy`:
the exact fixed-weight coefficient is 631/5050; the displayed decimal is a lower bound. -/
theorem mgH1Imp_coefficient :
    (1 - (1 / 100 : ℝ) / 2 - (7 + 3 * (1 / 100 : ℝ)) /
      (8 * (1 + (1 / 100 : ℝ)))) = 631 / 5050 ∧
    (1 / 9 : ℝ) ≤ 631 / 5050 ∧ (12495 / 100000 : ℝ) < 631 / 5050 := by
  norm_num

/-- Graph node `MG-H1-IMP`, numerical closing step:
the stated energy inequality gives the uniform sum bound and pointwise constant.
S and B denote the source slice energy and weighted bulk. -/
theorem mgH1Imp_closing {S B A At : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hAt : 0 ≤ At)
    (h : S + B / 10 ≤ At ^ 2 / 1000 + (13 / 10000000 : ℝ) * A ^ 2) :
    S + B ≤ (A ^ 2 + At ^ 2) / 50 ∧
    (A ^ 2 + At ^ 2) / 50 ≤ A ^ 2 + At ^ 2 ∧
    Real.sqrt S ≤ (A + At) / 30 ∧ (A + At) / 30 ≤ A + At := by
  have hsum : S + B ≤ (A ^ 2 + At ^ 2) / 50 := by
    nlinarith [sq_nonneg A, sq_nonneg At]
  have hs : S ≤ ((A + At) / 30) ^ 2 := by
    nlinarith [sq_nonneg A, sq_nonneg At, mul_nonneg hA hAt]
  refine ⟨hsum, by nlinarith [sq_nonneg A, sq_nonneg At], ?_, by linarith⟩
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hs⟩

/-- Graph node `MG-H2#absorption`:
finite real energy satisfying the sup-energy inequality obeys sharp absorption. -/
theorem mgH2Absorption {E I κ : ℝ} (hκ : κ < 1)
    (h : E ^ 2 ≤ I + κ * E ^ 2) : E ^ 2 ≤ I / (1 - κ) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 - κ)).mpr
  nlinarith

/-- Graph node `MG-H2#absorption`:
with the source κ=2.1·10⁻⁵, sharp absorption implies the factor 1.0001. -/
theorem mgH2Absorption_explicit {E I : ℝ}
    (h : E ^ 2 ≤ I + (21 / 1000000 : ℝ) * E ^ 2) :
    E ^ 2 ≤ (1 - (21 / 1000000 : ℝ))⁻¹ * I ∧
    (1 - (21 / 1000000 : ℝ))⁻¹ * I ≤ (10001 / 10000 : ℝ) * I := by
  have hI : 0 ≤ I := by nlinarith [sq_nonneg E]
  have hab := mgH2Absorption (κ := (21 / 1000000 : ℝ)) (by norm_num) h
  constructor
  · simpa only [div_eq_mul_inv, mul_comm] using hab
  · exact mul_le_mul_of_nonneg_right (by norm_num) hI

/-- Graph node `MG-H2#h2bc`:
the sharp H2a bound and η≤10⁻³ recover the source constant 10 I₀+1. -/
theorem mgH2_h2c_closing {E η I : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1 / 1000) (h : E ^ 2 ≤ (10001 / 10000 : ℝ) * I) :
    (3 * E + η) ^ 2 ≤ 10 * I + 1 := by
  have hη2 : η ^ 2 ≤ (1 / 1000000 : ℝ) := by nlinarith
  have hI : 0 ≤ I := by nlinarith [sq_nonneg E]
  have hy : (3 * E + η) ^ 2 ≤ (101 / 100 : ℝ) * (3 * E) ^ 2 + 101 * η ^ 2 := by
    nlinarith [sq_nonneg (3 * E / 10 - 10 * η)]
  nlinarith

/-- Graph node `MG-H2#absorption`: taking the
supremum of the source subdomain inequalities and absorbing the source κ.
The displayed bound itself proves boundedness of the finite real sup-energy set. -/
theorem mgH2Absorption_sup {S : Set ℝ} {I : ℝ} (hS : S.Nonempty)
    (h : ∀ e ∈ S, e ≤ I + (21 / 1000000 : ℝ) * sSup S) :
    sSup S ≤ (1 - (21 / 1000000 : ℝ))⁻¹ * I := by
  have hb : BddAbove S := ⟨I + (21 / 1000000 : ℝ) * sSup S, h⟩
  have hs := csSup_le hS h
  have hd : (0 : ℝ) < 1 - (21 / 1000000 : ℝ) := by norm_num
  have hh : sSup S ≤ I / (1 - (21 / 1000000 : ℝ)) := (le_div_iff₀ hd).mpr (by linarith)
  simpa only [div_eq_mul_inv, mul_comm] using hh

/-- Graph node `MG-H2#h2bc`: S1 bounds the square
of the geometric L² error η by 10⁻⁶, without any square-root convention. -/
theorem mgH2_eta_sq_small {Λ δ rs : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hrs : 0 ≤ rs) (hS1 : rs ≤ δ ^ 3 / (2000 * (1 + |Λ|))) :
    (2 * |Λ| / δ) ^ 2 * rs ^ 2 / δ ≤ (1 / 1000000 : ℝ) := by
  have hL := abs_nonneg Λ
  have hmul := (le_div_iff₀ (by positivity : 0 < 2000 * (1 + |Λ|))).mp hS1
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ rs * (2000 * (1 + |Λ|))) hmul 2
  have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hd6 : (δ ^ 3) ^ 2 ≤ δ ^ 3 := by nlinarith [pow_nonneg hδ0.le 3]
  have hLL : |Λ| ^ 2 ≤ (1 + |Λ|) ^ 2 := by nlinarith
  have hlow := mul_le_mul_of_nonneg_right hLL (sq_nonneg rs)
  have he : (2 * |Λ| / δ) ^ 2 * rs ^ 2 / δ = 4 * |Λ| ^ 2 * rs ^ 2 / δ ^ 3 := by field_simp; ring
  rw [he, div_le_iff₀ (pow_pos hδ0 3)]
  nlinarith only [hsq,hd6,hlow]

/-- Graph node `MG-H1-IMP#weighted-energy`:
algebraic assembly of the source transport identity, coercivity, and four
error estimates. P,Q are the raw weighted bulks and Pg,Qg include gamma-bar.
This lemma only combines the displayed source analytic inputs. -/
theorem mgH1Imp_energy_combine {S S0 Lhs P Q Pg Qg Gm Ge Bd Bu c A At : ℝ}
    (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) (hc : c ≤ 1 / 4000000)
    (hP : P ≤ Pg) (hQ : Q ≤ Qg)
    (hco : S + Pg / 9 + Qg / 8 - Gm / 2 ≤ Lhs)
    (hid : Lhs = S0 + Ge + Bd + Bu)
    (hGm : Gm / 2 ≤ c * Q) (hGe : Ge ≤ 3 * c * P) (hBd : Bd ≤ 2 * c * P)
    (hBu : Bu ≤ (13 / 10000000 : ℝ) * A ^ 2) (hS0 : S0 ≤ At ^ 2 / 1000) :
    S + (P + Q) / 10 ≤ At ^ 2 / 1000 + (13 / 10000000 : ℝ) * A ^ 2 := by
  have hcP := mul_le_mul_of_nonneg_right hc hP0
  have hcQ := mul_le_mul_of_nonneg_right hc hQ0
  nlinarith only [hP,hQ,hco,hid,hGm,hGe,hBd,hBu,hS0,hcP,hcQ,hP0,hQ0]

end CriticalCollapse.Mgi284
