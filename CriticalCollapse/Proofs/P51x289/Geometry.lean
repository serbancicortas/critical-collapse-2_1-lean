module

public import CriticalCollapse.Proofs.Cm232.Calculus
public import CriticalCollapse.Proofs.Elem.B0Par
public import CriticalCollapse.Model.HasTrappedCircle

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- The exterior domain of main-2026-12-04.tex L1846–1848. -/
def exterior (uIn V₀ : ℝ) : Set (ℝ × ℝ) := Ico uIn 0 ×ˢ Icc 0 V₀

/-- The truncated exterior domain of main-2026-12-04.tex L1946 and L2196. -/
def exteriorAux (uIn ε V₀ : ℝ) : Set (ℝ × ℝ) := Icc uIn (-ε) ×ˢ Icc 0 V₀

/-- Graph node P:main-proposition-exterior-region#no-trapped-surfaces
(L1840, L2288): the relative H7 error smaller than one makes the outgoing
expansion positive. Here C is the relative O coefficient in L1840. -/
theorem mainPropositionExteriorRegion_noTrappedSurfaces_relative
    {uIn V₀ κ C a β : ℝ} {r : ℝ × ℝ → ℝ}
    (hκ : 0 < κ) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hsmall : C * |uIn| ^ β < 1)
    (hH7 : ∀ p ∈ exterior uIn V₀,
      |partialV (exterior uIn V₀) r p - (κ/2)*|p.1|^a| ≤
        (κ/2)*|p.1|^a * (C*|p.1|^β)) :
    (∀ p ∈ exterior uIn V₀, 0 < partialV (exterior uIn V₀) r p) ∧
      ¬ HasTrappedCircle (exterior uIn V₀) r := by
  have hpos : ∀ p ∈ exterior uIn V₀, 0 < partialV (exterior uIn V₀) r p := by
    intro p hp
    have hu : p.1 < 0 := hp.1.2
    have huIn : uIn < 0 := hp.1.1.trans_lt hu
    have hle : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hu, abs_of_neg huIn]
      linarith [hp.1.1]
    have he : C*|p.1|^β < 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hle hβ) hC).trans_lt hsmall
    have hb : 0 < (κ/2)*|p.1|^a := mul_pos (by linarith)
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
    have hh := (abs_le.mp (hH7 p hp)).1
    nlinarith
  refine ⟨hpos, ?_⟩
  rintro ⟨p,hp,hneg⟩
  exact (hpos p hp).not_gt hneg

/-- Graph node P:main-proposition-exterior-region#no-trapped-surfaces
(P51-E3-ROWS H7; P51E3-CLOSE C5): for the absolute row coefficient C_E,
the sufficient condition is C_E |u_in|^(2-alpha) < kappa/2. -/
theorem mainPropositionExteriorRegion_noTrappedSurfaces_of_h7
    {n : ℕ} (hn : 4 ≤ n) {uIn V₀ κ C_E : ℝ} {r : ℝ × ℝ → ℝ}
    (hκ : 0 < κ) (hC : 0 ≤ C_E)
    (hsmall : C_E * |uIn|^(2-Elem.b0alpha n) < κ/2)
    (hH7 : ∀ p ∈ exterior uIn V₀,
      |partialV (exterior uIn V₀) r p - (κ/2)*|p.1|^(Elem.b0c n^2+2)| ≤
        C_E*|p.1|^(Elem.b0c n^2+2)*|p.1|^(2-Elem.b0alpha n)) :
    (∀ p ∈ exterior uIn V₀, 0 < partialV (exterior uIn V₀) r p) ∧
      ¬ HasTrappedCircle (exterior uIn V₀) r := by
  apply mainPropositionExteriorRegion_noTrappedSurfaces_relative hκ
    (C := 2*C_E/κ) (a := Elem.b0c n^2+2)
    (by positivity) (Elem.b0Par_two_sub_alpha n hn).2.1.le
  · rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hκ).2
    nlinarith
  · intro p hp
    convert hH7 p hp using 1
    field_simp

/-- Graph node P51E3-RPOS (P51-E3-ROWS L142–148): H5 and H6 give the
radius collar whenever the dimensionless error is at most one quarter. -/
theorem p51e3Rpos_pointwise {u r du C w : ℝ} (hu : u < 0)
    (h5 : |r+u/2| ≤ C*|u|^(w+1)) (h6 : |du+1/2| ≤ C*|u|^w)
    (hsmall : C*|u|^w ≤ 1/4) :
    |u|/4 ≤ r ∧ |du| ≤ 3/4 ∧ |r| ≤ |u| := by
  have hx : 0 < |u| := abs_pos.mpr hu.ne
  have he : |u|^(w+1) = |u|^w*|u| := by rw [Real.rpow_add hx]; simp
  have hb : C*|u|^(w+1) ≤ |u|/4 := by rw [he]; nlinarith
  have hr := abs_le.mp h5
  have hd := abs_le.mp h6
  rw [he] at hr
  rw [abs_of_neg hu] at hb hr hsmall hd ⊢
  refine ⟨by nlinarith, abs_le.mpr ⟨by linarith,by linarith⟩, ?_⟩
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

/-- Graph node P51E3-RPOS (P51-E3-ROWS L142–148): the explicit source
threshold gives the dimensionless quarter-error bound uniformly below it. -/
theorem p51e3Rpos_cutoff {C w x : ℝ} (hC : 0 < C) (hw : 0 < w)
    (hx : 0 ≤ x) (hcut : x ≤ (4*C)^(-(1/w))) : C*x^w ≤ 1/4 := by
  have hp : ((4*C)^(-(1/w)))^w = (4*C)⁻¹ := by
    rw [← Real.rpow_mul (by positivity)]
    have he : -(1/w)*w = (-1:ℝ) := by field_simp
    rw [he, Real.rpow_neg_one]
  have hle := Real.rpow_le_rpow hx hcut hw.le
  rw [hp] at hle
  have hi : (4*C)*(4*C)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hle hC.le]

end CriticalCollapse.P51x289
