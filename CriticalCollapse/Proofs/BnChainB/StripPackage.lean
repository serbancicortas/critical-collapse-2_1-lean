module

public import CriticalCollapse.Proofs.BnChainB.ChartFirst
public import CriticalCollapse.Proofs.BnChainB.StripBounds

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function

/-- Graph node BNCD-H5, the source sufficient common constant
(LAST6-CLOSE §3.2; H5). This is the same five-way
maximum as in the graph contract, expressed by nested binary maxima. -/
noncomputable def stripConstant (A K t₀ a D : ℝ) : ℝ :=
  max 1 (max (A*K*t₀^(-a)) (max (A*K) (max (1/2+A) (K*D+K^2))))

/-- Graph node BNCD-H5, compact-parameter chart package
(LAST6-CLOSE §3.2, steps 1-6). These analytic source-size inputs are
explicit; this lemma does not silently replace complete STRIP2 exports
with fragments under their predecessor names. -/
theorem bncdH5_chart_package {s t : Set ℝ} {x Ω r φ : ℝ → ℝ}
    {A K t₀ a D : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) (ht₀ : 0 < t₀)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : ContDiffOn ℝ 2 x s) (hm : MapsTo x s t)
    (hΩ : ContDiffOn ℝ 1 Ω t) (hr : ContDiffOn ℝ 1 r t)
    (hφ : ContDiffOn ℝ 1 φ t)
    (hchart : ∀ z ∈ s, K⁻¹ ≤ derivWithin x s z ∧
      derivWithin x s z ≤ K ∧ |iteratedDerivWithin 2 x s z| ≤ K)
    (hsize : ∀ y ∈ t, t₀^a/A ≤ Ω y ∧ Ω y ≤ A ∧
      0 ≤ r y ∧ r y ≤ 1/2+A ∧
      |derivWithin r t y|+|derivWithin φ t y|+
        |derivWithin (fun v => Real.log (Ω v)) t y| ≤ D) :
    1 ≤ stripConstant A K t₀ a D ∧
    ∀ z ∈ s,
      (stripConstant A K t₀ a D)⁻¹ ≤ Ω (x z)*derivWithin x s z ∧
      Ω (x z)*derivWithin x s z ≤ stripConstant A K t₀ a D ∧
      0 ≤ (r ∘ x) z ∧ (r ∘ x) z ≤ stripConstant A K t₀ a D ∧
      |derivWithin (r ∘ x) s z|+|derivWithin (φ ∘ x) s z|+
        |derivWithin (fun y => Real.log (Ω (x y)*derivWithin x s y)) s z| ≤
          stripConstant A K t₀ a D := by
  have hA0 : 0 < A := by linarith
  have hK0 : 0 < K := by linarith
  have hpow : 0 < t₀^a := Real.rpow_pos_of_pos ht₀ _
  have hΩpos : ∀ y ∈ t, 0 < Ω y :=
    fun y hy => (div_pos hpow hA0).trans_le (hsize y hy).1
  have hder := bncdH5_derivative_transfer hK hs ht hx hΩ hr hφ hm hΩpos hchart
    (fun y hy => (hsize y hy).2.2.2.2)
  have hM1 : 1 ≤ stripConstant A K t₀ a D := le_max_left _ _
  have hM2 : A*K*t₀^(-a) ≤ stripConstant A K t₀ a D :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : A*K ≤ stripConstant A K t₀ a D :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM4 : 1/2+A ≤ stripConstant A K t₀ a D :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hM5 : K*D+K^2 ≤ stripConstant A K t₀ a D :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨hM1,?_⟩
  intro z hz
  have hsz := hsize _ (hm hz)
  have hcz := hchart z hz
  have hmin : (stripConstant A K t₀ a D)⁻¹ ≤ t₀^a/A*K⁻¹ := by
    calc
      _ ≤ (A*K*t₀^(-a))⁻¹ := (inv_le_inv₀ (zero_lt_one.trans_le hM1) (by positivity)).mpr hM2
      _ = t₀^a/A*K⁻¹ := by
        rw [Real.rpow_neg ht₀.le]
        field_simp
  refine ⟨hmin.trans (mul_le_mul hsz.1 hcz.1 (inv_nonneg.mpr hK0.le)
    (hΩpos _ (hm hz)).le),?_,hsz.2.2.1,hsz.2.2.2.1.trans hM4,
    (hder z hz).trans hM5⟩
  exact (mul_le_mul hsz.2.1 hcz.2.1
    ((inv_pos.mpr hK0).trans_le hcz.1).le hA0.le).trans hM3

end CriticalCollapse.BnChainB
