module

public import CriticalCollapse.Proofs.Gt18Fix.ComponentBounds

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p#source-L2-gronwall-closure:
a continuous nonnegative density with zero integral vanishes at both endpoints
and throughout a nondegenerate interval. -/
lemma interval_density_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hi : (∫ x in a..b, f x) = 0) : ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  apply le_antisymm _ (hpos x hx)
  by_contra hn
  have hlt := intervalIntegral.integral_pos hab hf
    (fun y hy => hpos y (Ioc_subset_Icc_self hy)) ⟨x, hx, lt_of_not_ge hn⟩
  rw [hi] at hlt
  exact lt_irrefl _ hlt

/-- Graph node GT-18p#source-L2-gronwall-closure:
a continuous nonnegative centre-vanishing density with zero triangular bulk
integral vanishes pointwise on the entire closed triangle. -/
lemma triangle_density_zero {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (CentreExt.centreTriangle 0 a))
    (hpos : ∀ p ∈ CentreExt.centreTriangle 0 a, 0 ≤ f p)
    (hdiag : ∀ t ∈ Icc 0 a, f (t, t) = 0)
    (hi : (∫ u in 0..a, ∫ v in u..a, f (u, v)) = 0) :
    EqOn f (fun _ => 0) (CentreExt.centreTriangle 0 a) := by
  have hrowc : ContinuousOn (fun u => ∫ v in u..a, f (u, v)) (Icc 0 a) :=
    (continuousOn_outgoingIntegral hf).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu => ⟨hu.1, hu.2, le_rfl⟩)
  have hrowp : ∀ u ∈ Icc 0 a, 0 ≤ ∫ v in u..a, f (u, v) := fun u hu =>
    intervalIntegral.integral_nonneg hu.2 (fun v hv => hpos (u, v) ⟨hu.1, hv.1, hv.2⟩)
  have hrow := interval_density_zero ha hrowc hrowp hi
  intro p hp
  by_cases he : p.1 = a
  · have hv : p.2 = a := by linarith [hp.2.1, hp.2.2]
    have ep : p = (a, a) := Prod.ext he hv
    rw [ep]
    exact hdiag a ⟨ha.le, le_rfl⟩
  have hpa : p.1 < a := lt_of_le_of_ne (hp.2.1.trans hp.2.2) he
  have hm : MapsTo (fun v => (p.1, v)) (Icc p.1 a) (CentreExt.centreTriangle 0 a) :=
    fun v hv => ⟨hp.1, hv.1, hv.2⟩
  exact interval_density_zero hpa (hf.comp (continuous_const.prodMk continuous_id).continuousOn hm)
    (fun v hv => hpos (p.1, v) (hm hv)) (hrow p.1 ⟨hp.1, hpa.le⟩) p.2 ⟨hp.2.1, hp.2.2⟩

/-- Graph node GT-18p#source-L2-gronwall-closure:
zero scalar bulk energy forces both scalar first derivatives off Γ to vanish,
and equal cone data then give zero scalar difference everywhere, including Γ. -/
theorem gt18p_scalar_zero_of_bulk_zero {Λ d a : ℝ} (ha : 0 < a) (had : a ≤ d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂)
    (hB : scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) a a = 0) :
    (∀ p ∈ CentreExt.centreTriangle 0 a, p.1 < p.2 →
      partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p = 0 ∧
      partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p = 0) ∧
    EqOn (delta φ₁ φ₂) (fun _ => 0) (CentreExt.centreTriangle 0 a) := by
  let D := CentreExt.centreTriangle 0 d
  let ψ := delta φ₁ φ₂
  let e := fun p => r₁ p * (partialU D ψ p ^ 2 + partialV D ψ p ^ 2)
  have hsub : CentreExt.centreTriangle 0 a ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hψ : ContDiffOn ℝ 2 ψ D := H.left.2.2.2.2.1.sub H.right.2.2.2.2.1
  have huc := (contDiffOn_partialU (n := 1) hψ H.left.2.1).continuousOn
  have hvc := (contDiffOn_partialV (n := 1) hψ H.left.2.1).continuousOn
  have hEc : ContinuousOn e D := H.left.2.2.2.1.continuousOn.mul ((huc.pow 2).add (hvc.pow 2))
  have he0 : EqOn e (fun _ => 0) (CentreExt.centreTriangle 0 a) :=
    triangle_density_zero ha (hEc.mono hsub)
      (fun p hp => mul_nonneg (H.regular_left.radiusNonneg p (hsub hp))
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (fun t ht => by dsimp [e]; rw [H.regular_left.radiusZero t ⟨ht.1, le_rfl, ht.2.trans had⟩]; ring) hB
  have hder : ∀ p ∈ CentreExt.centreTriangle 0 a, p.1 < p.2 →
      partialU D ψ p = 0 ∧ partialV D ψ p = 0 := by
    intro p hp hlt
    have hr := H.radius_left_positive p (hsub hp) hlt
    have hh := he0 hp
    have hs : partialU D ψ p ^ 2 + partialV D ψ p ^ 2 = 0 :=
      (mul_eq_zero.1 hh).resolve_left hr.ne'
    constructor <;> nlinarith only [hs, sq_nonneg (partialU D ψ p), sq_nonneg (partialV D ψ p)]
  refine ⟨hder, ?_⟩
  intro p hp
  have hm : MapsTo (fun x => (x, p.2)) (Icc 0 p.1) D :=
    fun x hx => ⟨hx.1, hx.2.trans hp.2.1, hp.2.2.trans had⟩
  have hi := integral_partialU hp.1 H.left.2.1 (hψ.of_le (by norm_num)) hm
  have hzcone : ψ (0, p.2) = 0 := sub_eq_zero.2 (H.same_scalar p.2 ⟨hp.1.trans hp.2.1, hp.2.2.trans had⟩)
  rw [hzcone, sub_zero] at hi
  have hzint : (∫ x in 0..p.1, partialU D ψ (x, p.2)) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [volume.ae_ne p.2] with x hne
    intro hx
    rw [uIoc_of_le hp.1] at hx
    have hxQ : (x, p.2) ∈ CentreExt.centreTriangle 0 a := ⟨hx.1.le, hx.2.trans hp.2.1, hp.2.2⟩
    exact (hder (x, p.2) hxQ (lt_of_le_of_ne (hx.2.trans hp.2.1) hne)).1
  rw [hzint] at hi
  exact hi.symm

end CriticalCollapse.Gt18Fix.Analysis
