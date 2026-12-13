module

public import CriticalCollapse.Proofs.LocRi191.Triangle

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set MeasureTheory DoubleNull CentreExt

/-- Graph node RIA-IE: the closed centre triangle is
compact, including for the negative endpoints used in Region I. -/
theorem riaIe_triangle_compact (u v : ℝ) : IsCompact (centreTriangle u v) := by
  have hc : IsClosed (centreTriangle u v) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc (by
    intro p hp
    exact ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, hp.1.trans hp.2.1, hp.2.2⟩)

/-- Graph node RIA-IE: a C¹ function vanishing on
Gamma factors as (v-u) times a continuous function. This proves the removable
quotient statement using only within-domain derivatives on the source domain. -/
theorem riaIe_factor_first {D : Set (ℝ × ℝ)} {u v : ℝ} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (hsub : centreTriangle u v ⊆ D) (hz : ∀ t ∈ Icc u v, f (t,t) = 0) :
    ∃ H : ℝ × ℝ → ℝ, Continuous H ∧
      (∀ p ∈ centreTriangle u v, f p = (p.2-p.1)*H p) ∧
      (∀ t ∈ Icc u v, H (t,t) = partialV D f (t,t)) := by
  let T := centreTriangle u v
  have hT := riaIe_triangle_compact u v
  have hvc := (contDiffOn_partialV (n := 0) hf hD).continuousOn.mono hsub
  let F : C(T,ℝ) := ⟨fun p => partialV D f p, hvc.domRestrict⟩
  obtain ⟨G,hG⟩ := F.exists_restrict_eq hT.isClosed
  have hGe : ∀ p ∈ T, G p = partialV D f p := by
    intro p hp
    exact congrArg (fun F : C(T,ℝ) => F ⟨p,hp⟩) hG
  let H : ℝ × ℝ → ℝ := fun p => ∫ t in 0..1, G (p.1,p.1+(p.2-p.1)*t)
  have hH : Continuous H := by
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ => G (q.1.1,q.1.1+(q.1.2-q.1.1)*q.2)) := by
      fun_prop
    have hi := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun p : ℝ × ℝ => fun t : ℝ => G (p.1,p.1+(p.2-p.1)*t))
      (s := Icc (0 : ℝ) 1) hc isCompact_Icc
    simpa only [H, intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
      integral_Icc_eq_integral_Ioc] using hi
  refine ⟨H,hH,?_,?_⟩
  · intro p hp
    have hi := intervalIntegral.smul_integral_comp_add_mul (f := fun y => G (p.1,y))
      (a := (0:ℝ)) (b := (1:ℝ)) (p.2-p.1) p.1
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at hi
    change (p.2-p.1)*H p = (∫ t in p.1..p.2, G (p.1,t)) at hi
    rw [hi]
    have hm : MapsTo (fun t => (p.1,t)) (Icc p.1 p.2) D :=
      fun t ht => hsub ⟨hp.1,ht.1,ht.2.trans hp.2.2⟩
    have he : (∫ t in p.1..p.2, G (p.1,t)) =
        ∫ t in p.1..p.2, partialV D f (p.1,t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hp.2.1] at ht
      exact hGe _ ⟨hp.1,ht.1,ht.2.trans hp.2.2⟩
    rw [he, Gt18p.integral_partialV hp.2.1 hD hf hm,
      hz p.1 ⟨hp.1,hp.2.1.trans hp.2.2⟩,sub_zero]
  · intro t ht
    simp [H, hGe (t,t) ⟨ht.1,le_rfl,ht.2⟩]

/-- Graph node RIA-IE: a C² function whose value
and outgoing derivative vanish on Gamma factors as (v-u)² times a continuous
function. This is the bounded-quotient step for r-tilde/(r*r_G). -/
theorem riaIe_factor_second {D : Set (ℝ × ℝ)} {u v : ℝ} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : centreTriangle u v ⊆ D)
    (hz : ∀ t ∈ Icc u v, f (t,t) = 0 ∧ partialV D f (t,t) = 0) :
    ∃ H : ℝ × ℝ → ℝ, Continuous H ∧
      ∀ p ∈ centreTriangle u v, f p = (p.2-p.1)^2*H p := by
  obtain ⟨B,hB,hBeq,-⟩ := riaIe_factor_first hD
    (contDiffOn_partialV (n := 1) hf hD) hsub (fun t ht => (hz t ht).2)
  let H : ℝ × ℝ → ℝ := fun p => ∫ t in 0..1, t*B (p.1,p.1+(p.2-p.1)*t)
  have hH : Continuous H := by
    have hc : Continuous (fun q : (ℝ × ℝ) × ℝ => q.2*B (q.1.1,q.1.1+(q.1.2-q.1.1)*q.2)) := by
      fun_prop
    have hi := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun p : ℝ × ℝ => fun t : ℝ => t*B (p.1,p.1+(p.2-p.1)*t))
      (s := Icc (0 : ℝ) 1) hc isCompact_Icc
    simpa only [H, intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
      integral_Icc_eq_integral_Ioc] using hi
  refine ⟨H,hH,?_⟩
  intro p hp
  have hm : MapsTo (fun t => (p.1,t)) (Icc p.1 p.2) D :=
    fun t ht => hsub ⟨hp.1,ht.1,ht.2.trans hp.2.2⟩
  have hi := intervalIntegral.smul_integral_comp_add_mul
    (f := fun y => partialV D f (p.1,y)) (a := (0:ℝ)) (b := (1:ℝ)) (p.2-p.1) p.1
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel,smul_eq_mul] at hi
  have he : (∫ t in 0..1, partialV D f (p.1,p.1+(p.2-p.1)*t)) =
      (p.2-p.1)*H p := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at ht
    have hgap : 0 ≤ p.2-p.1 := sub_nonneg.mpr hp.2.1
    have hq : (p.1,p.1+(p.2-p.1)*t) ∈ centreTriangle u v :=
      ⟨hp.1,by nlinarith [ht.1], by nlinarith [ht.2,hp.2.2]⟩
    dsimp only
    rw [hBeq _ hq]
    dsimp only
    ring
  rw [he, Gt18p.integral_partialV hp.2.1 hD (hf.of_le (by norm_num)) hm,
    (hz p.1 ⟨hp.1,hp.2.1.trans hp.2.2⟩).1,sub_zero] at hi
  nlinarith [hi]

/-- Graph node RIA-IE: a regular positive radius on
a compact centre triangle is uniformly comparable to v-u from below. -/
theorem riaIe_radius_lower {D : Set (ℝ × ℝ)} {u v : ℝ} (huv : u ≤ v)
    {r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 1 r D)
    (hsub : centreTriangle u v ⊆ D)
    (hz : ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2)
    (hpos : ∀ p ∈ centreTriangle u v, p.1 < p.2 → 0 < r p) :
    ∃ κ > 0, ∀ p ∈ centreTriangle u v, κ*(p.2-p.1) ≤ r p := by
  obtain ⟨R,hR,hReq,hRc⟩ := riaIe_factor_first hD hr hsub (fun t ht => (hz t ht).1)
  have hRp : ∀ p ∈ centreTriangle u v, 0 < R p := by
    intro p hp
    by_cases he : p.1 = p.2
    · have hp' : p = (p.1,p.1) := Prod.ext rfl he.symm
      rw [hp',hRc p.1 ⟨hp.1,hp.2.1.trans hp.2.2⟩,
        (hz p.1 ⟨hp.1,hp.2.1.trans hp.2.2⟩).2]
      norm_num
    · have hgap : 0 < p.2-p.1 := sub_pos.mpr (lt_of_le_of_ne hp.2.1 he)
      have hrad := hpos p hp (lt_of_le_of_ne hp.2.1 he)
      rw [hReq p hp] at hrad
      exact (mul_pos_iff.mp hrad).resolve_right (by intro h; linarith [h.1]) |>.2
  obtain ⟨p₀,hp₀,hmin⟩ := (riaIe_triangle_compact u v).exists_isMinOn
    ⟨(u,u),le_rfl,le_rfl,huv⟩ hR.continuousOn
  refine ⟨R p₀,hRp p₀ hp₀,fun p hp => ?_⟩
  rw [hReq p hp]
  calc
    R p₀ * (p.2-p.1) = (p.2-p.1) * R p₀ := mul_comm _ _
    _ ≤ (p.2-p.1) * R p := mul_le_mul_of_nonneg_left (hmin hp) (sub_nonneg.mpr hp.2.1)

end CriticalCollapse.LocRi191
