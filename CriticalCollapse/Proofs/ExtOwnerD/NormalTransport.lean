module

public import CriticalCollapse.Proofs.MiscBGA.Quotients

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set MeasureTheory

/-- Graph node P52P-N, analytic top-order step: the square-root radius integrating factor propagates an O(V)
terminal value and an O(V) source on a compact rectangle. No transverse
derivative of the highest field is assumed. Extracting the actual commuted
residual from F1/F2 remains a separate node obligation. -/
theorem p52pN_topTransport_bound
    {a b T r₀ R₀ M L : ℝ} {r rU g gU F : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hr₀ : 0 < r₀) (hM : 0 ≤ M) (_hL : 0 ≤ L)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, r₀ ≤ r p ∧ r p ≤ R₀)
    (hru : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      HasDerivWithinAt (fun s => r (s,V)) (rU (u,V)) (Icc a b) u)
    (hgu : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      HasDerivWithinAt (fun s => g (s,V)) (gU (u,V)) (Icc a b) u)
    (heq : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 2*gU p+rU p/r p*g p=F p)
    (hF : ∀ p ∈ Icc a b ×ˢ Icc 0 T, |F p| ≤ M*p.2)
    (hedge : ∀ V ∈ Icc 0 T, |g (b,V)| ≤ L*V) :
    ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      |g p| ≤ (Real.sqrt R₀/Real.sqrt r₀)*(L+(b-a)*M/2)*p.2 := by
  intro p hp
  have hrp := (hr p hp).1
  have hrpos : ∀ q ∈ Icc a b ×ˢ Icc 0 T, 0 < r q :=
    fun q hq => hr₀.trans_le (hr q hq).1
  have hR₀ : 0 < R₀ := (hrpos p hp).trans_le (hr p hp).2
  have hs₀ : 0 < Real.sqrt r₀ := Real.sqrt_pos.mpr hr₀
  have hsR : 0 < Real.sqrt R₀ := Real.sqrt_pos.mpr hR₀
  have hVp : 0 ≤ p.2 := hp.2.1
  have hprod : ∀ u ∈ Icc p.1 b,
      HasDerivWithinAt (fun s => Real.sqrt (r (s,p.2))*g (s,p.2))
        (Real.sqrt (r (u,p.2))*F (u,p.2)/2) (Icc p.1 b) u := by
    intro u hu
    have hau : u ∈ Icc a b := ⟨hp.1.1.trans hu.1,hu.2⟩
    have hrup := hrpos (u,p.2) ⟨hau,hp.2⟩
    have hsu : 0 < Real.sqrt (r (u,p.2)) := Real.sqrt_pos.mpr hrup
    have hd := ((hru u hau p.2 hp.2).sqrt hrup.ne').mul (hgu u hau p.2 hp.2)
    have hd' : HasDerivWithinAt (fun s => Real.sqrt (r (s,p.2))*g (s,p.2))
        (Real.sqrt (r (u,p.2))*F (u,p.2)/2) (Icc a b) u := by
      convert hd using 1
      have he := heq (u,p.2) ⟨hau,hp.2⟩
      have hsq := Real.sq_sqrt hrup.le
      field_simp [hrup.ne'] at he
      field_simp [hsu.ne']
      rw [hsq]
      nlinarith [he]
    exact hd'.mono (Icc_subset_Icc hp.1.1 le_rfl)
  have hder : ∀ u ∈ Icc p.1 b,
      ‖Real.sqrt (r (u,p.2))*F (u,p.2)/2‖ ≤ Real.sqrt R₀*M*p.2/2 := by
    intro u hu
    have hq : (u,p.2) ∈ Icc a b ×ˢ Icc 0 T := ⟨⟨hp.1.1.trans hu.1,hu.2⟩,hp.2⟩
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    norm_num only [abs_of_pos (show (0:ℝ)<2 by norm_num)]
    have hsqrt : Real.sqrt (r (u,p.2)) ≤ Real.sqrt R₀ := Real.sqrt_le_sqrt (hr _ hq).2
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul hsqrt (hF _ hq) (abs_nonneg _) (Real.sqrt_nonneg _)) (show (0:ℝ) ≤ 2 by norm_num)
    exact hh.trans_eq (by ring)
  have hdif := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hprod hder
    (convex_Icc p.1 b) (show p.1 ∈ Icc p.1 b from ⟨le_rfl,hp.1.2⟩)
    (show b ∈ Icc p.1 b from ⟨hp.1.2,le_rfl⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp.1.2)] at hdif
  have hterm : |Real.sqrt (r (b,p.2))*g (b,p.2)| ≤ Real.sqrt R₀*L*p.2 := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hb : (b,p.2) ∈ Icc a b ×ˢ Icc 0 T := ⟨⟨hab,le_rfl⟩,hp.2⟩
    exact (mul_le_mul (Real.sqrt_le_sqrt (hr _ hb).2) (hedge p.2 hp.2)
      (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have htri := abs_add_le
    (Real.sqrt (r p)*g p-Real.sqrt (r (b,p.2))*g (b,p.2))
    (Real.sqrt (r (b,p.2))*g (b,p.2))
  rw [sub_add_cancel,abs_sub_comm] at htri
  have hlen : b-p.1 ≤ b-a := by linarith [hp.1.1]
  have hdif' := hdif.trans (mul_le_mul_of_nonneg_left hlen
    (by positivity : 0 ≤ Real.sqrt R₀*M*p.2/2))
  have hbound : Real.sqrt r₀*|g p| ≤ Real.sqrt R₀*(L+(b-a)*M/2)*p.2 := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at htri
    have hlo : Real.sqrt r₀*|g p| ≤ Real.sqrt (r p)*|g p| :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrp) (abs_nonneg _)
    nlinarith
  have hfinal : |g p| ≤ (Real.sqrt R₀*(L+(b-a)*M/2)*p.2)/Real.sqrt r₀ :=
    (le_div_iff₀ hs₀).mpr (by nlinarith [hbound])
  exact hfinal.trans_eq (by ring)

end CriticalCollapse.ExtOwnerD
