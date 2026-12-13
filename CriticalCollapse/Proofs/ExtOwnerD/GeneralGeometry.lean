module

public import CriticalCollapse.Proofs.ExtOwnerD.PastNeighbourhood
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.NcAsym.P52PBS3

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P, BS3 step:
A1–A2 and the three source edge comparisons give uniform positive
radius and outgoing expansion and bounded lapse on any b-past set.
Degenerate past rectangles at the outgoing edge require no extra premise. -/
theorem generalized_bootstrap_geometry {k : ℕ} {Λ a b T β δ₁ δ₂ C_H U : ℝ}
    {D G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hT : 0 < T) (hβ : 1 ≤ β) (hCH : 1 ≤ C_H)
    (haU : |a| ≤ U) (hU1 : U ≤ 1)
    (hrel : ∃ O, IsOpen O ∧ D=O ∩ (Icc a b ×ˢ Icc 0 T))
    (hDp : Geom.IsBPast (Icc a b ×ˢ Icc 0 T) D)
    (hGp : Geom.IsBPast (Icc a b ×ˢ Icc 0 T) G) (hGD : G ⊆ D)
    (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hsmall : ∀ x : ℝ, 0 < x → x ≤ U →
      x^δ₁ ≤ (2*C_H)⁻¹ ∧ x^δ₂ ≤ Real.log 2)
    (hB : ∀ u ∈ Icc a b,
      C_H⁻¹*|u| ≤ r (u,0) ∧ C_H⁻¹*|u|^(β+1) ≤ partialV D r (u,0) ∧
      Ω (u,0) ≤ C_H*|u|^(β-1))
    (hboot : ∀ p ∈ G,
      |partialV D r p-partialV D r (p.1,0)| ≤ p.2*|p.1|^(β+1+δ₁) ∧
      |Real.log (Ω p)-Real.log (Ω (p.1,0))| ≤ p.2*|p.1|^δ₂)
    (hGT1 : ∀ p ∈ G, p.2 ≤ 1) :
    ∀ p ∈ G, (2*C_H)⁻¹*|b| ≤ r p ∧
      (2*C_H)⁻¹*|b|^(β+1) ≤ partialV D r p ∧ Ω p ≤ 2*C_H := by
  have hCHp : 0 < C_H := by linarith
  have h2Cp : 0 < 2*C_H := by positivity
  have hx (p : ℝ × ℝ) (hp : p ∈ G) : 0 < |p.1| ∧ |p.1| ≤ U ∧ |p.1| ≤ 1 := by
    have hpK := hGp.1 hp
    have hx0 : p.1 < 0 := hpK.1.2.trans_lt hb
    have ha0 : a < 0 := hab.trans hb
    have hxa : |p.1| ≤ |a| := by rw [abs_of_neg hx0,abs_of_neg ha0]; linarith [hpK.1.1]
    exact ⟨abs_pos.mpr hx0.ne,hxa.trans haU,(hxa.trans haU).trans hU1⟩
  have hRv (p : ℝ × ℝ) (hp : p ∈ G) : (2*C_H)⁻¹*|p.1|^(β+1) ≤ partialV D r p := by
    have hv0 := (hGp.1 hp).2.1
    have hs' := (hsmall |p.1| (hx p hp).1 (hx p hp).2.1).1
    have he : p.2*|p.1|^(β+1+δ₁) ≤ (2*C_H)⁻¹*|p.1|^(β+1) := by
      rw [Real.rpow_add (hx p hp).1]
      have hh := mul_le_mul (hGT1 p hp) hs' (Real.rpow_nonneg (abs_nonneg p.1) δ₁) (by norm_num : (0:ℝ) ≤ 1)
      nlinarith [mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (abs_nonneg p.1) (β+1))]
    have hb' := (hB p.1 (hGp.1 hp).1).2.1
    have hinv : C_H⁻¹ = 2*(2*C_H)⁻¹ := by field_simp
    rw [hinv] at hb'
    linarith [(abs_le.mp ((hboot p hp).1.trans he)).1]
  intro p hp
  have hpK := hGp.1 hp
  obtain ⟨a',T',_,hab',hT',_,hpQ,hQD,_⟩ :=
    exists_past_rectangle_neighbourhood hab hT hrel hDp (hGD hp)
  let Q := Icc a' b ×ˢ Icc 0 T'
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab').prod (uniqueDiffOn_Icc hT')
  have hrd := hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))
  have hsub : Icc 0 p.2 ⊆ Icc 0 T' := Icc_subset_Icc le_rfl hpQ.2.2
  have hvertical (v : ℝ) (hv : v ∈ Icc 0 p.2) : (p.1,v) ∈ G :=
    hGp.2 p hp (p.1,v) ⟨hpK.1,hv.1,hv.2.trans hpK.2.2⟩ ⟨le_rfl,hv.2⟩
  have hd (v : ℝ) (hv : v ∈ Icc 0 p.2) :
      HasDerivWithinAt (fun v => r (p.1,v)) (partialV D r (p.1,v)) (Icc 0 p.2) v := by
    have hpv : (p.1,v) ∈ Q := ⟨hpQ.1,hsub hv⟩
    have hh := (Calc.hasDerivWithinAt_slice_partialV (p := (p.1,v)) hpQ.1
      ((hrd.mono hQD) (p.1,v) hpv)).mono hsub
    rw [Model2.partialV_subset hQD hQ hpv (hrd (p.1,v) (hQD hpv))] at hh
    exact hh
  have hmono : MonotoneOn (fun v => r (p.1,v)) (Icc 0 p.2) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun v => partialV D r (p.1,v)) (convex_Icc 0 p.2)
    · exact fun v hv => (hd v hv).continuousWithinAt
    · intro v hv
      exact (hd v (interior_subset hv)).mono interior_subset
    · intro v hv
      exact (mul_nonneg (inv_nonneg.mpr h2Cp.le) (Real.rpow_nonneg (abs_nonneg p.1) _)).trans
        (hRv (p.1,v) (hvertical v (interior_subset hv)))
  have hrbase := (hB p.1 hpK.1).1
  have hrlo : (2*C_H)⁻¹*|p.1| ≤ r p := by
    have hinv : (2*C_H)⁻¹ ≤ C_H⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hCHp (show C_H ≤ 2*C_H by linarith)
    have hr := hmono ⟨le_rfl,hpK.2.1⟩ ⟨hpK.2.1,le_rfl⟩ hpK.2.1
    exact ((mul_le_mul_of_nonneg_right hinv (abs_nonneg p.1)).trans hrbase).trans hr
  have hΩpos := hs.2.2.2.2.2.1 p (hGD hp)
  have hbaseG : (p.1,0) ∈ G := hvertical 0 ⟨le_rfl,hpK.2.1⟩
  have hΩpos0 := hs.2.2.2.2.2.1 (p.1,0) (hGD hbaseG)
  have hlog : Real.log (Ω p) ≤ Real.log 2+Real.log (Ω (p.1,0)) := by
    have hh := (hboot p hp).2
    have hh' : p.2*|p.1|^δ₂ ≤ Real.log 2 := by
      have hw := (hsmall |p.1| (hx p hp).1 (hx p hp).2.1).2
      exact (mul_le_mul_of_nonneg_right (hGT1 p hp) (Real.rpow_nonneg (abs_nonneg p.1) δ₂)).trans (by simpa using hw)
    linarith [(abs_le.mp (hh.trans hh')).2]
  have hΩ : Ω p ≤ 2*C_H := by
    have he := Real.exp_le_exp.mpr hlog
    simp only [Real.exp_add,Real.exp_log hΩpos,Real.exp_log hΩpos0,
      Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
    have hb' := (hB p.1 hpK.1).2.2
    have hpow : |p.1|^(β-1) ≤ 1 := Real.rpow_le_one (hx p hp).1.le (hx p hp).2.2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hpow hCHp.le]
  have hbx : |b| ≤ |p.1| := by rw [abs_of_neg hb,abs_of_neg (hpK.1.2.trans_lt hb)]; linarith [hpK.1.2]
  exact ⟨(mul_le_mul_of_nonneg_left hbx (inv_nonneg.mpr h2Cp.le)).trans hrlo,
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg b) hbx (by linarith : 0 ≤ β+1))
      (inv_nonneg.mpr h2Cp.le)).trans (hRv p hp),hΩ⟩

end CriticalCollapse.ExtOwnerD
