module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenDefinitions
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section

namespace CriticalCollapse.Cond

open Set GammaCe

/-- Proposition 6.5 (L.2730). Integration of the leading incoming derivative
preserves a uniform bound for the scalar after subtracting its central logarithm. -/
theorem regionIIEpsilonPart2_seamScalarIntegral {u t v ce β A B : ℝ}
    {Q : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hut : u ≤ t) (ht : t < 0) (hu : -1 ≤ u) (hβ : 0 < β) (hA : 0 ≤ A)
    (hRay : MapsTo (fun x : ℝ => (x,v)) (Icc u t) Q)
    (hF : DifferentiableOn ℝ F Q)
    (hDer : ∀ x ∈ Icc u t, abs (partialU Q F (x,v)-ce/|x|) ≤ A*|x|^(β-1))
    (hTop : |F (t,v)+ce*Real.log (-t)| ≤ B) :
    |F (u,v)+ce*Real.log (-u)| ≤ B + A/β := by
  let f := fun x : ℝ => F (x,v)+ce*Real.log (-x)
  let g := fun x : ℝ => -(A/β)*(-x)^β
  have df (x : ℝ) (hx : x ∈ Icc u t) :
      HasDerivWithinAt f (partialU Q F (x,v)-ce/|x|) (Icc u t) x := by
    have hline : HasDerivWithinAt (fun y : ℝ => (y,v)) ((1:ℝ),0) (Icc u t) x :=
      (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ v)
    have hd := (hF _ (hRay hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x hline hRay
    have hx' := hx.2.trans_lt ht
    apply (hd.add ((((hasDerivAt_id x).neg.log (neg_ne_zero.mpr hx'.ne)).const_mul ce).hasDerivWithinAt)).congr_deriv
    change partialU Q F (x,v)+ce*(-1/(-x)) = _
    rw [abs_of_neg hx']
    ring
  have dg (x : ℝ) (hx : x ∈ Icc u t) :
      HasDerivWithinAt g (A*|x|^(β-1)) (Icc u t) x := by
    have hx' := hx.2.trans_lt ht
    have h := (((hasDerivAt_id x).neg.rpow_const (p := β)
      (Or.inl (neg_ne_zero.mpr hx'.ne))).const_mul (-(A/β)))
    apply h.hasDerivWithinAt.congr_deriv
    rw [abs_of_neg hx']
    field_simp [hβ.ne']
    rfl
  have hp := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u t)
    (fun x hx => ((dg x hx).add (df x hx)).continuousWithinAt)
    (fun x hx => ((dg x (interior_subset hx)).add (df x (interior_subset hx))).mono interior_subset)
    (fun x hx => by linarith only [(abs_le.mp (hDer x (interior_subset hx))).1])
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u t)
    (fun x hx => ((dg x hx).sub (df x hx)).continuousWithinAt)
    (fun x hx => ((dg x (interior_subset hx)).sub (df x (interior_subset hx))).mono interior_subset)
    (fun x hx => by linarith only [(abs_le.mp (hDer x (interior_subset hx))).2])
  have hlo : u ∈ Icc u t := ⟨le_rfl,hut⟩
  have hhi : t ∈ Icc u t := ⟨hut,le_rfl⟩
  have hplus := hp hlo hhi hut
  have hminus := hm hlo hhi hut
  change g u + f u ≤ g t + f t at hplus
  change g u - f u ≤ g t - f t at hminus
  have hco := div_nonneg hA hβ.le
  have hgt : g t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hco)
    (Real.rpow_nonneg (neg_nonneg.mpr ht.le) _)
  have hgu : -(A/β) ≤ g u := by
    change -(A/β) ≤ -(A/β)*(-u)^β
    rw [neg_mul,neg_le_neg_iff]
    exact mul_le_of_le_one_right hco
      (Real.rpow_le_one (neg_nonneg.mpr (hut.trans ht.le)) (by linarith) hβ.le)
  change |f t| ≤ B at hTop
  change |f u| ≤ _
  rw [abs_le] at hTop ⊢
  constructor <;> linarith only [hminus,hplus,hgt,hgu,hTop.1,hTop.2]

/-- Proposition 6.5 (L.2723–2730). On the fixed incoming ray a bounded
seam value and the closed-strip derivative bounds give one constant
for the scalar and its first three Bondi derivatives. -/
theorem regionIIEpsilonPart2_incomingSizeFromSeam {u c N C M : ℝ} (hC : 0 ≤ C) :
    ∃ B > 0, ∀ {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {W : ℝ},
      W ≤ 0 → |W| ≤ 1 → 1 ≤ N →
      MapsTo (fun w : ℝ => (u,w)) (Icc W 0) D → DifferentiableOn ℝ φ D →
      |φ (u,W)| ≤ M →
      (∀ z ∈ Icc W 0, |partialV D φ (u,z)| ≤
        C*(|u|^(c^2+1)+|z|^(N-1)*|u|^(-(1/2):ℝ))) →
      (∀ z ∈ Icc W 0,
        |bondiDr1 D r φ (u,z)| ≤ C*(|u|^(-1:ℝ)+|z|^(1/2:ℝ)*|u|^(-20:ℝ)) ∧
        |bondiDr2 D r φ (u,z)| ≤ C*(|u|^(-2:ℝ)+|z|^(1/2:ℝ)*|u|^(-20:ℝ)) ∧
        |bondiDr3 D r φ (u,z)| ≤ C*(|u|^(-3:ℝ)+|z|^(1/2:ℝ)*|u|^(-20:ℝ))) →
      ∀ z ∈ Icc W 0, |φ (u,z)| ≤ B ∧ |bondiDr1 D r φ (u,z)| ≤ B ∧
        |bondiDr2 D r φ (u,z)| ≤ B ∧ |bondiDr3 D r φ (u,z)| ≤ B := by
  let A := C*(|u|^(c^2+1)+|u|^(-(1/2):ℝ))
  let K := C*(|u|^(-1:ℝ)+|u|^(-2:ℝ)+|u|^(-3:ℝ)+|u|^(-20:ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨1+|M|+A+K,by positivity,?_⟩
  intro D r φ W hW hw hN hRay hDiff hSeam hφ hJets
  have width (z : ℝ) (hz : z ∈ Icc W 0) : |z| ≤ 1 := by
    rw [abs_of_nonpos hz.2]
    rw [abs_of_nonpos hW] at hw
    linarith only [hw,hz.1]
  have hPow (z : ℝ) (hz : z ∈ Icc W 0) {a : ℝ} (ha : 0 ≤ a) :
      |z|^a ≤ 1 := Real.rpow_le_one (abs_nonneg _) (width z hz) ha
  have hBound (z : ℝ) (hz : z ∈ Icc W 0) : |partialV D φ (u,z)| ≤ A := by
    apply (hφ z hz).trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact add_le_add_right (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg u) _)
      (hPow z hz (sub_nonneg.mpr hN))) _
  intro z hz
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => trace_hasDerivWithinAt hRay (hDiff _ (hRay hy)))
    (fun y hy => by simpa only [Real.norm_eq_abs] using hBound y hy)
    (convex_Icc W 0) (left_mem_Icc.mpr hW) hz
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz.1)] at hm
  have hd : z-W ≤ 1 := by rw [abs_of_nonpos hW] at hw; linarith only [hz.2,hw]
  have hf : |φ (u,z)| ≤ M+A := by
    have h := abs_sub_le (φ (u,z)) (φ (u,W)) 0
    simp only [sub_zero] at h
    linarith only [h,hm,hSeam,mul_le_of_le_one_right hA hd]
  obtain ⟨h1,h2,h3⟩ := hJets z hz
  have hRem := mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg u) (-20:ℝ))
    (hPow z hz (by norm_num : 0 ≤ (1/2:ℝ)))
  have pos (a : ℝ) := Real.rpow_nonneg (abs_nonneg u) a
  have hKB : K ≤ 1+|M|+A+K := by linarith [abs_nonneg M]
  refine ⟨hf.trans (by linarith only [le_abs_self M,hK]),h1.trans (le_trans ?_ hKB),
    h2.trans (le_trans ?_ hKB),h3.trans (le_trans ?_ hKB)⟩
  all_goals
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [hRem,pos (-1),pos (-2),pos (-3)]

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_incomingSizeFromSeam
#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_seamScalarIntegral
