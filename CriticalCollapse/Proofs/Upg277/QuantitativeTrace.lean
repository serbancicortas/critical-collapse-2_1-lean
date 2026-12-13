module

public import CriticalCollapse.Proofs.Cxt273.WeightedTrace

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b ZClass Cxt273
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), weighted trace conversion (619–622): the two summands of Z control alpha Holder differences
away from the centre, without any top derivative supremum. -/
theorem awayHolder_pair_of_combined {ρ0 α W : ℝ} {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hρ0 : 0 < ρ0) (hW : 0 ≤ W)
    (hρ : ∀ x ∈ S, ρ0 ≤ x.1)
    (hholder : ∀ x ∈ S, ∀ y ∈ S, |f x-f y| ≤ W*zDist x y^(α-1/2))
    (hweighted : ∀ x ∈ S, ∀ y ∈ S, 0 < zDist x y → zDist x y ≤ x.1/2 →
      x.1^(1/2:ℝ)*|f x-f y| ≤ W*zDist x y^α) :
    ∀ x ∈ S, ∀ y ∈ S,
      |f x-f y| ≤ (ρ0^(-(1/2:ℝ))+(ρ0/2)^(-(1/2:ℝ)))*W*zDist x y^α := by
  intro x hx y hy
  have hnear : 0 ≤ ρ0^(-(1/2:ℝ)) := Real.rpow_nonneg hρ0.le _
  have hfar : 0 ≤ (ρ0/2)^(-(1/2:ℝ)) := Real.rpow_nonneg (by positivity) _
  have hpow : 0 ≤ zDist x y^α := Real.rpow_nonneg (zDist_nonneg _ _) _
  by_cases he : x=y
  · rw [he,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (add_nonneg hnear hfar) hW) (Real.rpow_nonneg (zDist_nonneg _ _) _)
  have hd := zDist_pos he
  by_cases hc : zDist x y ≤ x.1/2
  · have hρpow := Real.rpow_le_rpow hρ0.le (hρ x hx) (by norm_num : (0:ℝ) ≤ 1/2)
    have hm : ρ0^(1/2:ℝ)*|f x-f y| ≤ W*zDist x y^α :=
      (mul_le_mul_of_nonneg_right hρpow (abs_nonneg _)).trans (hweighted x hx y hy hd hc)
    have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos hρ0 (1/2:ℝ))).mpr
      (by simpa only [mul_comm] using hm)
    calc |f x-f y| ≤ W*zDist x y^α/ρ0^(1/2:ℝ) := hdiv
      _ = ρ0^(-(1/2:ℝ))*W*zDist x y^α := by
        rw [div_eq_mul_inv,← Real.rpow_neg hρ0.le]; ring
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hfar hW) hpow]
  · have hdist : ρ0/2 ≤ zDist x y := by linarith [hρ x hx,lt_of_not_ge hc]
    have hi := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ρ0/2) hdist
      (by norm_num : -(1/2:ℝ) ≤ 0)
    have heq : zDist x y^(α-1/2) = zDist x y^α*zDist x y^(-(1/2:ℝ)) := by
      rw [← Real.rpow_add hd]
      congr 1
    calc |f x-f y| ≤ W*zDist x y^(α-1/2) := hholder x hx y hy
      _ = W*zDist x y^α*zDist x y^(-(1/2:ℝ)) := by rw [heq]; ring
      _ ≤ W*zDist x y^α*(ρ0/2)^(-(1/2:ℝ)) :=
        mul_le_mul_of_nonneg_left hi (mul_nonneg hW hpow)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hnear hW) hpow]

/-- Graph node C3-UPG(iv), affine trace calculus (619–622): a coordinate-jet pair cap C gives the explicit
within-edge Holder seminorm cap 2^n C. -/
theorem affine_trace_holder_bound {n : ℕ} {a b β C : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ n f D)
    (hγ : ∀ t, HasDerivAt γ v t) (hmap : MapsTo γ (Icc a b) D)
    (hv1 : |v.1| ≤ 1) (hv2 : |v.2| ≤ 1) (hC : 0 ≤ C)
    (hpairs : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ w : Fin n → Fin 2,
      |fieldPartial n D f (γ x) w-fieldPartial n D f (γ y) w| ≤ C*|x-y|^β) :
    holderSemi1 β (Icc a b) (iteratedDerivWithin n (f ∘ γ) (Icc a b)) ≤
      ENNReal.ofReal ((2:ℝ)^n*C) := by
  apply CextO2.holderSemi1_le_of_pair_bound
  intro x hx y hy _
  have hh := Gc226.line_iteratedDerivWithin hD hf hab hγ hmap
  rw [hh n le_rfl x hx,hh n le_rfl y hy]
  have hb := multilinear_apply_bound
    (iteratedFDerivWithin ℝ n f D (γ x)-iteratedFDerivWithin ℝ n f D (γ y)) hv1 hv2
    (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) β)) (hpairs x hx y hy)
  simpa only [sub_apply,mul_assoc] using hb

/-- Graph node C3-UPG(iv), quantitative affine trace (619–622): the source top Holder size controls the within-edge
seminorm linearly with explicit coefficient 2^n. -/
theorem affine_trace_holder_le {n : ℕ} {a b β : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ n f D)
    (hγ : ∀ t, HasDerivAt γ v t) (hmap : MapsTo γ (Icc a b) D)
    (hv1 : |v.1| ≤ 1) (hv2 : |v.2| ≤ 1) (hβ : 0 ≤ β)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, zDist (γ x) (γ y) ≤ |x-y|)
    (hsize : c3xHolderDerivativeSize n β D f < ⊤) :
    holderSemi1 β (Icc a b) (iteratedDerivWithin n (f ∘ γ) (Icc a b)) ≤
      ENNReal.ofReal ((2:ℝ)^n)*c3xHolderDerivativeSize n β D f := by
  let C := (c3xHolderDerivativeSize n β D f).toReal
  apply (affine_trace_holder_bound hab hD hf hγ hmap hv1 hv2
    (show 0 ≤ C from ENNReal.toReal_nonneg) ?_).trans_eq
      (by rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hsize.ne])
  intro x hx y hy w
  have hs : holderSemi β D (fun p => fieldPartial n D f p w) ≤ c3xHolderDerivativeSize n β D f :=
    (CextO2.holderSemi_mono_congr Subset.rfl (fieldPartial_eq_foldr hD hf w) β).trans
      (le_iSup (fun d : Fin n → Bool => holderSemi β D
        ((List.ofFn d).foldr (fun b g => pd D b g) f)) (fun i => decide (w i = 0)))
  exact (abs_sub_le_holderSemi (hs.trans_lt hsize).ne (hmap hx) (hmap hy)).trans
    (mul_le_mul (ENNReal.toReal_mono hsize.ne hs)
      (Real.rpow_le_rpow (zDist_nonneg _ _) (hlip x hx y hy) hβ)
      (Real.rpow_nonneg (zDist_nonneg _ _) _) ENNReal.toReal_nonneg)

/-- Graph node C3-UPG(iv), quantitative weighted affine trace
(619–622): at rho>=rho0 the combined tracked size
bounds the top within-edge alpha seminorm without a high sup cap. -/
theorem affine_trace_weighted_le {n : ℕ} {a b α ρ0 : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ n f D)
    (hγ : ∀ t, HasDerivAt γ v t) (hmap : MapsTo γ (Icc a b) D)
    (hv1 : |v.1| ≤ 1) (hv2 : |v.2| ≤ 1) (hα : 0 ≤ α) (hρ0 : 0 < ρ0)
    (hρ : ∀ x ∈ Icc a b, ρ0 ≤ (γ x).1)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, zDist (γ x) (γ y) ≤ |x-y|)
    (hsize : c3xWeightedDerivativeSize n α D f < ⊤) :
    holderSemi1 α (Icc a b) (iteratedDerivWithin n (f ∘ γ) (Icc a b)) ≤
      ENNReal.ofReal ((2:ℝ)^n*(ρ0^(-(1/2:ℝ))+(ρ0/2)^(-(1/2:ℝ))))*
        c3xWeightedDerivativeSize n α D f := by
  let W := (c3xWeightedDerivativeSize n α D f).toReal
  let C := (ρ0^(-(1/2:ℝ))+(ρ0/2)^(-(1/2:ℝ)))*W
  have hC : 0 ≤ C := by dsimp [C,W]; positivity
  apply (affine_trace_holder_bound hab hD hf hγ hmap hv1 hv2 hC ?_).trans_eq ?_
  · intro x hx y hy w
    let F := fun p => fieldPartial n D f p w
    have hs : zSemi α D F ≤ c3xWeightedDerivativeSize n α D f :=
      (CextO2.zSemi_mono_congr Subset.rfl (fieldPartial_eq_foldr hD hf w) α).trans
        (le_iSup (fun d : Fin n → Bool => zSemi α D
          ((List.ofFn d).foldr (fun b g => pd D b g) f)) (fun i => decide (w i = 0)))
    have hH : holderSemi (α-1/2) D F ≤ c3xWeightedDerivativeSize n α D f := le_self_add.trans hs
    have hW : weightedSemi α D F ≤ c3xWeightedDerivativeSize n α D f := le_add_self.trans hs
    have hSD : γ '' Icc a b ⊆ D := image_subset_iff.mpr hmap
    have hpair := awayHolder_pair_of_combined hρ0 (show 0 ≤ W from ENNReal.toReal_nonneg)
      (S := γ '' Icc a b) (fun _ hp => by rcases hp with ⟨z,hz,rfl⟩; exact hρ z hz)
      (fun _ hx' _ hy' => (abs_sub_le_holderSemi (hH.trans_lt hsize).ne (hSD hx') (hSD hy')).trans
        (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hsize.ne hH) (Real.rpow_nonneg (zDist_nonneg _ _) _)))
      (fun _ hx' _ hy' hz hsmall => (weighted_le_weightedSemi (hW.trans_lt hsize).ne
        (hSD hx') (hSD hy') hz hsmall).trans
        (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hsize.ne hW) (Real.rpow_nonneg (zDist_nonneg _ _) _)))
      (γ x) ⟨x,hx,rfl⟩ (γ y) ⟨y,hy,rfl⟩
    exact hpair.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zDist_nonneg _ _) (hlip x hx y hy) hα) hC)
  · rw [show (2:ℝ)^n*C = ((2:ℝ)^n*(ρ0^(-(1/2:ℝ))+(ρ0/2)^(-(1/2:ℝ))))*W by dsimp [C]; ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hsize.ne]

end CriticalCollapse.Upg277
