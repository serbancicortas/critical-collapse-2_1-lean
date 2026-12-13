module

public import CriticalCollapse.Proofs.Ctx202.OneNorms
public import CriticalCollapse.Proofs.Mt2Fix201.Norms

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 YClass GAb1 Ab3Full
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-MT1: subtraction preserves
Y1 and the exact sum-norm triangle inequality. -/
theorem sourceY1_sub {α ℓ : ℝ} (hℓ : 0 < ℓ) {f K : ℝ → ℝ}
    (hf : MemY1 α ℓ f) (hK : MemY1 α ℓ K) :
    MemY1 α ℓ (f - K) ∧
    sourceY1Norm α ℓ (f - K) ≤ sourceY1Norm α ℓ f + sourceY1Norm α ℓ K := by
  have hU := uniqueDiffOn_Icc hℓ
  have he : ∀ j ≤ 1, ∀ x ∈ Icc 0 ℓ,
      iteratedDerivWithin j (f - K) (Icc 0 ℓ) x =
        iteratedDerivWithin j f (Icc 0 ℓ) x - iteratedDerivWithin j K (Icc 0 ℓ) x := by
    intro j hj x hx
    exact iteratedDerivWithin_sub hx hU
      ((hf.1.of_le (by exact_mod_cast hj)) x hx)
      ((hK.1.of_le (by exact_mod_cast hj)) x hx)
  have hcn (j : ℕ) (hj : j ≤ 1) :
      YClass.supNorm ℓ (iteratedDerivWithin j (f-K) (Icc 0 ℓ)) ≤
        YClass.supNorm ℓ (iteratedDerivWithin j f (Icc 0 ℓ)) +
          YClass.supNorm ℓ (iteratedDerivWithin j K (Icc 0 ℓ)) := by
    apply Real.sSup_le _ (add_nonneg YClass.supNorm_nonneg YClass.supNorm_nonneg)
    rintro z ⟨x,hx,rfl⟩
    dsimp only
    rw [he j hj x hx]
    exact (abs_sub _ _).trans (add_le_add
      (abs_le_supNorm (j := j) hf.1 hj hx) (abs_le_supNorm (j := j) hK.1 hj hx))
  have hs : ∀ r ∈ wSet 1 α ℓ (f - K), r ≤ y1Semi α ℓ f + y1Semi α ℓ K := by
    rintro r ⟨x, y, hx, hxl, hy, hyl, hd, hd2, rfl⟩
    have hxI : x ∈ Icc 0 ℓ := ⟨hx.le, hxl⟩
    have hyI : y ∈ Icc 0 ℓ := ⟨hy, hyl⟩
    have hfx := le_wSemi hf.2 hx hxl hy hyl hd hd2
    have hKx := le_wSemi hK.2 hx hxl hy hyl hd hd2
    have hp : 0 < |x - y| ^ α := Real.rpow_pos_of_pos hd α
    rw [he 1 le_rfl x hxI, he 1 le_rfl y hyI]
    have hab : |(iteratedDerivWithin 1 f (Icc 0 ℓ) x - iteratedDerivWithin 1 K (Icc 0 ℓ) x) -
        (iteratedDerivWithin 1 f (Icc 0 ℓ) y - iteratedDerivWithin 1 K (Icc 0 ℓ) y)| ≤
        |iteratedDerivWithin 1 f (Icc 0 ℓ) x - iteratedDerivWithin 1 f (Icc 0 ℓ) y| +
        |iteratedDerivWithin 1 K (Icc 0 ℓ) x - iteratedDerivWithin 1 K (Icc 0 ℓ) y| := by
      have hh := abs_sub (iteratedDerivWithin 1 f (Icc 0 ℓ) x - iteratedDerivWithin 1 f (Icc 0 ℓ) y)
        (iteratedDerivWithin 1 K (Icc 0 ℓ) x - iteratedDerivWithin 1 K (Icc 0 ℓ) y)
      convert hh using 1
      congr 1
      ring
    calc
      _ ≤ x ^ (1 / 2 : ℝ) *
          (|iteratedDerivWithin 1 f (Icc 0 ℓ) x - iteratedDerivWithin 1 f (Icc 0 ℓ) y| +
          |iteratedDerivWithin 1 K (Icc 0 ℓ) x - iteratedDerivWithin 1 K (Icc 0 ℓ) y|) / |x - y| ^ α := by
        gcongr
      _ = x ^ (1 / 2 : ℝ) *
          |iteratedDerivWithin 1 f (Icc 0 ℓ) x - iteratedDerivWithin 1 f (Icc 0 ℓ) y| / |x - y| ^ α +
          x ^ (1 / 2 : ℝ) *
          |iteratedDerivWithin 1 K (Icc 0 ℓ) x - iteratedDerivWithin 1 K (Icc 0 ℓ) y| / |x - y| ^ α := by ring
      _ ≤ _ := add_le_add ((div_le_iff₀ hp).2 hfx) ((div_le_iff₀ hp).2 hKx)
  have hsemi : y1Semi α ℓ (f - K) ≤ y1Semi α ℓ f + y1Semi α ℓ K :=
    Real.sSup_le hs (add_nonneg wSemi_nonneg wSemi_nonneg)
  refine ⟨⟨hf.1.sub hK.1, ⟨_, hs⟩⟩,?_⟩
  have h0 := hcn 0 (by norm_num)
  have h1 := hcn 1 le_rfl
  simp only [iteratedDerivWithin_zero,iteratedDerivWithin_one] at h0 h1
  unfold sourceY1Norm sourceC1Norm
  linarith



/-- Graph node CTX-MT1: the one-dimensional
sup norm depends only on values on its source interval. -/
theorem one_sup_congr {ℓ : ℝ} {f g : ℝ → ℝ} (he : EqOn f g (Icc 0 ℓ)) :
    YClass.supNorm ℓ f = YClass.supNorm ℓ g := by
  unfold YClass.supNorm
  congr 1
  ext z
  constructor <;> rintro ⟨x,hx,rfl⟩
  · exact ⟨x,hx,by dsimp only; rw [he hx]⟩
  · exact ⟨x,hx,by dsimp only; rw [he hx]⟩

/-- Graph node CTX-MT1: the ordinary Holder
norm depends only on values on the interval. -/
theorem one_holder_congr {β ℓ : ℝ} {f g : ℝ → ℝ} (he : EqOn f g (Icc 0 ℓ)) :
    YClass.holderSemi β ℓ f = YClass.holderSemi β ℓ g := by
  unfold YClass.holderSemi
  congr 1
  ext z
  constructor <;> rintro ⟨x,hx,y,hy,hxy,rfl⟩
  · exact ⟨x,hx,y,hy,hxy,by rw [he hx,he hy]⟩
  · exact ⟨x,hx,y,hy,hxy,by rw [he hx,he hy]⟩

/-- Graph node CTX-MT1: equality on the
interval preserves the source C1,beta sum norm. -/
theorem source_holder_congr {β ℓ : ℝ} {f g : ℝ → ℝ} (he : EqOn f g (Icc 0 ℓ)) :
    sourceC1HolderNorm β ℓ f = sourceC1HolderNorm β ℓ g := by
  have hd : EqOn (derivWithin f (Icc 0 ℓ)) (derivWithin g (Icc 0 ℓ)) (Icc 0 ℓ) := by
    intro x hx
    exact derivWithin_congr he (he hx)
  unfold sourceC1HolderNorm sourceC1Norm
  rw [one_sup_congr he,one_sup_congr hd,one_holder_congr hd]

/-- Graph node CTX-MT1: translation to vertex
zero bounds the landed extended Holder seminorm by the source C1,beta norm.
The Holder finiteness is supplied by Abel inversion in the application. -/
theorem shifted_holder_le {α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hH : BddAbove (holderSet (α-1/2) δ
      (derivWithin (fun x => F (t₀+x)) (Icc 0 δ)))) :
    holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 1 F (Icc t₀ (t₀+δ))) ≤
      ENNReal.ofReal (sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x))) := by
  apply iSup_le
  intro x
  apply iSup_le
  intro hx
  apply iSup_le
  intro y
  apply iSup_le
  intro hy
  apply iSup_le
  intro hxy
  have hx' : x-t₀ ∈ Icc (0:ℝ) δ := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy' : y-t₀ ∈ Icc (0:ℝ) δ := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hd (z : ℝ) : derivWithin (fun x => F (t₀+x)) (Icc 0 δ) z =
      iteratedDerivWithin 1 F (Icc t₀ (t₀+δ)) (t₀+z) := by
    simpa only [iteratedDerivWithin_one] using congrFun (Mt2Fix201.shifted_derivative 1 t₀ δ F) z
  have hh := le_csSup hH ⟨x-t₀,hx',y-t₀,hy',by simpa using hxy,rfl⟩
  rw [hd,hd,show t₀+(x-t₀)=x by ring,show t₀+(y-t₀)=y by ring,
    sub_sub_sub_cancel_right] at hh
  apply ENNReal.ofReal_le_ofReal
  exact hh.trans (by
    unfold sourceC1HolderNorm sourceC1Norm YClass.holderSemi
    linarith [YClass.supNorm_nonneg (ℓ := δ) (F := fun x => F (t₀+x)),
      YClass.supNorm_nonneg (ℓ := δ) (F := derivWithin (fun x => F (t₀+x)) (Icc 0 δ))])

end CriticalCollapse.Ctx202
