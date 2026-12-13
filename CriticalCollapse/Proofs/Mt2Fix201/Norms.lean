module

public import CriticalCollapse.Proofs.Znorm195.AssemblyMT2
public import CriticalCollapse.Proofs.FlAb.Main

@[expose] public section
namespace CriticalCollapse.Mt2Fix201
open Set ZClass ReadyD179 Flat Abel GtCt14 YClass
open scoped ENNReal Pointwise

/-- Graph node CTX-MT2: subtraction preserves the
actual cone class, and its Y norm is subadditive. -/
theorem y_sub_input {α ℓ : ℝ} (hℓ : 0 < ℓ) {f K : ℝ → ℝ}
    (hf : MemY α ℓ f) (hK : MemY α ℓ K) :
    MemY α ℓ (f - K) ∧
    yNorm α ℓ (f - K) ≤ yNorm α ℓ f + yNorm α ℓ K := by
  have hU := uniqueDiffOn_Icc hℓ
  have he : ∀ j ≤ 2, ∀ x ∈ Icc 0 ℓ,
      iteratedDerivWithin j (f - K) (Icc 0 ℓ) x =
        iteratedDerivWithin j f (Icc 0 ℓ) x - iteratedDerivWithin j K (Icc 0 ℓ) x := by
    intro j hj x hx
    exact iteratedDerivWithin_sub hx hU
      ((hf.1.of_le (by exact_mod_cast hj)) x hx)
      ((hK.1.of_le (by exact_mod_cast hj)) x hx)
  have hcn : ckNorm 2 ℓ (f - K) ≤ ckNorm 2 ℓ f + ckNorm 2 ℓ K := by
    apply ckNorm_le (add_nonneg ckNorm_nonneg ckNorm_nonneg)
    intro j hj x hx
    rw [he j hj x hx]
    exact (abs_sub _ _).trans (add_le_add (abs_le_ckNorm hf.1 hj hx) (abs_le_ckNorm hK.1 hj hx))
  have hs : ∀ r ∈ wSet 2 α ℓ (f - K), r ≤ ySemi α ℓ f + ySemi α ℓ K := by
    rintro r ⟨x, y, hx, hxl, hy, hyl, hd, hd2, rfl⟩
    have hxI : x ∈ Icc 0 ℓ := ⟨hx.le, hxl⟩
    have hyI : y ∈ Icc 0 ℓ := ⟨hy, hyl⟩
    have hfx := le_wSemi hf.2 hx hxl hy hyl hd hd2
    have hKx := le_wSemi hK.2 hx hxl hy hyl hd hd2
    have hp : 0 < |x - y| ^ α := Real.rpow_pos_of_pos hd α
    rw [he 2 le_rfl x hxI, he 2 le_rfl y hyI]
    have hab : |(iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 K (Icc 0 ℓ) x) -
        (iteratedDerivWithin 2 f (Icc 0 ℓ) y - iteratedDerivWithin 2 K (Icc 0 ℓ) y)| ≤
        |iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) y| +
        |iteratedDerivWithin 2 K (Icc 0 ℓ) x - iteratedDerivWithin 2 K (Icc 0 ℓ) y| := by
      have hh := abs_sub (iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) y)
        (iteratedDerivWithin 2 K (Icc 0 ℓ) x - iteratedDerivWithin 2 K (Icc 0 ℓ) y)
      convert hh using 1
      congr 1
      ring
    calc
      _ ≤ x ^ (1 / 2 : ℝ) *
          (|iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) y| +
          |iteratedDerivWithin 2 K (Icc 0 ℓ) x - iteratedDerivWithin 2 K (Icc 0 ℓ) y|) / |x - y| ^ α := by
        gcongr
      _ = x ^ (1 / 2 : ℝ) *
          |iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) y| / |x - y| ^ α +
          x ^ (1 / 2 : ℝ) *
          |iteratedDerivWithin 2 K (Icc 0 ℓ) x - iteratedDerivWithin 2 K (Icc 0 ℓ) y| / |x - y| ^ α := by ring
      _ ≤ _ := add_le_add ((div_le_iff₀ hp).2 hfx) ((div_le_iff₀ hp).2 hKx)
  have hsemi : ySemi α ℓ (f - K) ≤ ySemi α ℓ f + ySemi α ℓ K :=
    Real.sSup_le hs (add_nonneg wSemi_nonneg wSemi_nonneg)
  exact ⟨⟨hf.1.sub hK.1, ⟨_, hs⟩⟩, by unfold yNorm; linarith⟩

/-- Graph node CTX-MT2 (457): translation
of the centre interval preserves every within-domain derivative. -/
theorem shifted_derivative (n : ℕ) (t₀ δ : ℝ) (F : ℝ → ℝ) :
    iteratedDerivWithin n (fun x => F (t₀+x)) (Icc 0 δ) =
      fun x => iteratedDerivWithin n F (Icc t₀ (t₀+δ)) (t₀+x) := by
  have hset : t₀ +ᵥ Icc (0:ℝ) δ = Icc t₀ (t₀+δ) := by
    change (fun x : ℝ => t₀+x) '' Icc 0 δ = _
    rw [image_const_add_Icc,add_zero]
  rw [iteratedDerivWithin_comp_const_add,hset]

/-- Graph node CTX-MT2: compare the existing data
C2 norm with the translated interval norm, using only equality on the domain. -/
theorem data_c2_le {t₀ δ : ℝ} {F G : ℝ → ℝ}
    (hG : ContDiffOn ℝ 2 G (Icc 0 δ))
    (he : EqOn (fun x => F (t₀+x)) G (Icc 0 δ)) :
    fC2Norm t₀ δ F ≤ ckNorm 2 δ G := by
  have hd (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 δ) :
      iteratedDerivWithin j F (Icc t₀ (t₀+δ)) (t₀+x) =
        iteratedDerivWithin j G (Icc 0 δ) x := by
    rw [← congrFun (shifted_derivative j t₀ δ F) x]
    exact iteratedDerivWithin_congr he hx
  have hh : flatIntervalCmNorm t₀ δ 2 F ≤ ENNReal.ofReal (ckNorm 2 δ G) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro x
    apply iSup_le
    intro hx
    have hxx : x-t₀ ∈ Icc (0:ℝ) δ := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hd' := hd j (x-t₀) hxx
    rw [show t₀+(x-t₀)=x by ring] at hd'
    exact ENNReal.ofReal_le_ofReal (by rw [hd']; exact abs_le_ckNorm hG (by omega) hxx)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal ckNorm_nonneg)

/-- Graph node CTX-MT2: a Holder bound after
translation controls the existing etaJ without any global smoothness premise. -/
theorem data_eta_le {t₀ δ α C : ℝ} {F G : ℝ → ℝ}
    (hC : 0 ≤ C) (he : EqOn (fun x => F (t₀+x)) G (Icc 0 δ))
    (hH : ∀ x ∈ Icc (0:ℝ) δ, ∀ y ∈ Icc (0:ℝ) δ,
      |iteratedDerivWithin 2 G (Icc 0 δ) x - iteratedDerivWithin 2 G (Icc 0 δ) y| ≤
        C*|x-y|^(α-1/2)) :
    etaJ t₀ δ α 2 F ≤ C := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 δ) :
      iteratedDerivWithin 2 F (Icc t₀ (t₀+δ)) (t₀+x) =
        iteratedDerivWithin 2 G (Icc 0 δ) x := by
    rw [← congrFun (shifted_derivative 2 t₀ δ F) x]
    exact iteratedDerivWithin_congr he hx
  have hh : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) ≤ ENNReal.ofReal C := by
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
    have hdx := hd (x-t₀) hx'
    have hdy := hd (y-t₀) hy'
    rw [show t₀+(x-t₀)=x by ring] at hdx
    rw [show t₀+(y-t₀)=y by ring] at hdy
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _),hdx,hdy]
    simpa only [sub_sub_sub_cancel_right] using hH (x-t₀) hx' (y-t₀) hy'
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hC)

/-- Graph node CTX-MT2 (457): both AB2 constants
are nonnegative and depend only on alpha. -/
theorem ab2_constants_nonneg {α : ℝ} (hα : 1/2 < α) :
    0 ≤ gtCtAb2Ca α ∧ 0 ≤ gtCtAb2CM α := by
  have hβ : 0 < α-1/2 := by linarith
  have h1 := yc1_nonneg hα
  have h2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
  have ha : 0 ≤ gtCtAb2Ca α := by unfold gtCtAb2Ca; positivity
  exact ⟨ha,by unfold gtCtAb2CM; positivity⟩

/-- Graph node CTX-MT2: AB0 identifies the original
centre datum with AB2's inverse after translation, giving the full data bound. -/
theorem abel_data_bound {α t₀ δ : ℝ} {F g : ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ))) (hg : MemY α δ g)
    (he : EqOn (flatCone 0 (fun x => F (t₀+x))) g (Icc 0 δ)) :
    fC2Norm t₀ δ F + etaJ t₀ δ α 2 F ≤
      (4+gtCtAb2Ca α+gtCtAb2CM α)*yNorm α δ g := by
  have hshift : MapsTo (fun x : ℝ => t₀+x) (Icc 0 δ) (Icc t₀ (t₀+δ)) := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have hFc : ContinuousOn (fun x => F (t₀+x)) (Icc 0 δ) :=
    (hF.comp (contDiff_const.add contDiff_id).contDiffOn hshift).continuousOn
  have hinv : EqOn (fun x => F (t₀+x)) (abelInverse δ g) (Icc 0 δ) :=
    (flAb_inversion hδ (hg.1.of_le (by norm_num))).2.2.2 _ hFc he
  have hb := gtCtAb2 hα hδ hδ1 hg
  have hck := data_c2_le hb.1 hinv
  have hn := ab2_constants_nonneg hα.1
  have hη := data_eta_le (α := α) (mul_nonneg hn.2 ySemi_nonneg) hinv
    (gtCtAb2_holderBound hα hδ hδ1 hg).1
  have hc0 : 0 ≤ ckNorm 2 δ g := ckNorm_nonneg
  have hs0 : 0 ≤ ySemi α δ g := ySemi_nonneg
  have hsup := hb.2.2.2.2
  unfold yNorm
  nlinarith [mul_nonneg hn.1 hc0,mul_nonneg hn.2 hc0]

end CriticalCollapse.Mt2Fix201
