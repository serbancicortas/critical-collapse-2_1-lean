module

public import CriticalCollapse.Proofs.GtCtFp175.Main
public import CriticalCollapse.Proofs.YClass.YRestrict
public import CriticalCollapse.Proofs.Flat.AB2Holder
public import CriticalCollapse.Proofs.Centre.Y2Split
public import CriticalCollapse.Proofs.ReadyD179.Consts

/-!
# GT-CT-MAIN#invariance: bridges between the norm carriers

The node mixes the `[0,ℓ]` carriers of `YClass` (`ckNorm`, `holderSemi`, `yNorm`) with the
interval carriers of GT-CT-14 / C3X-H2 (`fC2Norm`, `etaJ`, `holderSemi1`).  These lemmas
compare them.
-/

@[expose] public section
namespace CriticalCollapse.Inv216
open Set YClass GtCt14 ZClass ReadyD179
open scoped ENNReal

/-- `‖F‖_{C²(J)}` (FL-A carrier, `J = [0,δ]`) is bounded by the `YClass` norm `‖F‖_{C²([0,δ])}`. -/
theorem fC2Norm_le_ckNorm {δ : ℝ} {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (Icc 0 δ)) :
    fC2Norm 0 δ F ≤ ckNorm 2 δ F := by
  unfold fC2Norm Flat.flatIntervalCmNorm
  refine ENNReal.toReal_le_of_le_ofReal ckNorm_nonneg (iSup_le fun j => ?_)
  unfold Flat.flatIntervalOrderSemi
  refine iSup_le fun x => iSup_le fun hx => ?_
  have hx' : x ∈ Icc (0 : ℝ) δ := by simpa only [zero_add] using hx
  simp only [zero_add] at *
  exact ENNReal.ofReal_le_ofReal (abs_le_ckNorm hF (by omega) hx')

/-- The `ENNReal` Hölder seminorm of C3X-H2 is bounded by the real `YClass` Hölder seminorm
whenever the latter is attained as a finite supremum. -/
theorem holderSemi1_le_ofReal {γ δ : ℝ} {G : ℝ → ℝ} (hb : BddAbove (holderSet γ δ G)) :
    holderSemi1 γ (Icc 0 (0 + δ)) G ≤ ENNReal.ofReal (holderSemi γ δ G) := by
  unfold holderSemi1
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun v => iSup_le fun hv =>
    iSup_le fun huv => ?_
  simp only [zero_add] at hu hv
  exact ENNReal.ofReal_le_ofReal (le_csSup hb ⟨u, hu, v, hv, huv, rfl⟩)

theorem holderSemi1_lt_top {γ δ : ℝ} {G : ℝ → ℝ} (hb : BddAbove (holderSet γ δ G)) :
    holderSemi1 γ (Icc 0 (0 + δ)) G < ⊤ :=
  lt_of_le_of_lt (holderSemi1_le_ofReal hb) ENNReal.ofReal_lt_top

theorem etaJ_le_holderSemi {α δ : ℝ} {F : ℝ → ℝ} (hb : BddAbove (holderSet (α - 1 / 2) δ
    (iteratedDerivWithin 2 F (Icc 0 δ)))) :
    etaJ 0 δ α 2 F ≤ holderSemi (α - 1 / 2) δ (iteratedDerivWithin 2 F (Icc 0 δ)) := by
  unfold etaJ
  have h := holderSemi1_le_ofReal (δ := δ) hb
  simp only [zero_add] at h ⊢
  exact ENNReal.toReal_le_of_le_ofReal (Real.sSup_nonneg (by
    rintro r ⟨x, -, y, -, -, rfl⟩; positivity)) h

theorem memY_sub {α ℓ : ℝ} {f g : ℝ → ℝ} (hℓ : 0 < ℓ) (hf : MemY α ℓ f) (hg : MemY α ℓ g) :
    MemY α ℓ (fun x => f x - g x) ∧
      yNorm α ℓ (fun x => f x - g x) ≤ yNorm α ℓ f + yNorm α ℓ g := by
  have hu := uniqueDiffOn_Icc hℓ
  have hc : ContDiffOn ℝ 2 (fun x => f x - g x) (Icc 0 ℓ) := hf.1.sub hg.1
  have hd (n : ℕ) (hn : n ≤ 2) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) ℓ) :
      iteratedDerivWithin n (fun x => f x - g x) (Icc 0 ℓ) x =
        iteratedDerivWithin n f (Icc 0 ℓ) x - iteratedDerivWithin n g (Icc 0 ℓ) x := by
    have := iteratedDerivWithin_sub (n := n) hx hu
      ((hf.1.of_le (by exact_mod_cast hn)) x hx) ((hg.1.of_le (by exact_mod_cast hn)) x hx)
    exact this
  have hsemi : ySemi α ℓ (fun x => f x - g x) ≤ ySemi α ℓ f + ySemi α ℓ g ∧
      BddAbove (wSet 2 α ℓ (fun x => f x - g x)) := by
    have hbound : ∀ q ∈ wSet 2 α ℓ (fun x => f x - g x), q ≤ ySemi α ℓ f + ySemi α ℓ g := by
      rintro q ⟨x, y, hx0, hxl, hy0, hyl, hxy, hxy2, rfl⟩
      have hxm : x ∈ Icc (0 : ℝ) ℓ := ⟨hx0.le, hxl⟩
      have hym : y ∈ Icc (0 : ℝ) ℓ := ⟨hy0, hyl⟩
      rw [hd 2 le_rfl x hxm, hd 2 le_rfl y hym]
      have h1 : x ^ (1 / 2 : ℝ) * |iteratedDerivWithin 2 f (Icc 0 ℓ) x -
          iteratedDerivWithin 2 f (Icc 0 ℓ) y| / |x - y| ^ α ≤ ySemi α ℓ f :=
        le_csSup hf.2 ⟨x, y, hx0, hxl, hy0, hyl, hxy, hxy2, rfl⟩
      have h2 : x ^ (1 / 2 : ℝ) * |iteratedDerivWithin 2 g (Icc 0 ℓ) x -
          iteratedDerivWithin 2 g (Icc 0 ℓ) y| / |x - y| ^ α ≤ ySemi α ℓ g :=
        le_csSup hg.2 ⟨x, y, hx0, hxl, hy0, hyl, hxy, hxy2, rfl⟩
      have hpos : 0 < |x - y| ^ α := Real.rpow_pos_of_pos hxy α
      have hxp : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
      have htri : |iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 g (Icc 0 ℓ) x -
          (iteratedDerivWithin 2 f (Icc 0 ℓ) y - iteratedDerivWithin 2 g (Icc 0 ℓ) y)| ≤
          |iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) y| +
          |iteratedDerivWithin 2 g (Icc 0 ℓ) x - iteratedDerivWithin 2 g (Icc 0 ℓ) y| := by
        have := abs_sub (iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) y)
          (iteratedDerivWithin 2 g (Icc 0 ℓ) x - iteratedDerivWithin 2 g (Icc 0 ℓ) y)
        calc _ = |(iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) y) -
            (iteratedDerivWithin 2 g (Icc 0 ℓ) x - iteratedDerivWithin 2 g (Icc 0 ℓ) y)| := by
              congr 1; ring
          _ ≤ _ := this
      calc x ^ (1 / 2 : ℝ) * |iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 g (Icc 0 ℓ) x -
          (iteratedDerivWithin 2 f (Icc 0 ℓ) y - iteratedDerivWithin 2 g (Icc 0 ℓ) y)| / |x - y| ^ α
          ≤ x ^ (1 / 2 : ℝ) * (|iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) y| +
          |iteratedDerivWithin 2 g (Icc 0 ℓ) x - iteratedDerivWithin 2 g (Icc 0 ℓ) y|) / |x - y| ^ α := by
            gcongr
        _ = x ^ (1 / 2 : ℝ) * |iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) y| / |x - y| ^ α +
            x ^ (1 / 2 : ℝ) * |iteratedDerivWithin 2 g (Icc 0 ℓ) x - iteratedDerivWithin 2 g (Icc 0 ℓ) y| / |x - y| ^ α := by
            ring
        _ ≤ _ := add_le_add h1 h2
    refine ⟨?_, ⟨_, hbound⟩⟩
    exact Real.sSup_le hbound (add_nonneg ySemi_nonneg ySemi_nonneg)
  have hck : ckNorm 2 ℓ (fun x => f x - g x) ≤ ckNorm 2 ℓ f + ckNorm 2 ℓ g := by
    refine ckNorm_le (add_nonneg ckNorm_nonneg ckNorm_nonneg) fun j hj x hx => ?_
    rw [hd j hj x hx]
    exact (abs_sub _ _).trans (add_le_add (abs_le_ckNorm hf.1 hj hx) (abs_le_ckNorm hg.1 hj hx))
  refine ⟨⟨hc, hsemi.2⟩, ?_⟩
  unfold yNorm
  linarith [hsemi.1]

theorem ckNorm_one_le_yNorm {α ℓ : ℝ} {f : ℝ → ℝ} (hf : MemY α ℓ f) :
    ckNorm 1 ℓ f ≤ yNorm α ℓ f :=
  (ckNorm_mono hf.1 (by norm_num)).trans (by unfold yNorm; linarith [ySemi_nonneg (α := α) (ℓ := ℓ) (f := f)])

end CriticalCollapse.Inv216
