module

public import CriticalCollapse.Proofs.Znorm186.JetNorm
public import CriticalCollapse.Proofs.Znorm186.HolderMT2
public import CriticalCollapse.Proofs.GC3.C3xGC3

@[expose] public section
namespace CriticalCollapse.Cext206
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b DoubleNull CtxSmall3 SmallSet2 Flat GtCt14
open scoped ENNReal

/-- Graph node CTX-NEAR, auxiliary: adding the compact continuous supremum to a finite Z seminorm. -/
theorem ctxNear_zNorm_finite_of_semi {D : Set (ℝ × ℝ)} {α : ℝ}
    {f : ℝ × ℝ → ℝ} (hc : IsCompact D) (hf : ContinuousOn f D)
    (hs : zSemi α D f < ⊤) : zNorm α D f < ⊤ := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf
  have hb : supNorm D f < ⊤ :=
    (supNorm_le_ofReal (C := B) (fun p hp => by
      simpa only [Real.norm_eq_abs] using hB p hp)).trans_lt ENNReal.ofReal_lt_top
  exact ENNReal.add_lt_top.mpr ⟨hb,hs⟩

/-- Graph node CTX-NEAR, auxiliary: one within-domain classical derivative gives a finite full Z norm. -/
theorem ctxNear_zNorm_finite_c1 {D : Set (ℝ × ℝ)} {α : ℝ}
    {f : ℝ × ℝ → ℝ} (hu : UniqueDiffOn ℝ D) (hc : IsCompact D)
    (hv : Convex ℝ D) (hα : α ≤ 1) (hf : ContDiffOn ℝ 1 f D) :
    zNorm α D f < ⊤ := by
  obtain ⟨L,hL⟩ := GC3.lipschitz_of_contDiffOn_one hu hv hc hf
  exact ctxNear_zNorm_finite_of_semi hc hf.continuousOn ((GC3.goodPred_z hc hα).lip f L hL)

/-- Graph node CTX-NEAR, representation equations:
finite scalar Z₂ already implies finite lapse Z₂ and radius Z₃ for a
classical U_J solution. This proves finiteness, without presupposing the
MT2 top-size bound or an extra derivative of the gauge. -/
theorem ctxNear_geometry_finite_of_scalar {Λ c δ α : ℝ} {F : ℝ → ℝ}
    {X : Triple} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F c δ) (hφ : zTop 2 α (deltaJ c δ) X.2.2 < ⊤) :
    zTop 3 α (deltaJ c δ) X.1 < ⊤ ∧ zTop 2 α (deltaJ c δ) X.2.1 < ⊤ ∧
      zTwo α (deltaJ c δ) X < ⊤ := by
  let D := deltaJ c δ
  have hu := uniqueDiffOn_deltaJ c hδ
  have hc := isCompact_deltaJ c δ
  have hv := convex_deltaJ c δ
  have fin {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) :=
    ctxNear_zNorm_finite_c1 hu hc hv hα1.le hf
  have mul {f g : ℝ × ℝ → ℝ} (hf : zNorm α D f < ⊤) (hg : zNorm α D g < ⊤) :
      zNorm α D (fun p => f p*g p) < ⊤ := GC2.c3xGC2_zNorm_mul_lt_top α D f g hf hg
  have add {f g : ℝ × ℝ → ℝ} (hf : zNorm α D f < ⊤) (hg : zNorm α D g < ⊤) :
      zNorm α D (fun p => f p+g p) < ⊤ :=
    (zNorm_add α D f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf,hg⟩)
  have cn (a : ℝ) : zNorm α D (fun _ => a) < ⊤ := fin contDiffOn_const
  have φ1 (j : Bool) := fin (GC3.pd_contDiffOn hu hX.2.2.1 j)
  have ω1 (j : Bool) := fin (GC3.pd_contDiffOn hu hX.2.1 j)
  have nE := fin (hX.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 X.2.1 D).exp
  have φ2 (i j : Bool) : zNorm α D (pd D i (pd D j X.2.2)) < ⊤ := by
    have hs : zSemi α D (pd D i (pd D j X.2.2)) < ⊤ := by
      have hh := word_zSemi_le_zTop D α [j,i] X.2.2
      cases i <;> cases j <;> exact hh.trans_lt hφ
    exact ctxNear_zNorm_finite_of_semi hc
      (GC3.pd_contDiffOn hu (GC3.pd_contDiffOn hu hX.2.2.1 j) i).continuousOn hs
  have hW : ContDiffOn ℝ 1 (lapseSource Λ c δ X) D := by
    have hvφ := GC3.pd_contDiffOn hu hX.2.2.1 false
    have huφ := GC3.pd_contDiffOn hu hX.2.2.1 true
    exact ((hvφ.pow 2).sub (huφ.pow 2)).add
      (contDiffOn_const.mul (hX.2.1.of_le (by norm_num)).exp)
  have nW : zNorm α D (partialV D (lapseSource Λ c δ X)) < ⊤ := by
    have he : EqOn (partialV D (lapseSource Λ c δ X))
        (fun p => (2*pd D false X.2.2 p*pd D false (pd D false X.2.2) p+
          (-2)*pd D true X.2.2 p*pd D false (pd D true X.2.2) p)+
          (2*|Λ|)*Real.exp (X.2.1 p)*pd D false X.2.1 p) D := by
      intro p hp
      have hh := (lapse_partials (Λ := Λ) hδ hX.2.1 hX.2.2.1 p hp).2
      change partialV D (lapseSource Λ c δ X) p = _ at hh
      rw [hh]
      simp only [pd,Bool.false_eq_true,ite_false,ite_true]
      dsimp only [D]
      ring
    rw [zNorm_congr he]
    exact add (add (mul (mul (cn 2) (φ1 false)) (φ2 false false))
      (mul (mul (cn (-2)) (φ1 true)) (φ2 false true)))
      (mul (mul (cn (2*|Λ|)) nE) (ω1 false))
  obtain ⟨rRep,wRep,_⟩ := ctxRepr hδ hX
  have wb := wave_second_semi hδ hδ1 hα hα1 hW nW
  rw [← zTop_congr wRep 2 α] at wb
  have wfin : zTop 2 α D X.2.1 < ⊤ := wb.trans_lt
    (ENNReal.add_lt_top.mpr ⟨le_add_self.trans_lt (fin hW),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top nW⟩)
  have ω2 : zNorm α D (pd D false (pd D false X.2.1)) < ⊤ := by
    have hh := (word_zSemi_le_zTop D α [false,false] X.2.1).trans_lt wfin
    exact ctxNear_zNorm_finite_of_semi hc
      (GC3.pd_contDiffOn hu (GC3.pd_contDiffOn hu hX.2.1 false) false).continuousOn hh
  have nr := fin (hX.1.of_le (by norm_num))
  have nr1 := fin (GC3.pd_contDiffOn hu (hX.1.of_le (by norm_num) : ContDiffOn ℝ 2 X.1 D) false)
  have nr2 := fin (GC3.pd_contDiffOn hu (GC3.pd_contDiffOn hu hX.1 false) false)
  have hR : ContDiffOn ℝ 2 (radiusSource Λ X) D :=
    (contDiffOn_const.mul hX.2.1.exp).mul (hX.1.of_le (by norm_num))
  have nR : zNorm α D (partialV D (partialV D (radiusSource Λ X))) < ⊤ := by
    change zNorm α D (pd D false (pd D false (radiusSource Λ X))) < ⊤
    rw [zNorm_congr (radiusSource_second Λ hu (hX.1.of_le (by norm_num)) hX.2.1 false false)]
    exact mul (mul (cn (2*|Λ|)) nE)
      (add (add (add (add nr2 (mul nr1 (ω1 false))) (mul nr1 (ω1 false)))
        (mul (mul nr (ω1 false)) (ω1 false))) (mul nr ω2))
  let S := ⨆ j : Bool, zSemi α D (pd D j (radiusSource Λ X))
  have hS : S < ⊤ := lt_top_iff_ne_top.mpr (iSup_ne_top fun j =>
    (le_add_self.trans_lt (fin (GC3.pd_contDiffOn hu hR j))).ne)
  have rb := radius_third_semi hδ hδ1 hα hα1 hR nR
    (S := S) (fun j => le_iSup (fun k : Bool => zSemi α D (pd D k (radiusSource Λ X))) j)
  rw [← zTop_congr rRep 3 α] at rb
  have rfin : zTop 3 α D X.1 < ⊤ := rb.trans_lt
    (ENNReal.add_lt_top.mpr ⟨hS,ENNReal.mul_lt_top ENNReal.ofReal_lt_top nR⟩)
  exact ⟨rfin,wfin,ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨rfin,wfin⟩,
    hφ⟩⟩

end CriticalCollapse.Cext206
