module

public import CriticalCollapse.Proofs.YClass.Basic
public import CriticalCollapse.Proofs.Flat.FLACm

@[expose] public section
namespace CriticalCollapse.MiscSmall
open Set Filter Topology
open scoped ENNReal

/-- Graph node SW2-YGLUE (SWEEP2 L233–237): classical regularity
is local on the union of the two overlapping closed intervals. -/
theorem sw2Yglue_regular {m : ℕ} {ℓ b c : ℝ} {f : ℝ → ℝ}
    (hcb : c < b) (_hc : 0 < c) (_hb : b ≤ ℓ)
    (h1 : ContDiffOn ℝ m f (Icc 0 b)) (h2 : ContDiffOn ℝ m f (Icc c ℓ)) :
    ContDiffOn ℝ m f (Icc 0 ℓ) := by
  intro x hx
  by_cases hxb : x < b
  · apply (h1 x ⟨hx.1,hxb.le⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset ((eventually_lt_nhds hxb).filter_mono nhdsWithin_le_nhds |>.and
      self_mem_nhdsWithin) (fun y hy => ⟨hy.2.1,hy.1.le⟩)
  · have hcx : c < x := hcb.trans_le (le_of_not_gt hxb)
    apply (h2 x ⟨hcx.le,hx.2⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset ((eventually_gt_nhds hcx).filter_mono nhdsWithin_le_nhds |>.and
      self_mem_nhdsWithin) (fun y hy => ⟨hy.1.le,hy.2.2⟩)

/-- Graph node SW2-YGLUE (SWEEP2 L237): every classical
within-domain derivative restricts unchanged to a nondegenerate subinterval. -/
theorem sw2Yglue_derivative_restrict {m n : ℕ} {a b c d : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hac : c ≤ a) (hbd : b ≤ d)
    (hf : ContDiffOn ℝ m f (Icc c d)) (hn : n ≤ m) :
    EqOn (iteratedDerivWithin n f (Icc a b))
      (iteratedDerivWithin n f (Icc c d)) (Icc a b) := by
  induction n with
  | zero => intro x hx; rfl
  | succ n ih =>
    have hsub : Icc a b ⊆ Icc c d := Icc_subset_Icc hac hbd
    intro x hx
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_succ]
    rw [derivWithin_congr (ih (by omega)) (ih (by omega) hx)]
    exact derivWithin_subset hsub (uniqueDiffOn_Icc hab x hx)
      (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast (show n < m by omega))
        (uniqueDiffOn_Icc (hac.trans_lt (hab.trans_le hbd))) x (hsub hx))

/-- SWEEP2 L233–235: the weighted quotient of a supplied top derivative
on an arbitrary piece of [0,ell], with vertex still at zero. -/
noncomputable def vertexQuotient (α : ℝ) (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  x ^ (1/2 : ℝ) * |F x-F y| / |x-y| ^ α

/-- SWEEP2 L233–235: extended vertex seminorm on a piece, with its own
within-piece derivative. The extended codomain retains infinite seminorms
allowed by the contract's bare C^m assumption. On finite classes it is the
same quotient supremum as YClass.wSemi. -/
noncomputable def vertexSemiOn (m : ℕ) (α : ℝ) (P : Set ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ⨆ y : ℝ, ⨆ (_ : x ∈ P ∧ y ∈ P ∧ 0 < x ∧ 0 < |x-y| ∧ |x-y| ≤ x/2),
    ENNReal.ofReal (vertexQuotient α (iteratedDerivWithin m f P) x y)

/-- Graph node SW2-YGLUE (SWEEP2 L237): the exact elementary overlap
bound for any supplied derivative F. This proves the cross-piece estimate
with coefficient two and no upper restriction on ell. -/
theorem sw2Yglue_quotient_bound {ℓ b c α H1 H2 M : ℝ} {F : ℝ → ℝ}
    (hcb : c < b) (hc : 0 < c) (hb : b ≤ ℓ) (hα : 0 ≤ α)
    (hH1 : 0 ≤ H1) (_hH2 : 0 ≤ H2) (hM : 0 ≤ M)
    (h1 : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, 0 < x → 0 < |x-y| → |x-y| ≤ x/2 →
      vertexQuotient α F x y ≤ H1)
    (h2 : ∀ x ∈ Icc c ℓ, ∀ y ∈ Icc c ℓ, 0 < x → 0 < |x-y| → |x-y| ≤ x/2 →
      vertexQuotient α F x y ≤ H2)
    (hFM : ∀ x ∈ Icc 0 ℓ, |F x| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc 0 ℓ) (hy : y ∈ Icc 0 ℓ)
    (hx0 : 0 < x) (hxy : 0 < |x-y|) (hnear : |x-y| ≤ x/2) :
    vertexQuotient α F x y ≤ max H1 H2 + 2 * ℓ ^ (1/2 : ℝ) * (b-c) ^ (-α) * M := by
  have hℓ : 0 < ℓ := hc.trans (hcb.trans_le hb)
  have hgap : 0 < b-c := sub_pos.mpr hcb
  have hextra : 0 ≤ 2 * ℓ ^ (1/2 : ℝ) * (b-c) ^ (-α) * M := by positivity
  by_cases hfirst : x ∈ Icc 0 b ∧ y ∈ Icc 0 b
  · exact (h1 x hfirst.1 y hfirst.2 hx0 hxy hnear).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right hextra))
  by_cases hsecond : x ∈ Icc c ℓ ∧ y ∈ Icc c ℓ
  · exact (h2 x hsecond.1 y hsecond.2 hx0 hxy hnear).trans
      ((le_max_right _ _).trans (le_add_of_nonneg_right hextra))
  have hfar : b-c ≤ |x-y| := by
    by_contra hf
    have hf' : |x-y| < b-c := lt_of_not_ge hf
    have hdist := (abs_lt.mp hf')
    by_cases hxb : x ≤ b
    · have hyb : b < y := lt_of_not_ge (fun hyb => hfirst ⟨⟨hx.1,hxb⟩,⟨hy.1,hyb⟩⟩)
      exact hsecond ⟨⟨by linarith, hx.2⟩,⟨by linarith,hy.2⟩⟩
    · have hxb' : b < x := lt_of_not_ge hxb
      exact hsecond ⟨⟨by linarith,hx.2⟩,⟨by linarith,hy.2⟩⟩
  have hnum : |F x-F y| ≤ 2*M := (abs_sub _ _).trans (by linarith [hFM x hx,hFM y hy])
  have hxpow : x ^ (1/2 : ℝ) ≤ ℓ ^ (1/2 : ℝ) := Real.rpow_le_rpow hx.1 hx.2 (by norm_num)
  have hden : (b-c)^α ≤ |x-y|^α := Real.rpow_le_rpow hgap.le hfar hα
  have hp : 0 < (b-c)^α := Real.rpow_pos_of_pos hgap _
  have hquot : vertexQuotient α F x y ≤ ℓ ^ (1/2 : ℝ) * (2*M) / (b-c)^α := by
    unfold vertexQuotient
    exact div_le_div₀ (mul_nonneg (Real.rpow_nonneg hℓ.le _) (by positivity : 0 ≤ 2*M))
      (mul_le_mul hxpow hnum (abs_nonneg _) (Real.rpow_nonneg hℓ.le _)) hp hden
  have heq : ℓ ^ (1/2 : ℝ) * (2*M) / (b-c)^α =
      2 * ℓ ^ (1/2 : ℝ) * (b-c)^(-α) * M := by
    rw [Real.rpow_neg hgap.le]; ring
  rw [heq] at hquot
  exact hquot.trans (le_add_of_nonneg_left (le_max_of_le_left hH1))

/-- SWEEP2 L235: endpoint wrapper around the landed max
C^m interval norm, with the same within-interval derivatives. -/
noncomputable def intervalCkSize (m : ℕ) (a b : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  Flat.flatIntervalCmNorm a (b-a) m f

/-- Graph node SW2-YGLUE (SWEEP2 L235–237): the C^m norm on the
union is exactly the maximum of the two piece norms. -/
theorem sw2Yglue_norm {m : ℕ} {ℓ b c : ℝ} {f : ℝ → ℝ}
    (hcb : c < b) (hc : 0 < c) (hb : b ≤ ℓ)
    (h1 : ContDiffOn ℝ m f (Icc 0 b)) (h2 : ContDiffOn ℝ m f (Icc c ℓ)) :
    intervalCkSize m 0 ℓ f = max (intervalCkSize m 0 b f) (intervalCkSize m c ℓ f) := by
  have hf := sw2Yglue_regular hcb hc hb h1 h2
  have hder1 (j : Fin (m+1)) := sw2Yglue_derivative_restrict (hc.trans hcb) le_rfl hb hf
    (show j.1 ≤ m by omega)
  have hder2 (j : Fin (m+1)) := sw2Yglue_derivative_restrict (hcb.trans_le hb) hc.le le_rfl hf
    (show j.1 ≤ m by omega)
  simp only [intervalCkSize,Flat.flatIntervalCmNorm,Flat.flatIntervalOrderSemi,add_sub_cancel,
    zero_add,sub_zero]
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun x => iSup_le fun hx => ?_
    by_cases hxb : x ≤ b
    · have hxp : x ∈ Icc 0 b := ⟨hx.1,hxb⟩
      rw [← hder1 j hxp]
      apply le_max_of_le_left
      exact le_iSup_of_le j (le_iSup_of_le x (le_iSup_of_le hxp le_rfl))
    · have hxp : x ∈ Icc c ℓ := ⟨hcb.le.trans (le_of_not_ge hxb),hx.2⟩
      rw [← hder2 j hxp]
      apply le_max_of_le_right
      exact le_iSup_of_le j (le_iSup_of_le x (le_iSup_of_le hxp le_rfl))
  · apply max_le
    · refine iSup_le fun j => iSup_le fun x => iSup_le fun hx => ?_
      rw [hder1 j hx]
      exact le_iSup_of_le j (le_iSup_of_le x (le_iSup_of_le ⟨hx.1,hx.2.trans hb⟩ le_rfl))
    · refine iSup_le fun j => iSup_le fun x => iSup_le fun hx => ?_
      rw [hder2 j hx]
      exact le_iSup_of_le j (le_iSup_of_le x (le_iSup_of_le ⟨hc.le.trans hx.1,hx.2⟩ le_rfl))

/-- Graph node SW2-YGLUE (SWEEP2 L235–237): the full extended
vertex seminorm estimate, valid even when a piece seminorm is infinite. -/
theorem sw2Yglue_seminorm {m : ℕ} {ℓ b c α : ℝ} {f : ℝ → ℝ}
    (hcb : c < b) (hc : 0 < c) (hb : b ≤ ℓ) (hα : 0 ≤ α)
    (h1 : ContDiffOn ℝ m f (Icc 0 b)) (h2 : ContDiffOn ℝ m f (Icc c ℓ)) :
    vertexSemiOn m α (Icc 0 ℓ) f ≤
      max (vertexSemiOn m α (Icc 0 b) f) (vertexSemiOn m α (Icc c ℓ) f) +
      ENNReal.ofReal (2 * ℓ ^ (1/2 : ℝ) * (b-c)^(-α) *
        YClass.supNorm ℓ (iteratedDerivWithin m f (Icc 0 ℓ))) := by
  have hf := sw2Yglue_regular hcb hc hb h1 h2
  let F := iteratedDerivWithin m f (Icc 0 ℓ)
  let M := YClass.supNorm ℓ F
  let S1 := vertexSemiOn m α (Icc 0 b) f
  let S2 := vertexSemiOn m α (Icc c ℓ) f
  have hder1 := sw2Yglue_derivative_restrict (hc.trans hcb) le_rfl hb hf (le_refl m)
  have hder2 := sw2Yglue_derivative_restrict (hcb.trans_le hb) hc.le le_rfl hf (le_refl m)
  by_cases hs1 : S1 = ⊤
  · change vertexSemiOn m α (Icc 0 ℓ) f ≤ max S1 S2 + _
    rw [hs1,max_top_left,top_add]
    exact le_top
  by_cases hs2 : S2 = ⊤
  · change vertexSemiOn m α (Icc 0 ℓ) f ≤ max S1 S2 + _
    rw [hs2,max_top_right,top_add]
    exact le_top
  have hp (P : Set ℝ) (x y : ℝ)
      (h : x ∈ P ∧ y ∈ P ∧ 0 < x ∧ 0 < |x-y| ∧ |x-y| ≤ x/2) :
      ENNReal.ofReal (vertexQuotient α (iteratedDerivWithin m f P) x y) ≤ vertexSemiOn m α P f :=
    le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le h le_rfl))
  have hp1 : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, 0 < x → 0 < |x-y| → |x-y| ≤ x/2 →
      vertexQuotient α F x y ≤ S1.toReal := by
    intro x hx y hy hx0 hxy hnear
    have hh := (ENNReal.ofReal_le_iff_le_toReal hs1).mp (hp (Icc 0 b) x y ⟨hx,hy,hx0,hxy,hnear⟩)
    simpa only [vertexQuotient,hder1 hx,hder1 hy] using hh
  have hp2 : ∀ x ∈ Icc c ℓ, ∀ y ∈ Icc c ℓ, 0 < x → 0 < |x-y| → |x-y| ≤ x/2 →
      vertexQuotient α F x y ≤ S2.toReal := by
    intro x hx y hy hx0 hxy hnear
    have hh := (ENNReal.ofReal_le_iff_le_toReal hs2).mp (hp (Icc c ℓ) x y ⟨hx,hy,hx0,hxy,hnear⟩)
    simpa only [vertexQuotient,hder2 hx,hder2 hy] using hh
  have hFM : ∀ x ∈ Icc 0 ℓ, |F x| ≤ M := fun x hx => YClass.abs_le_supNorm hf le_rfl hx
  have hM : 0 ≤ M := (abs_nonneg (F 0)).trans (hFM 0 ⟨le_rfl,(hc.trans (hcb.trans_le hb)).le⟩)
  unfold vertexSemiOn
  refine iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
  have hh := sw2Yglue_quotient_bound hcb hc hb hα ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hM hp1 hp2 hFM h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  calc
    ENNReal.ofReal (vertexQuotient α F x y) ≤ ENNReal.ofReal
        (max S1.toReal S2.toReal + 2 * ℓ ^ (1/2 : ℝ) * (b-c)^(-α) * M) :=
      ENNReal.ofReal_le_ofReal hh
    _ ≤ max S1 S2 + ENNReal.ofReal (2 * ℓ ^ (1/2 : ℝ) * (b-c)^(-α) * M) := by
      simpa only [ENNReal.ofReal_max,ENNReal.ofReal_toReal hs1,ENNReal.ofReal_toReal hs2]
        using (ENNReal.ofReal_add_le (p := max S1.toReal S2.toReal)
          (q := 2 * ℓ ^ (1/2 : ℝ) * (b-c)^(-α) * M))

/-- Graph node SW2-YGLUE (SWEEP2 L233–237, corrected finite-length
scope in DEPGRAPH): all three gluing conclusions under exactly the source
regularity and interval hypotheses. -/
theorem sw2Yglue {m : ℕ} {ℓ b c α : ℝ} {f : ℝ → ℝ}
    (_hm : m = 2 ∨ m = 3) (hα : α ∈ Ioo (1/2 : ℝ) 1)
    (hc : 0 < c) (hcb : c < b) (hb : b ≤ ℓ)
    (h1 : ContDiffOn ℝ m f (Icc 0 b)) (h2 : ContDiffOn ℝ m f (Icc c ℓ)) :
    ContDiffOn ℝ m f (Icc 0 ℓ) ∧
    intervalCkSize m 0 ℓ f = max (intervalCkSize m 0 b f) (intervalCkSize m c ℓ f) ∧
    vertexSemiOn m α (Icc 0 ℓ) f ≤
      max (vertexSemiOn m α (Icc 0 b) f) (vertexSemiOn m α (Icc c ℓ) f) +
      ENNReal.ofReal (2 * ℓ ^ (1/2 : ℝ) * (b-c)^(-α) *
        YClass.supNorm ℓ (iteratedDerivWithin m f (Icc 0 ℓ))) :=
  ⟨sw2Yglue_regular hcb hc hb h1 h2,sw2Yglue_norm hcb hc hb h1 h2,
    sw2Yglue_seminorm hcb hc hb (by linarith [hα.1]) h1 h2⟩

/-- Graph node SW2-YGLUE (SWEEP2 L233–235): on the landed finite
YClass carrier, the extended seminorm equals its real-valued seminorm. -/
theorem sw2Yglue_yClass_agreement {m : ℕ} {α ℓ : ℝ} {f : ℝ → ℝ}
    (hb : BddAbove (YClass.wSet m α ℓ f)) :
    vertexSemiOn m α (Icc 0 ℓ) f = ENNReal.ofReal (YClass.wSemi m α ℓ f) := by
  have hupper : vertexSemiOn m α (Icc 0 ℓ) f ≤ ENNReal.ofReal (YClass.wSemi m α ℓ f) := by
    unfold vertexSemiOn
    refine iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
    apply ENNReal.ofReal_le_ofReal
    exact le_csSup hb ⟨x,y,h.2.2.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2.2.1,h.2.2.2.2,rfl⟩
  apply le_antisymm hupper
  have hs : vertexSemiOn m α (Icc 0 ℓ) f ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  rw [ENNReal.ofReal_le_iff_le_toReal hs]
  apply Real.sSup_le _ ENNReal.toReal_nonneg
  rintro q ⟨x,y,hx0,hxℓ,hy0,hyℓ,hxy,hnear,rfl⟩
  apply (ENNReal.ofReal_le_iff_le_toReal hs).mp
  exact le_iSup_of_le x (le_iSup_of_le y
    (le_iSup_of_le ⟨⟨hx0.le,hxℓ⟩,⟨hy0,hyℓ⟩,hx0,hxy,hnear⟩ le_rfl))

end CriticalCollapse.MiscSmall
