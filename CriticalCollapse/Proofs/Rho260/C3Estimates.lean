module

public import CriticalCollapse.Proofs.Rho260.C3Width
public import CriticalCollapse.Proofs.Rho260.Trace
public import CriticalCollapse.Proofs.C3tr221.Apriori

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass Core239 ReadyD179 Loc4 GtCt14 Rho254
open C3xCont212 ZClass Loc4b Flat Abel Loc4Tame157
open _root_.CriticalCollapse.Inv

/-- Graph node C3-CT-MAIN#rho-extension: all
within-domain derivatives through the classical order restrict to a positive
initial subinterval, including its two endpoints. -/
theorem iteratedDerivWithin_restrict {k m : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hf : ContDiffOn ℝ k f (Icc 0 b)) (hm : m ≤ k) :
    EqOn (iteratedDerivWithin m f (Icc 0 a))
      (iteratedDerivWithin m f (Icc 0 b)) (Icc 0 a) := by
  induction m with
  | zero => intro x hx; simp
  | succ m ih =>
    have he := ih (by omega)
    intro x hx
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_succ,derivWithin_congr he (he hx)]
    exact derivWithin_subset (Icc_subset_Icc le_rfl hab) (uniqueDiffOn_Icc ha x hx)
      ((hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast (show m < k by omega))
        (uniqueDiffOn_Icc (ha.trans_le hab))) x ⟨hx.1,hx.2.trans hab⟩)

/-- Graph node C3-CT-MAIN#rho-extension: the
third trace Holder quotient set restricts with the actual restricted derivatives. -/
theorem holderSet_iter_restrict {k m : ℕ} {β a b : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hf : ContDiffOn ℝ k f (Icc 0 b)) (hm : m ≤ k) :
    holderSet β a (iteratedDerivWithin m f (Icc 0 a)) ⊆
      holderSet β b (iteratedDerivWithin m f (Icc 0 b)) := by
  have he := iteratedDerivWithin_restrict ha hab hf hm
  rintro q ⟨x,hx,y,hy,hxy,rfl⟩
  refine ⟨x,⟨hx.1,hx.2.trans hab⟩,y,⟨hy.1,hy.2.trans hab⟩,hxy,?_⟩
  rw [he hx,he hy]

/-- Graph node C3-CT-MAIN#rho-extension (c'):
C3-X(a)–(c) hold on every positive initial subtriangle, with the same
lower-order size bound Ktilde and the correct restricted-width factors. -/
theorem c3CtMainRhoExtension_estimates {Λ α M ρ δ a c : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M)
    (hδ : δ ≤ rhoC3Delta Λ α M ρ) (ha : 0 < a) (haδ : a ≤ δ)
    (hF : F ∈ traceBall (α-1/2) δ (Inv216.ballRadius α (cE*M)) c)
    (hF3 : ContDiffOn ℝ 3 F (Icc 0 δ))
    (hH3 : BddAbove (holderSet (α-1/2) δ (iteratedDerivWithin 3 F (Icc 0 δ))))
    (hX : X ∈ classUJ Λ F 0 δ) :
    kappa2 0 a F ≤ Inv216.ballRadius α (cE*M) ∧
    etaJ 0 a α 2 F ≤ Inv216.ballRadius α (cE*M) ∧
      -- (a)
      ContDiffOn ℝ 4 X.1 (deltaJ 0 a) ∧
      ContDiffOn ℝ 3 X.2.1 (deltaJ 0 a) ∧
      ContDiffOn ℝ 3 X.2.2 (deltaJ 0 a) ∧
      -- (b)
      zThree α (deltaJ 0 a) X < ⊤ ∧
      topTripleNorm 3 (deltaJ 0 a) X + (zThree α (deltaJ 0 a) X).toReal ≤
        tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
          (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
      x3AlphaNorm α 0 a X.2.2 ≤
        bigL2 Λ (kappa2 0 a F) +
          tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
            (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
      fieldCombinedSemi 4 (α-1/2) α (deltaJ 0 a) X.1 +
          fieldCombinedSemi 3 (α-1/2) α (deltaJ 0 a) X.2.1 ≤
        tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
          (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
      -- (c)
      ContDiffOn ℝ 3 (sideS (SmallSet2.Unique.scalarSource 0 a X)) (deltaJ 0 a) ∧
      zTop 3 α (deltaJ 0 a) (sideS (SmallSet2.Unique.scalarSource 0 a X)) < ⊤ ∧
      x3AlphaNorm α 0 a (sideS (SmallSet2.Unique.scalarSource 0 a X)) ≤
        cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
          a^(1-(α-1/2)) ∧
      cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
          a^(1-(α-1/2)) ≤
        cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
          a^((1-α)/2) ∧
      -- Z₂
      zTwo α (deltaJ 0 a) X ≤
        ENNReal.ofReal (z2Star Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)) := by
  have hδ0 := ha.trans_le haδ
  have hFa := traceBall_restrict ha haδ hF
  have hwa := rhoC3_trace_width hα hM (haδ.trans hδ) hFa
  have hF3a : ContDiffOn ℝ 3 F (Icc 0 (0+a)) := by
    simpa only [zero_add] using hF3.mono (Icc_subset_Icc le_rfl haδ)
  have hH3a : holderSemi1 (α-1/2) (Icc 0 (0+a))
      (iteratedDerivWithin 3 F (Icc 0 (0+a))) < ⊤ := by
    simpa only [zero_add] using Inv216.holderSemi1_lt_top
      (hH3.mono (holderSet_iter_restrict ha haδ hF3 le_rfl))
  have hXa := SmallSet2.Unique.gtCt14Uniqueness_restrictClass hδ0 ha
    (show deltaJ 0 a ⊆ deltaJ 0 δ from fun p hp =>
      ⟨hp.1,by linarith [hp.2.1],hp.2.2.1,by linarith [hp.2.2.2]⟩) hX
  exact ⟨hwa.1,hwa.2.1,C3tr221.c3xAp_apriori hΛ hα.1 hα.2 ha hF3a hH3a hwa.2.2 X hXa⟩

end CriticalCollapse.Rho260
