module

public import CriticalCollapse.Proofs.Znorm186.ScalarAbs
public import CriticalCollapse.Proofs.Znorm186.ScalarMT2

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull
open GtCt14 Loc4Tame157 _root_.CriticalCollapse.Inv

/-- Graph node CTX-MT2 (453): the exact scalar
source first-derivative bound, with the geometry and scalar top norms
summed before replacing them by the source triple top norm. -/
theorem ctxMt2_scalarSource_first_abs {Λ t₀ δ k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    ∀ j : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) j (scalarSource t₀ δ X) p| ≤
      2*k^3+2*k^2*topTripleNorm 2 (deltaJ t₀ δ) X := by
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1
  let Tr := fieldOrderNorm 3 D X.1
  let Tp := fieldOrderNorm 2 D X.2.2
  let T := topTripleNorm 2 D X
  have hTr0 : 0 ≤ Tr := fieldOrderNorm_nonneg _ _ _
  have hTp0 : 0 ≤ Tp := fieldOrderNorm_nonneg _ _ _
  have hsum : Tr+Tp ≤ T := by
    dsimp [Tr,Tp,T,topTripleNorm]
    linarith [fieldOrderNorm_nonneg 2 D X.2.1]
  have hk : 1 ≤ k := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hR1 := ctxL1_avgRadius_first hδ (hX.1.of_le (by norm_num)) hκ.2.2.2.2.2.1
  have hφ1 := hκ.2.2.2.2.2.2.2.1
  have hQ0 := hκ.2.2.2.2.2.2.2.2.1
  have hQ1 := hκ.2.2.2.2.2.2.2.2.2
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hc := isCompact_deltaJ t₀ δ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  obtain ⟨hR,_hfac,hRp0⟩ := ctxRepr_radiusFactor hδ hX
  have hRp : ∀ p ∈ D, R p ≠ 0 := fun p hp => (hRp0 p hp).ne'
  have hφ := hX.2.2.1
  have hR2 (i j : Bool) (p) (hp : p ∈ D) : |pd D i (pd D j R) p| ≤ Tr := by
    rw [avgRadius_second_formula hδ hX.1 i j hp]
    apply abs_avgI_le (rhoStar_deltaJ t₀ δ)
    · intro q hq
      exact abs_foldr_pd_le_orderNorm hc hu hcl hX.1 [i,j,true] rfl hq
    · exact hp
  have hφ2 (i j : Bool) (p) (hp : p ∈ D) : |pd D i (pd D j X.2.2) p| ≤ Tp :=
    abs_foldr_pd_le_orderNorm hc hu hcl hφ [i,j] rfl hp
  intro j p hp
  have hprod (a b : ℝ) (ha : |a| ≤ k) (hb : |b| ≤ k) : |a*b| ≤ k^2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul ha hb (abs_nonneg _) hk0]
  have hW : |-pd D true R p*pd D true X.2.2 p + pd D false R p*pd D false X.2.2 p| ≤ 2*k^2 := by
    rw [neg_mul]
    have ha := hprod _ _ (hR1 true p hp) (hφ1 true p hp)
    have hb := hprod _ _ (hR1 false p hp) (hφ1 false p hp)
    have h := abs_add_le (-pd D true R p*pd D true X.2.2 p) (pd D false R p*pd D false X.2.2 p)
    rw [neg_mul,abs_neg] at h
    linarith
  have hprodR (a b : ℝ) (ha : |a| ≤ Tr) (hb : |b| ≤ k) : |a*b| ≤ Tr*k := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hTr0
  have hprodφ (a b : ℝ) (ha : |a| ≤ k) (hb : |b| ≤ Tp) : |a*b| ≤ k*Tp := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hk0
  have hWj : |-pd D j (pd D true R) p*pd D true X.2.2 p -
      pd D true R p*pd D j (pd D true X.2.2) p +
      pd D j (pd D false R) p*pd D false X.2.2 p +
      pd D false R p*pd D j (pd D false X.2.2) p| ≤ 2*k*(Tr+Tp) := by
    have ha := hprodR _ _ (hR2 j true p hp) (hφ1 true p hp)
    have hb := hprodφ _ _ (hR1 true p hp) (hφ2 j true p hp)
    have hc := hprodR _ _ (hR2 j false p hp) (hφ1 false p hp)
    have hd := hprodφ _ _ (hR1 false p hp) (hφ2 j false p hp)
    calc _ ≤ |-pd D j (pd D true R) p*pd D true X.2.2 p| +
        |pd D true R p*pd D j (pd D true X.2.2) p| +
        |pd D j (pd D false R) p*pd D false X.2.2 p| +
        |pd D false R p*pd D j (pd D false X.2.2) p| :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ ≤ _ := by rw [neg_mul,abs_neg]; nlinarith
  rw [scalarSource_partial (uniqueDiffOn_deltaJ t₀ hδ) hR hφ hRp rfl j hp]
  have hA := mul_le_mul (hQ1 j p hp) hW (abs_nonneg _) hk0
  have hB := mul_le_mul (hQ0 p hp) hWj (abs_nonneg _) hk0
  have h := abs_add_le (pd D j (fun p => (R p)⁻¹) p *
    (-pd D true R p*pd D true X.2.2 p + pd D false R p*pd D false X.2.2 p))
    ((R p)⁻¹ * (-pd D j (pd D true R) p*pd D true X.2.2 p -
      pd D true R p*pd D j (pd D true X.2.2) p +
      pd D j (pd D false R) p*pd D false X.2.2 p +
      pd D false R p*pd D j (pd D false X.2.2) p))
  simp only [abs_mul] at h
  have hinner : k*(2*k*(Tr+Tp)) ≤ 2*k^2*T := by nlinarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*k^2)]
  nlinarith

end CriticalCollapse.Znorm186
