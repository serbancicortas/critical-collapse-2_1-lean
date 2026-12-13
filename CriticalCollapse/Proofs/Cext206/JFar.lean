module

public import CriticalCollapse.Proofs.CextO3.JOpenGeometry
public import CriticalCollapse.Proofs.CextO2.EdgeData

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO CextO2 CextO3 BdBondi CtxHol ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open: the six
actual far-rectangle edge Hölder seminorms are finite, from the initial Y
datum and the old triangle's top₂ bound. The upper edge may pass beyond τ. -/
theorem jOpenFar_edgeTwo_finite {Λ R a α K M τ η ε' : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (haR : a ≤ 2*R)
    (hτ : τ ∈ Ioo 0 a) (hη : 0 < η) (hητ : η ≤ τ)
    (hε : 0 < ε') (hend : τ+ε' < a)
    (hfin : truncatedTopTwo α τ Ω r φ < ⊤) :
    edgeTwo α 0 (τ-η+η/4) (τ-η/2) (τ+ε') Ω r φ < ⊤ := by
  let C := (truncatedTopTwo α τ Ω r φ).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hTop : topTwo α (rhoTDomain (centreTriangle 0 τ))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) ≤
      ENNReal.ofReal C := by
    exact le_of_eq (ENNReal.ofReal_toReal hfin.ne).symm
  have hu : (0:ℝ) < τ-η+η/4 := by linarith
  have hv : τ-η/2 < τ+ε' := by linarith
  have hgap : τ-η+η/4+η/4 ≤ τ-η/2 := by linarith
  have hOldφ := ctxStrip_oldScalarEdge hdev hfill hτ (by linarith : 0 ≤ α)
    hα.2.le (by positivity : 0 < η/4) hC le_rfl hu hgap (by linarith) hTop
  have hOldω := ctxStrip_oldLogLapseEdge hdev hfill hτ hα.1.le hC le_rfl hu
    (by linarith : τ-η+η/4 ≤ τ-η/2) (by linarith) hTop
  have hOldr := ctxStrip_oldRadiusEdge hdev hfill hτ hα.1.le hC le_rfl hu
    (by linarith : τ-η+η/4 ≤ τ-η/2) (by linarith) hTop
  have hConeφ := (ctxStrip_coneScalarEdge hdev hd hNorm (by linarith : 0 ≤ α)
    hα.2.le hM (by positivity : 0 < η/4) (by linarith : η/4 ≤ τ-η/2) hv
    (hend.le.trans haR)).2
  have hConeω := ctxStrip_coneLogLapseHolder (β := α-1/2) hdev hb hd hNorm
    (by linarith : 0 ≤ α) hα.2.le (by linarith) hM (by positivity : 0 < η/4)
    (by linarith : η/4 ≤ τ-η/2) hv (hend.le.trans haR) hend.le
  have hConer := (ctxStrip_coneRadiusEdge hdev (by linarith : 0 ≤ τ-η/2)
    hv (hend.le.trans haR) (α-1/2)).2.2
  unfold edgeTwo
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨hOldφ.trans_lt ENNReal.ofReal_lt_top,hConeφ.trans_lt ENNReal.ofReal_lt_top⟩,
      hOldω.trans_lt ENNReal.ofReal_lt_top⟩,hConeω.trans_lt ENNReal.ofReal_lt_top⟩,
      hOldr.trans_lt ENNReal.ofReal_lt_top⟩,by rw [hConer]; exact ENNReal.zero_lt_top⟩

/-- Graph node GT-CT-PERS-L#J-open: HOL
supplies finite top₂ on the entire actual far rectangle. Every analytic
edge and lower-order input is discharged from the source hypotheses. -/
theorem jOpenFar_topTwo_finite {Λ R a α K M τ η ε' : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (haR : a ≤ 2*R)
    (hτ : τ ∈ Ioo 0 a) (hη : 0 < η) (hητ : η ≤ τ)
    (hε : 0 < ε') (hend : τ+ε' < a)
    (hfin : truncatedTopTwo α τ Ω r φ < ⊤) :
    topTwo α (rhoTDomain (jOpenFar τ η ε'))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤ := by
  let Q := jOpenFar τ η ε'
  have ha : 0 < a := hτ.1.trans hτ.2
  have hu : (0:ℝ) < τ-η+η/4 := by linarith
  have hv : τ-η/2 < τ+ε' := by linarith
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hQD : Q ⊆ D := jOpenFar_subset_development hfill hη.le hend
  have hsub : Q ⊆ lowerRegion a D := by
    intro p hp
    have ht := jOpenFar_subset_triangle hη.le hp
    exact ⟨ht.1,ht.2.1,ht.2.2.trans hend.le,hQD hp⟩
  have hsol := Model2.isDoubleNullSolution_mono hdev.2.2.2.2.2.1 hQD hQ
  have hK : 0 < K := by
    have h := ctxPersStep0_one_le_K hdev ha.le hb
    linarith
  have hbase := ctxPersStep0_holBaseBounds hdev hb hsub hQ
    (fun p hp => jOpenFar_separation hp)
  obtain ⟨C₁,C₂,hC₁,hC₂,hH⟩ := (ctxHol |Λ| ((η/4)/K) (holBaseSize K a |Λ|)
    (div_pos (by positivity) hK)).2 (2*a) (by positivity)
  have hEq : Icc (0:ℝ) (0+(τ-η+η/4)) ×ˢ
      Icc (τ-η/2) (τ-η/2+(ε'+η/2)) = Q := by
    simp only [zero_add,show τ-η/2+(ε'+η/2)=τ+ε' by ring,Q,jOpenFar]
  have hh := hH Λ le_rfl α hα.1 hα.2 0 (τ-η/2) (τ-η+η/4) (ε'+η/2)
    hu (by positivity) (by linarith) Ω r φ
  dsimp only at hh
  rw [hEq] at hh
  have hh' := hh hsol hbase
  simp only [zero_add,show τ-η/2+(ε'+η/2)=τ+ε' by ring] at hh'
  have hSfin := ctxHol_edgeTwoSup_finite hu hv hsol
  have hEfin := jOpenFar_edgeTwo_finite hdev hfill hb hd hNorm hα hM haR hτ hη hητ hε hend hfin
  have hS : interiorTwoSup Q Ω r φ < ⊤ := hh'.2.1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨by simp,hSfin⟩))
  have hHfin : interiorHolder 2 α Q Ω r φ < ⊤ := hh'.2.2.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨by simp,hSfin⟩,hEfin⟩))
  have hbox : ∀ x ∈ rhoTDomain Q, 0 ≤ x.1 ∧ x.1 ≤ a ∧ 0 ≤ x.2 ∧ x.2 ≤ a := by
    intro x hx
    have ht := jOpenFar_subset_triangle hη.le hx
    change 0 ≤ x.2-x.1 ∧ x.2-x.1 ≤ x.2+x.1 ∧ x.2+x.1 ≤ τ+ε' at ht
    exact ⟨by linarith [ht.2.1],by linarith [ht.1,ht.2.2],
      by linarith [ht.1,ht.2.1],by linarith [ht.1,ht.2.2]⟩
  have hdiam : ∀ x ∈ rhoTDomain Q, ∀ y ∈ rhoTDomain Q, zDist x y ≤ 2*a := by
    intro x hx y hy
    have hx' := hbox x hx
    have hy' := hbox y hy
    apply (zDist_le_twice_dist x y).trans
    apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  exact (topTwo_le_hol hdiam (fun x hx => (hbox x hx).2.1)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hS,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hHfin⟩)

end CriticalCollapse.Cext206
