module

public import CriticalCollapse.Proofs.Defs146.Axc2bGeometry
public import CriticalCollapse.Proofs.Inv.FieldClasses

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Ode4 Bnc04b Bnc04c Bnc04d

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.806): the source
coordinate C3 norm is finite on a compact closed C3 domain. This derives
its boundedness from regularity rather than adding it as a premise. -/
theorem gtCtAxc2b_c3Norm_bdd {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hD : UniqueDiffOn ℝ D) {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r D) :
    BddAbove (Inv.fieldCkSet 3 D r) := by
  have hb : ∀ n : Fin 4, ∃ C : ℝ, ∀ p ∈ D,
      ‖iteratedFDerivWithin ℝ n.val r D p‖ ≤ C := by
    intro n
    apply hc.exists_bound_of_continuousOn
    exact hr.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast Nat.le_of_lt_succ n.isLt) hD
  choose C hC using hb
  let B := ∑ n : Fin 4, |C n|
  refine ⟨B,?_⟩
  rintro z ⟨n,hn,d,p,hp,rfl⟩
  have hn4 : n < 4 := by omega
  have hsum : C ⟨n,hn4⟩ ≤ B := by
    apply (le_abs_self _).trans
    exact Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ (⟨n,hn4⟩ : Fin 4))
  have hdirs : ∀ i : Fin 2, ‖Inv.coordDir i‖ = 1 := by
    intro i
    fin_cases i <;> simp [Inv.coordDir]
  rw [← Real.norm_eq_abs]
  change ‖iteratedFDerivWithin ℝ n r D p (fun i => Inv.coordDir (d i))‖ ≤ B
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ n r D p‖ * ∏ i, ‖Inv.coordDir (d i)‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDerivWithin ℝ n r D p‖ := by simp only [hdirs,Finset.prod_const_one,mul_one]
    _ ≤ B := (hC ⟨n,hn4⟩ p hp).trans hsum

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.806): the standard
coordinate C3 norm bounds every actual second directional coordinate jet. -/
theorem gtCtAxc2b_secondJet_le_c3Norm {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hD : UniqueDiffOn ℝ D) {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (i j : Fin 2) :
    |jetPartial D (Inv.coordDir i) (jetPartial D (Inv.coordDir j) r) p| ≤
      Inv.fieldCkNorm 3 D r := by
  let d : Fin 2 → Fin 2 := ![i,j]
  have he : Inv.fieldPartial 2 D r p d =
      jetPartial D (Inv.coordDir i) (jetPartial D (Inv.coordDir j) r) p := by
    rw [jetPartial_second_eq (hr.of_le (by norm_num)) hD hp]
    unfold Inv.fieldPartial
    rw [iteratedFDerivWithin_two_apply r hD hp]
    rfl
  rw [← he]
  exact le_csSup (gtCtAxc2b_c3Norm_bdd hc hD hr) ⟨2,by omega,d,p,hp,rfl⟩

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.806): both first
slope derivative maps have norm at most twice the standard coordinate C3 norm. -/
theorem gtCtAxc2b_slope_derivative_norm {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hD : UniqueDiffOn ℝ D) {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    ‖fderivWithin ℝ (partialU D r) D p‖ ≤ 2*Inv.fieldCkNorm 3 D r ∧
    ‖fderivWithin ℝ (partialV D r) D p‖ ≤ 2*Inv.fieldCkNorm 3 D r := by
  have h00 := gtCtAxc2b_secondJet_le_c3Norm hc hD hr hp 0 0
  have h10 := gtCtAxc2b_secondJet_le_c3Norm hc hD hr hp 1 0
  have h01 := gtCtAxc2b_secondJet_le_c3Norm hc hD hr hp 0 1
  have h11 := gtCtAxc2b_secondJet_le_c3Norm hc hD hr hp 1 1
  simp [Inv.coordDir] at h00 h10 h01 h11
  have hnorm (f : ℝ × ℝ → ℝ) :
      ‖fderivWithin ℝ f D p‖ ≤ |partialU D f p|+|partialV D f p| := by
    rw [Calc.fderivWithin_eq_partials]
    calc
      _ ≤ ‖partialU D f p • ContinuousLinearMap.fst ℝ ℝ ℝ‖+
          ‖partialV D f p • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ = _ := by simp [norm_smul,Real.norm_eq_abs]
  constructor
  · have hh := hnorm (partialU D r)
    change |partialU D (partialU D r) p| ≤ _ at h00
    change |partialV D (partialU D r) p| ≤ _ at h10
    linarith
  · have hh := hnorm (partialV D r)
    change |partialU D (partialV D r) p| ≤ _ at h01
    change |partialV D (partialV D r) p| ≤ _ at h11
    linarith

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.761,L.806):
the relative slope oscillation on a smaller quadrant is controlled by the
standard C3 norm on the original fixed quadrant. -/
theorem gtCtAxc2b_slope_bound_c3Norm {uEdge H a : ℝ} (hH : 0 < H)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge H))
    (hU : partialU (bncQuadrant uEdge H) r (uEdge,uEdge) = -a)
    (hV : partialV (bncQuadrant uEdge H) r (uEdge,uEdge) = a)
    {η : ℝ} (hη : 0 < η) (hηH : η ≤ H) {p : ℝ × ℝ} (hp : p ∈ bncQuadrant uEdge η) :
    |-partialU (bncQuadrant uEdge η) r p-a| ≤ (2*Inv.fieldCkNorm 3 (bncQuadrant uEdge H) r)*η ∧
    |partialV (bncQuadrant uEdge η) r p-a| ≤ (2*Inv.fieldCkNorm 3 (bncQuadrant uEdge H) r)*η := by
  let K := 2*Inv.fieldCkNorm 3 (bncQuadrant uEdge H) r
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (Inv.fieldCkNorm_nonneg _ _ _)
  have hD := (bnc0904_closed_calculus uEdge hH).1
  have hc := (bnc0904_closed_calculus uEdge hH).2
  have hsub : bncQuadrant uEdge η ⊆ bncQuadrant uEdge H := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1],hq.1.2⟩,⟨hq.2.1,by linarith [hq.2.2]⟩⟩
  have hS := (bnc0904_closed_calculus uEdge hη).1
  have eU := bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num)) (1,0) hp
  have eV := bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num)) (0,1) hp
  change partialU (bncQuadrant uEdge η) r p = partialU (bncQuadrant uEdge H) r p at eU
  change partialV (bncQuadrant uEdge η) r p = partialV (bncQuadrant uEdge H) r p at eV
  have hcorner : (uEdge,uEdge) ∈ bncQuadrant uEdge H :=
    ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
  have hconv : Convex ℝ (bncQuadrant uEdge H) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hu := hconv.norm_image_sub_le_of_norm_fderivWithin_le
    ((Calc.contDiffOn_partialU hD hr).differentiableOn (by norm_num))
    (fun q hq => (gtCtAxc2b_slope_derivative_norm hc hD hr hq).1) hcorner (hsub hp)
  have hv := hconv.norm_image_sub_le_of_norm_fderivWithin_le
    ((Calc.contDiffOn_partialV hD hr).differentiableOn (by norm_num))
    (fun q hq => (gtCtAxc2b_slope_derivative_norm hc hD hr hq).2) hcorner (hsub hp)
  have hdist : ‖p-(uEdge,uEdge)‖ ≤ η := by
    rw [Prod.norm_def]
    change max ‖p.1-uEdge‖ ‖p.2-uEdge‖ ≤ η
    rw [max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
    constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith [hp.1.1,hp.1.2,hp.2.1,hp.2.2]
  rw [hU,Real.norm_eq_abs] at hu
  rw [hV,Real.norm_eq_abs] at hv
  have hmul := mul_le_mul_of_nonneg_left hdist hK
  rw [eU,eV]
  constructor
  · have he : -partialU (bncQuadrant uEdge H) r p-a =
        -(partialU (bncQuadrant uEdge H) r p- -a) := by ring
    rw [he,abs_neg]
    exact hu.trans hmul
  · exact hv.trans hmul

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.806), quantitative
localization: one explicit cutoff depends on the source C3 norm, the positive
corner slope from the C1 step, and its original size H. The displayed operator
bound retains the explicit inverse-slope dependence of this comparison proof. -/
theorem gtCtAxc2b_c3Norm_cutoff {uEdge H a : ℝ} (hH : 0 < H) (ha : 0 < a)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge H))
    (hr0 : r (uEdge,uEdge)=0)
    (hU : partialU (bncQuadrant uEdge H) r (uEdge,uEdge) = -a)
    (hV : partialV (bncQuadrant uEdge H) r (uEdge,uEdge) = a) :
    let N := Inv.fieldCkNorm 3 (bncQuadrant uEdge H) r
    let δ := min H (axc2bEta2 a (2*N))
    0 < δ ∧ δ ≤ H ∧ ∀ (η : ℝ) (hη : 0 < η), η ≤ δ →
      ∃ g : CornerGeometry uEdge η r (a*(1-2*N*η/a)) (a*(1+2*N*η/a)),
        ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
          (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))‖ ≤
          Ready141.gtCtAxc2bFlatFactor*(1+(104*N/a)*η) ∧
        ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
          (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))‖ < 1/2 := by
  let N := Inv.fieldCkNorm 3 (bncQuadrant uEdge H) r
  let K := 2*N
  let δ := min H (axc2bEta2 a K)
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (Inv.fieldCkNorm_nonneg _ _ _)
  have hδ : 0 < δ := lt_min hH (div_pos ha (by positivity))
  refine ⟨hδ,min_le_left _ _,?_⟩
  intro η hη hηδ
  have hηH : η ≤ H := hηδ.trans (min_le_left _ _)
  have hη2 : η ≤ axc2bEta2 a K := hηδ.trans (min_le_right _ _)
  obtain ⟨_,hθ0,hθ,hsmall⟩ := gtCtAxc2b_cutoff ha hK hη.le hη2
  have hsub : bncQuadrant uEdge η ⊆ bncQuadrant uEdge H := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  have hm : 0 < a*(1-K*η/a) := mul_pos ha (by linarith)
  have hg : CornerGeometry uEdge η r (a*(1-K*η/a)) (a*(1+K*η/a)) := by
    refine ⟨hr.mono hsub,hr0,hm,?_⟩
    intro p hp
    obtain ⟨hu,hv⟩ := gtCtAxc2b_slope_bound_c3Norm hH hr hU hV hη hηH hp
    have hlo : a*(1-K*η/a)=a-K*η := by field_simp
    have hhi : a*(1+K*η/a)=a+K*η := by field_simp
    rw [hlo,hhi]
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
    obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hnorm := gtCtAxc2b_twoStep_perturbation hη ha hg hθ0 (by linarith)
  have hcoef : 1+52*(K*η/a)=1+(104*N/a)*η := by dsimp [K]; ring
  refine ⟨hg,?_,hnorm.trans_lt hsmall⟩
  simpa only [hcoef] using hnorm

end CriticalCollapse.Defs146
