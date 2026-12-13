module

public import CriticalCollapse.Proofs.B0ChainA.CurveSolution
public import CriticalCollapse.Proofs.B0ChainA.In41Bridge
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.RegionIIRect

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0x287 Elem
open scoped ContDiff

/-- Graph node B0-SOL#glue-across-C (BRANCH-ZERO L.114-144,
L.393-398): conditional physical export from the COMPLETE selected IN31 and
IN41 source conclusions. IN41 retains both charts, C1 matching, all six
continuity clauses, every listed quantitative row, improved A4 and the H1
ansatz/energy data. The source coefficient is fixed before u_in. The proof
projects only the needed clauses INTERNALLY and derives the physical collars,
nonzero slope, off-centre radius and all solved wave equations. All jets agree
on C and the same fields solve all five equations smoothly on the entire D,
including the initial edge and centre, with the inherited centre normalization.
The only missing producer is the named full IN41 conclusion. -/
theorem b0Sol_glue_across_C_of_inputs (n : ℕ) (_hn : 4 ≤ n)
    (Λ C_I : ℝ) (hΛ : Λ < 0) (hC : 0 < C_I)
    (uIn : ℝ) (huIn : uIn < 0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1)
    (ΩI rI φI ΩII rII φII ΩV rV φV : ℝ × ℝ → ℝ)
    (hB0In31 : let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI ΩI rI φI) ∧
      ContDiffOn ℝ ∞ ΩI RI ∧ ContDiffOn ℝ ∞ rI RI ∧ ContDiffOn ℝ ∞ φI RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) ΩI rI φI ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI rI p = -(1/2) ∧
        hawkingMass Λ RI ΩI rI p = 0))
    (hB0In41 : let RI := B0.regionI n Λ uIn;
      let R := B0.regionII n Λ uIn;
      let RV := toUV n '' R;
      let q := b0c n ^ 2;
      let N : ℝ := n;
      let l : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p);
      let dU := partialU RV;
      let dV := partialV RV;
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n));
      let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
      let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φII,fun p => Real.log (ΩII p),rII];
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (rI (uCurve (b0c n) Λ v,v)) *
          partialV RI φI (uCurve (b0c n) Λ v,v) /
          partialV RI rI (uCurve (b0c n) Λ v,v);
      let φC : ℝ → ℝ := fun u => φI (u,b0vC n Λ u);
      let φa := phiA (b0c n) Λ θC φC;
      let ψ : ℝ × ℝ → ℝ := fun p => φV p - φa (p.1,-|p.2|^(2*n));
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R ΩII rII φII) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RV ΩV rV φV) ∧
      (∀ p ∈ R,
        ΩV (toUV n p) = 2*N* |b0Vchart n p.2|^(2*N-1)*ΩII p ∧
        rV (toUV n p) = rII p ∧ φV (toUV n p) = φII p) ∧
      (∀ i, ∀ u ∈ Ico uIn 0,
        X1 i (u,b0vC n Λ u) = X2 i (u,b0vC n Λ u) ∧
        partialU RI (X1 i) (u,b0vC n Λ u) = partialU R (X2 i) (u,b0vC n Λ u) ∧
        partialV RI (X1 i) (u,b0vC n Λ u) = partialV R (X2 i) (u,b0vC n Λ u)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j φV) ∧
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j l)) ∧
      (∀ p ∈ RV,
        C_I⁻¹* |p.1| ≤ rV p ∧ rV p ≤ C_I* |p.1| ∧
        C_I⁻¹*(|p.1|^(q+2)+|p.2|^(2*N-1)) ≤ dV rV p ∧
        dV rV p ≤ C_I*(|p.1|^(q+2)+|p.2|^(2*N-1)) ∧
        C_I⁻¹* |p.1|^q ≤ ΩV p ∧ ΩV p ≤ C_I* |p.1|^q ∧
        |dU φV p-b0c n/(|p.1|)| ≤ C_I* |p.1|^(1-b0alpha n) ∧
        |dU l p| ≤ C_I* |p.1|^(-1 : ℝ) ∧
        |rV p - -p.1/2| ≤ C_I* |p.1|^(q+2) ∧
        |dU rV p+1/2| ≤ C_I* |p.1|^2 ∧
        |dU (dU rV) p| ≤ C_I* |p.1| ∧
        |dU (dU (dV rV)) p| ≤ C_I* |p.1|^q ∧
        |dV φV p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φV) p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ C_I * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV rV) p| ≤ C_I * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C_I * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ C_I * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ C_I * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ C_I * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV rV))) p| ≤ C_I * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3))) ∧
      (∀ p ∈ R,
        |partialV R rII p - dvRA (b0c n) Λ p| ≤
          C_I*(|dvRA (b0c n) Λ p| * |p.1|^(2-b0alpha n))) ∧
      (∀ p ∈ R,
        |φa p-(-b0c n*Real.log (-p.1)+2*b0c n*Real.log 2)| ≤
          C_I* |p.1|^(2-b0alpha n)) ∧
      EqOn φa φII (B0.curveC n Λ uIn) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n (b0c n) Λ uIn p.1 p.2;
        let ψV := partialV E ψ;
        (∫ W in b0VC n Λ p.1..p.2, ψV (p.1,W)^2) +
          (∫ u in p.1..uC p.2, ∫ W in b0VC n Λ u..p.2,
            |u|⁻¹*ψV (u,W)^2) ≤
          |p.1|^(2+(4*N-1)/(8*N^2)))) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω ΩI (B0.regionI n Λ uIn) ∧ EqOn r rI (B0.regionI n Λ uIn) ∧
        EqOn φ φI (B0.regionI n Λ uIn)) ∧
      (EqOn Ω ΩII (B0.regionII n Λ uIn) ∧ EqOn r rII (B0.regionII n Λ uIn) ∧
        EqOn φ φII (B0.regionII n Λ uIn)) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (b0D uIn) Ω r φ) ∧
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ ∧
      (∀ u ∈ Ico uIn 0,
        r (u,u) = 0 ∧ partialU (b0D uIn) r (u,u) = -(1/2) ∧
        hawkingMass Λ (b0D uIn) Ω r (u,u) = 0) ∧
      (let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φI,fun p => Real.log (ΩI p),rI];
       let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φII,fun p => Real.log (ΩII p),rII];
       ∀ i, ∀ u ∈ Ico uIn 0, ∀ j : ℕ,
         iteratedFDerivWithin ℝ j (X1 i) (B0.regionI n Λ uIn) (u,b0vC n Λ u) =
           iteratedFDerivWithin ℝ j (X2 i) (B0.regionII n Λ uIn) (u,b0vC n Λ u)) := by
  dsimp only at hB0In31 hB0In41
  obtain ⟨hsI,_,_,_,hcI,_,_⟩ := hB0In31
  obtain ⟨hsII,_,hchart,hmatch,_,hrows,_⟩ := hB0In41
  have hposII : ∀ p ∈ B0.regionII n Λ uIn, 0 < rII p := by
    intro p hp
    have hh := (hrows (toUV n p) (mem_image_of_mem _ hp)).1
    have hu0 : p.1 < 0 := hp.2.1
    have hp0 : 0 < C_I⁻¹* |p.1| := mul_pos (inv_pos.mpr hC) (abs_pos.mpr hu0.ne)
    rw [(hchart p hp).2.1] at hh
    exact hp0.trans_le hh
  obtain ⟨Ω,r,φ,heI,heII,hs,hc,hg⟩ :=
    glue_physical_solution hΛ huIn hP1 hsI hsII hcI hposII hmatch
  refine ⟨Ω,r,φ,heI,heII,hs,hc,hg,?_⟩
  let RI := B0.regionI n Λ uIn
  let RII := B0.regionII n Λ uIn
  have hUnion : RI ∪ RII = b0D uIn := regionI_union_regionII hΛ (glue_curve_gap hΛ huIn hP1)
  have hRI : RI ⊆ b0D uIn := by rw [← hUnion]; exact subset_union_left
  have hRII : RII ⊆ b0D uIn := by rw [← hUnion]; exact subset_union_right
  let X : Fin 3 → ℝ × ℝ → ℝ := ![φ,fun p => Real.log (Ω p),r]
  have hreg : ∀ (i : Fin 3) (j : ℕ), ContDiffOn ℝ j (X i) (b0D uIn) := by
    intro i j
    have hh := hs (max 3 j) (by omega)
    fin_cases i
    · exact hh.2.2.2.2.1.of_le (by exact_mod_cast (le_max_right 3 j))
    · exact (hh.2.2.1.of_le (by exact_mod_cast (le_max_right 3 j))).log
        (fun p hp => (hh.2.2.2.2.2.1 p hp).ne')
    · exact hh.2.2.2.1.of_le (by exact_mod_cast (show j ≤ max 3 j+1 by omega))
  have he1 : ∀ i, EqOn (X i) (![φI,fun p => Real.log (ΩI p),rI] i) RI := by
    intro i
    fin_cases i
    · exact heI.2.2
    · exact fun p hp => congrArg Real.log (heI.1 hp)
    · exact heI.2.1
  have he2 : ∀ i, EqOn (X i) (![φII,fun p => Real.log (ΩII p),rII] i) RII := by
    intro i
    fin_cases i
    · exact heII.2.2
    · exact fun p hp => congrArg Real.log (heII.1 hp)
    · exact heII.2.1
  dsimp only
  intro i u hu j
  have hpI : (u,b0vC n Λ u) ∈ RI :=
    ⟨hu.1,hu.2,(glue_curve_gap hΛ huIn hP1 u hu).le,le_rfl⟩
  have hpII : (u,b0vC n Λ u) ∈ RII :=
    ⟨hu.1,hu.2,le_rfl,b0vC_neg n hΛ hu.2⟩
  rw [← iteratedFDerivWithin_congr (he1 i) hpI j,
    ← iteratedFDerivWithin_congr (he2 i) hpII j]
  exact (iteratedFDerivWithin_subset hRI (hsI 3 (by norm_num)).2.1
    (hs 3 (by norm_num)).2.1 (hreg i j) hpI).trans
    (iteratedFDerivWithin_subset hRII (hsII 3 (by norm_num)).2.1
      (hs 3 (by norm_num)).2.1 (hreg i j) hpII).symm

end CriticalCollapse.B0ChainA
