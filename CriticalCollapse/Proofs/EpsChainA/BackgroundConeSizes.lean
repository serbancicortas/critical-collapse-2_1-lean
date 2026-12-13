module

public import CriticalCollapse.Proofs.B0ChainA.ConsumedIn41
public import CriticalCollapse.Proofs.MgEndA.GammaExterior

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set Filter Topology B0 B0x287 Elem

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-exterior
(source L2303, L2353–2354), source cone geometry. Every negative-V point
between the actual matching curve and zero belongs to the image Region II;
the endpoint VC is included, and no point outside the source chart is used. -/
theorem negativeCone_mem_regionII
    {n : ℕ} (hn : 1 ≤ n) {Λ uIn a V : ℝ} (hΛ : Λ < 0)
    (ha : a ∈ Ico uIn 0) (hV : V ∈ Ico (b0VC n Λ a) 0) :
    (a,V) ∈ toUV n '' B0.regionII n Λ uIn := by
  have hvc : b0vC n Λ a < 0 := by
    unfold b0vC
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (b0K_pos n hΛ))
      (Real.rpow_pos_of_pos (abs_pos.mpr ha.2.ne) _)
  have hinv : b0vOfV n V < 0 := b0vOfV_neg hV.2
  have hv : b0vC n Λ a ≤ b0vOfV n V := by
    apply (b0Vchart_le_iff hn hvc hinv).mp
    simpa only [b0VC,b0Vchart_b0vOfV hn hV.2] using hV.1
  refine ⟨(a,b0vOfV n V),⟨ha.1,ha.2,hv,hinv⟩,?_⟩
  simp only [toUV,b0Vchart_b0vOfV hn hV.2]

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-exterior
(source L2353–2354), the quantitative background input on the WHOLE cone
from the COMPLETE B0-IN41 and B0-IN51 source conclusions. The proof uses
Region II for V<0 and exterior rows for V≥0, including V=0. All unrelated
predecessor clauses are retained and projected only inside the proof.
The bound's coefficient is the prescribed max(C_I,CE), independent of a. -/
theorem backgroundCone_sizes_of_fullInputs
    (n : ℕ) (hn : 4 ≤ n) (Λ C_I CE κ uIn a V0 : ℝ)
    (hΛ : Λ < 0) (hCI : 0 < C_I)
    (ha : a ∈ Ico uIn 0)
    (ΩI rI φI ΩII rII φII ΩV rV φV Ωminus rminus φminus : ℝ × ℝ → ℝ)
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
          |p.1|^(2+(4*N-1)/(8*N^2))))
    (hB0In51 :
      IsDoubleNullSolution 3 Λ (Ico uIn 0 ×ˢ Icc 0 V0) ΩV rV φV ∧
      (∀ u ∈ Ico uIn 0,
        ΩV (u, 0) = Ωminus (u, 0) ∧ rV (u, 0) = rminus (u, 0) ∧ φV (u, 0) = φminus (u, 0)) ∧
      (∀ p ∈ (Ico uIn 0 ×ˢ Icc 0 V0),
            CE⁻¹ * |Real.log (-p.1)| ≤ |φV p| ∧ |φV p| ≤ CE * |Real.log (-p.1)| ∧
            CE⁻¹ * |p.1|⁻¹ ≤ |partialU (Ico uIn 0 ×ˢ Icc 0 V0) φV p| ∧ |partialU (Ico uIn 0 ×ˢ Icc 0 V0) φV p| ≤ CE * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] φV) p| ≤ CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) φV))) p| ≤
                CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1)) ∧
            |rV p - -p.1 / 2| ≤ CE * |p.1| ^ ((b0c n) ^ 2 + 2) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) rV p + 1 / 2| ≤ CE * |p.1| ^ ((b0c n) ^ 2 + 1) ∧
            |partialV (Ico uIn 0 ×ˢ Icc 0 V0) rV p - κ / 2 * |p.1| ^ ((b0c n) ^ 2 + 2)| ≤
              CE * (|p.1| ^ ((b0c n) ^ 2 + 2) * |p.1| ^ (2 - (b0alpha n))) ∧
            (∀ i : ℕ, i ≤ 3 + 1 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[i] rV) p| ≤ CE * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1) + 1)) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) rV p| ≤ CE ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[i - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) rV))) p| ≤
                CE * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            CE⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ ΩV p ∧ ΩV p ≤ CE * |p.1| ^ ((b0c n) ^ 2) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) ΩV p| ≤ CE * |p.1| ^ ((b0c n) ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] (fun q => Real.log (ΩV q))) p| ≤ CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) (fun q => Real.log (ΩV q))))) p| ≤
                CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1)))) :
    ∀ V ∈ Icc (b0VC n Λ a) V0,
      |rV (a,V)| ≤ max C_I CE*|a| ∧
      ΩV (a,V) ≤ max C_I CE*|a|^(b0c n^2) := by
  dsimp only at hB0In41
  obtain ⟨_sII,_sV,_chart,_match,_cont,rows,_rest⟩ := hB0In41
  intro V hV
  by_cases hneg : V < 0
  · have hp := negativeCone_mem_regionII (by omega : 1 ≤ n) hΛ ha ⟨hV.1,hneg⟩
    obtain ⟨rLo,rHi,_vLo,_vHi,_oLo,oHi,_other⟩ := rows (a,V) hp
    have hr : 0 ≤ rV (a,V) := (mul_nonneg (inv_pos.mpr hCI).le (abs_nonneg a)).trans rLo
    refine ⟨?_,?_⟩
    · rw [abs_of_nonneg hr]
      exact rHi.trans (mul_le_mul_of_nonneg_right (le_max_left C_I CE) (abs_nonneg a))
    · exact oHi.trans (mul_le_mul_of_nonneg_right (le_max_left C_I CE)
        (Real.rpow_nonneg (abs_nonneg a) _))
  · have hp : (a,V) ∈ Ico uIn 0 ×ˢ Icc 0 V0 := ⟨ha,⟨le_of_not_gt hneg,hV.2⟩⟩
    obtain ⟨_pLo,_pHi,_uLo,_uHi,_v,_uv,_r0,_ru,_rv,hr,_ru0,_ruv,_oLo,oHi,_other⟩ :=
      hB0In51.2.2 (a,V) hp
    have hr0 : |rV (a,V)| ≤ CE*|a| := by
      simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
        using hr 0 (by omega)
    exact ⟨hr0.trans (mul_le_mul_of_nonneg_right (le_max_right C_I CE) (abs_nonneg a)),
      oHi.trans (mul_le_mul_of_nonneg_right (le_max_right C_I CE)
        (Real.rpow_nonneg (abs_nonneg a) _))⟩

end CriticalCollapse.EpsChainA
