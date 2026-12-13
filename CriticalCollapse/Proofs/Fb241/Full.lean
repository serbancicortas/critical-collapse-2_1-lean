module

public import CriticalCollapse.Proofs.Fb241.Preliminary
public import CriticalCollapse.Proofs.Fb241.LrSolutions

@[expose] public section
namespace CriticalCollapse.Fb241
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#preliminary-aux-estimates
(source L2062–2072): the full direct conjunction P1–P4 and FB
under the source A1–A2 assumptions on Q. LR1–LR2, the seven-term forcing
estimate, collar positivity and all domain-calculus facts are proved inside
the argument. The source H3,H4,H9 characteristic estimates are explicit.
Constants and threshold precede epsilon, both deltas, fields and Q. -/
theorem mainPropositionAuxiliaryExteriorRegion_preliminaryAuxEstimates
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n^2+1
    ∃ C_PA U : ℝ, 0 < C_PA ∧ 0 < U ∧ U ≤ 1/2 ∧
      ∀ uIn ε : ℝ, 0 < ε → ε < -uIn → |uIn| ≤ U →
      ∀ T S : ℝ, 0 < T → T ≤ 1 → 0 < S →
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
      IsDoubleNullSolution k Λ B Ω2 r φ →
      (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV B)^[j] φ) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
      (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
        |Cm232.mixedV (Icc uIn (-ε)) B j φ (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1)) →
      (∀ u ∈ Icc uIn (-ε), |r (u,0)+u/2| ≤ C_H*|u|^(w+1)) →
      (∀ u ∈ Icc uIn (-ε), |partialU B r (u,0)+1/2| ≤ C_H*|u|^w) →
      (∀ u ∈ Icc uIn (-ε),
        |partialV B r (u,0)-(κ/2)*|u|^(w+1)| ≤
          C_H*|u|^(w+1)*|u|^(2-Elem.b0alpha n)) →
      (∀ u ∈ Icc uIn (-ε), ∀ i ≤ k,
        |((partialV B)^[i] r) (u,0)| ≤ C_H*|u|^((i:ℝ)*w+1)) →
      (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
        |partialU B ((partialV B)^[j] r) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
      (∀ u ∈ Icc uIn (-ε),
        C_H⁻¹*|u|^(w-1) ≤ Ω2 (u,0) ∧ Ω2 (u,0) ≤ C_H*|u|^(w-1)) →
      (∀ u ∈ Icc uIn (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV B)^[j] (fun p => Real.log (Ω2 p))) (u,0)| ≤
          C_H*|u|^((j:ℝ)*w)) →
      ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
      y 0 = r (-ε,0) →
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε r 1 →
      ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S Ω2 r φ y,
      ∀ δ₁ δ₂ : ℝ, 1 < δ₁ → δ₁ < δ₂ → δ₂ < w →
      ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, (u,V) ∈ m.domain) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V) -
          ((partialV B)^[i+1] r) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁)) →
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V) -
          ((partialV B)^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
            V*|u|^((i:ℝ)*w+δ₂)) →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
        |partialV m.domain m.radius (u,V)-(κ/2)*|u|^(w+1)| ≤
          C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
        |m.radius (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
        |u|/4 ≤ m.radius (u,V) ∧ m.radius (u,V) ≤ |u| ∧
        (∀ i ≤ k-1,
          |((partialV m.domain)^[i+1] m.radius) (u,V)| ≤
            C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
          |((partialV m.domain)^[i] m.radius) (u,V)-((partialV B)^[i] r) (u,0)| ≤
            C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
        (C_PA⁻¹*|u|^(w-1) ≤ m.lapse (u,V) ∧
          m.lapse (u,V) ≤ C_PA*|u|^(w-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
          |((partialV m.domain)^[j] (fun p => Real.log (m.lapse p))) (u,V)| ≤
            C_PA*|u|^((j:ℝ)*w)) ∧
        |partialU m.domain m.radius (u,V)+1/2| ≤ C_PA*|u|^w ∧
        (∀ i ≤ k-1,
          |partialU m.domain ((partialV m.domain)^[i] m.radius) (u,V)-
            partialU B ((partialV B)^[i] r) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w)) ∧
        (∀ i ≤ k-1,
          |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius
            (Ren227.renormalizedScalarField k B φ m.scalar) i (u,V)| ≤
              C_PA*V*|u|^(((i:ℝ)+1)*w+δ₁-1)) := by
  dsimp only
  obtain ⟨A,U_A,hA,hUA,hUA1,hpa⟩ := Pa236.p52gPa n k hn hk Λ κ C_H hΛ hκ hCH
  let R := C_H+A+1
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hAR : A ≤ R := by dsimp [R]; linarith
  have hHR : C_H ≤ R := by dsimp [R]; linarith
  have hAHR : A+C_H ≤ R := by dsimp [R]; linarith
  obtain ⟨L,hL,hlr⟩ := p52gLr_solutions_of_radius_estimates k R hR
  obtain ⟨C,U,hC,hU,hU1,hpre⟩ :=
    mainPropositionAuxiliaryExteriorRegion_preliminaryAuxEstimates_of_lr_inputs
      n k hn hk Λ κ C_H hΛ hκ hCH L hL.le
  refine ⟨C,min U_A U,hC,lt_min hUA hU,(min_le_right _ _).trans hU1,?_⟩
  intro uIn ε hε hεin huIn T S hT hT1 hS Ω2 r φ hs h3 h4 h5 h6 h7 h8 h9 h10 h12
    y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hA1 hA2
  have huA := huIn.trans (min_le_left U_A U)
  have huU := huIn.trans (min_le_right U_A U)
  have hδPA : 2-Elem.b0alpha n ≤ δ₁ :=
    (Elem.b0Par_two_sub_alpha n hn).2.2.le.trans hδ₁.le
  have hp := hpa uIn ε hε hεin huA T S hT hT1 hS Ω2 r φ hs
    h5 h6 h7 h8 h10 h12 y hy hy0 hy1 m δ₁ δ₂ hδPA hδ₁₂ hδ₂
    a ha t ht hrect hA1 hA2
  have hab : uIn < -ε := by linarith
  have htrace := (Bt233.development_traces hs hS hy0 m).1
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < r (u,0) := by
    intro u hu
    rw [← (htrace u hu).1]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  have hLR (u : ℝ) (hu : u ∈ Icc a (-ε)) (V : ℝ) (hV : V ∈ Icc 0 t) :
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV m.domain)^[j] (fun p => Real.log (m.radius p))) (u,V)| ≤
          L*|u|^((j:ℝ)*(Elem.b0c n^2+1)) ∧
        |((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (r p))) (u,0)| ≤
          L*|u|^((j:ℝ)*(Elem.b0c n^2+1)) ∧
        |((partialV m.domain)^[j] (fun p => Real.log (m.radius p))) (u,V)-
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (r p))) (u,0)| ≤
          L*V*|u|^((j:ℝ)*(Elem.b0c n^2+1)+δ₁)) ∧
      (∀ j ≤ k-1,
        |partialU m.domain ((partialV m.domain)^[j] (fun p => Real.log (m.radius p))) (u,V)| ≤
          L*|u|^((j:ℝ)*(Elem.b0c n^2+1)-1) ∧
        |partialU (Icc uIn (-ε) ×ˢ Icc (-S) 0)
          ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (r p))) (u,0)| ≤
          L*|u|^((j:ℝ)*(Elem.b0c n^2+1)-1) ∧
        |partialU m.domain ((partialV m.domain)^[j] (fun p => Real.log (m.radius p))) (u,V)-
          partialU (Icc uIn (-ε) ×ˢ Icc (-S) 0)
            ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[j] (fun p => Real.log (r p))) (u,0)| ≤
          L*V*|u|^((j:ℝ)*(Elem.b0c n^2+1)-1+δ₁)) := by
    let w := Elem.b0c n^2+1
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    have hw : 0 < w := by dsimp [w]; positivity
    have huB : u ∈ Icc uIn (-ε) := ⟨ha.1.trans hu.1,hu.2⟩
    have hu0 : u < 0 := by linarith [hu.2]
    have huIn0 : uIn < 0 := by linarith
    have hx : 0 < |u| := abs_pos.mpr hu0.ne
    have hx1 : |u| ≤ 1 := by
      have hi := huA.trans hUA1
      rw [abs_of_neg huIn0] at hi
      rw [abs_of_neg hu0]
      linarith [huB.1]
    have hV0 : 0 ≤ V := hV.1
    have hV1 : V ≤ 1 := hV.2.trans (ht.2.trans hT1)
    have hzero : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,ht.1⟩
    obtain ⟨_hp1,_hp1b,hrlo,hrhi,hjets,_hlapse,_hlog,_hdu,hmix⟩ := hp u hu V hV
    obtain ⟨_hp01,_hp01b,hrblo,hrbhi,_hj0,_hl0,_hlog0,_hdu0,_hm0⟩ := hp u hu 0 hzero
    rw [(htrace u huB).1] at hrblo hrbhi
    have hpoint := hlr hab hT hS hs hr0 m.relativeOpen m.solution
      (fun p hp => m.positive p hp (by simp)) (hrect u hu V hV)
      w δ₁ hw (hδ₁₂.trans hδ₂).le hx hx1 hrlo hrhi hrblo hrbhi
    apply hpoint
    · intro j hj hjk
      have hj1 : j-1+1 = j := by omega
      have hcast : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast hj1
      have hh := (hjets (j-1) (by omega)).1
      rw [hj1,hcast] at hh
      exact hh.trans (by gcongr)
    · intro j _hj hjk
      exact (h8 u huB j hjk).trans (by gcongr)
    · have hh := (hjets 0 (by omega)).2
      simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_add,one_mul] at hh
      exact hh.trans (by gcongr)
    · intro j hj hjk
      have hj1 : j-1+1 = j := by omega
      have hcast : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast hj1
      have hh := hA1 u hu V hV (j-1) (by omega)
      rw [hj1,hcast] at hh
      exact hh
    · intro j hj
      have hb := h9 u huB j (hj.trans (Nat.sub_le _ _))
      have hd := hmix j hj
      have hwgt := Pa236.p52gPa_weight_absorption hx hx1 hV0 hV1 hw.le (A := (j:ℝ)*w)
      have hinc : A*V*|u|^(((j:ℝ)+1)*w) ≤ A*|u|^((j:ℝ)*w) := by
        rw [show ((j:ℝ)+1)*w = (j:ℝ)*w+w by ring]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hwgt hA.le
      calc
        _ ≤ |partialU m.domain ((partialV m.domain)^[j] m.radius) (u,V)-
              partialU B ((partialV B)^[j] r) (u,0)|+
            |partialU B ((partialV B)^[j] r) (u,0)| := by
          have he : partialU m.domain ((partialV m.domain)^[j] m.radius) (u,V) =
              (partialU m.domain ((partialV m.domain)^[j] m.radius) (u,V)-
                partialU B ((partialV B)^[j] r) (u,0))+
                partialU B ((partialV B)^[j] r) (u,0) := by ring
          conv_lhs => rw [he]
          exact abs_add_le _ _
        _ ≤ A*|u|^((j:ℝ)*w)+C_H*|u|^((j:ℝ)*w) := add_le_add (hd.trans hinc) hb
        _ ≤ R*|u|^((j:ℝ)*w) := by nlinarith [Real.rpow_nonneg (abs_nonneg u) ((j:ℝ)*w)]
    · intro j hj
      exact (h9 u huB j (hj.trans (Nat.sub_le _ _))).trans (by gcongr)
    · intro j hj
      exact (hmix j hj).trans (by gcongr)
  apply hpre uIn ε hε hεin huU T S hT hT1 hS Ω2 r φ hs
    h3 h4 h5 h6 h7 h8 h10 h12 y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hA1 hA2
  · intro u hu j hj hjk
    exact ((hLR u hu 0 ⟨le_rfl,ht.1⟩).1 j hj hjk).2.1
  · intro u hu j hj
    exact ((hLR u hu 0 ⟨le_rfl,ht.1⟩).2 j hj).2.1
  · intro u hu V hV j hj hjk
    exact ((hLR u hu V hV).1 j hj hjk).1
  · intro u hu V hV j hj
    exact ((hLR u hu V hV).2 j hj).1
  · intro u hu V hV j hj hjk
    exact ((hLR u hu V hV).1 j hj hjk).2.2
  · intro u hu V hV j hj
    exact ((hLR u hu V hV).2 j hj).2.2

end CriticalCollapse.Fb241
