module

public import CriticalCollapse.Proofs.Pa236.Main
public import CriticalCollapse.Proofs.Ext244.LrUniform

@[expose] public section
namespace CriticalCollapse.Ext244
open Set

/-- Graph node P52G-LR (P52-GAPS L79–88): LR1 and LR2 on the source
bootstrap rectangle. The PA provider supplies P1–P4; the radius/mixed-radius
scale premises of the analytic theorem are discharged internally from PA,
A1 and the standing characteristic estimates. Constants precede epsilon,
both deltas, all fields and the rectangle. The inherited PA coefficient
may be enlarged to absorb the fixed order and the characteristic constant. -/
theorem p52gLr
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    let w := Elem.b0c n^2+1
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ U ≤ 1/2 ∧
      ∀ uIn ε : ℝ, 0 < ε → ε < -uIn → |uIn| ≤ U →
      ∀ T S : ℝ, 0 < T → T ≤ 1 → 0 < S →
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
      IsDoubleNullSolution k Λ B Ω2 r φ →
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
      ∀ δ₁ δ₂ : ℝ, 2-Elem.b0alpha n ≤ δ₁ → δ₁ < δ₂ → δ₂ < w →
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
  dsimp only
  obtain ⟨A,U_A,hA,hUA,hUA1,hpa⟩ := Pa236.p52gPa n k hn hk Λ κ C_H hΛ hκ hCH
  let R := C_H+A+(k:ℝ)+1
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hAR : A ≤ R := by dsimp [R]; linarith
  have hHR : C_H ≤ R := by dsimp [R]; linarith
  have hAHR : A+C_H ≤ R := by dsimp [R]; linarith
  obtain ⟨L,hL,huniform⟩ := p52gLr_uniformCoefficient R hR
  have hkR : (k:ℝ) ≤ R := by dsimp [R]; linarith
  refine ⟨L,U_A,hL,hUA,hUA1,?_⟩
  intro uIn ε hε hεin huIn T S hT hT1 hS Ω2 r φ hs h5 h6 h7 h8 h9 h10 h12
    y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂ a ha t ht hrect hA1 hA2
  have huA := huIn
  have hδPA : 2-Elem.b0alpha n ≤ δ₁ := hδ₁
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
    have hpoint := huniform k hkR hab hT hS hs hr0 m.relativeOpen m.solution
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
  intro u hu V hV
  exact hLR u hu V hV

end CriticalCollapse.Ext244
