module

public import CriticalCollapse.Proofs.ExtOwnerA.LogRadius
public import CriticalCollapse.Proofs.ExtOwnerA.TopScalar
public import CriticalCollapse.Proofs.ExtOwnerB.Edges

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dvk-phi
(source L2145–2150): the full top scalar conclusion, including P17, from
source preliminary estimates and the complete low and mixed scalar
conclusions. The logarithmic coefficients and outgoing top trace are
proved internally. All constants precede epsilon, fields and points. -/
theorem mainPropositionAuxiliaryExteriorRegion_pointwiseDvkPhi_of_inputs
    (n k : ℕ) (C_H C_PA Clow Cdu : ℝ)
    (hCH : 0 ≤ C_H) (hPA : 0 ≤ C_PA) (hlow : 0 ≤ Clow) (hdu : 0 ≤ Cdu) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a ε T Λ : ℝ) (B : Set (ℝ × ℝ))
      (rb φb Ω r φ : ℝ × ℝ → ℝ),
    0 < ε → a < -ε → |a| ≤ 1 → 0 < T → T ≤ 1 →
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ u ∈ Icc a (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV B)^[j] φb) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ j ≤ k-1,
      |partialU B ((partialV B)^[j] φb) (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1)) →
    (∀ u ∈ Icc a (-ε), ∀ j ≤ k-1,
      |partialU B ((partialV B)^[j] rb) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
    (∀ V ∈ Icc 0 T, φ (-ε,V) =
      Ode.taylorPoly k (fun j => ((partialV B)^[j] φb) (-ε,0)) V) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |u|/4 ≤ r (u,V) ∧ r (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV D)^[i+1] r) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] r) (u,V)-((partialV B)^[i] rb) (u,0)| ≤
          C_PA*V*|u|^(((i:ℝ)+1)*w+1))) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |partialU D r (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU D ((partialV D)^[i] r) (u,V)-partialU B ((partialV B)^[i] rb) (u,0)| ≤
          C_PA*V*|u|^(((i:ℝ)+1)*w))) →
    (hPointwiseDvPhiLow : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] φ) (u,V)-((partialV B)^[i] φb) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)) →
    (hPointwiseDuPhi : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU D ((partialV D)^[i] φ) (u,V)-partialU B ((partialV B)^[i] φb) (u,0)| ≤
        Cdu*V*|u|^(((i:ℝ)+1)*w-1)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV (Icc a (-ε)) D k φ (u,V)+
        partialU D r (u,V)/r (u,V)*((partialV D)^[k] φ) (u,V)| ≤
          C*|u|^((k:ℝ)*w-1) ∧
      |((partialV D)^[k] φ) (u,V)| ≤ C*|u|^((k:ℝ)*w) := by
  let R := max 1 (C_H+C_PA)
  have hR : 1 ≤ R := le_max_left _ _
  have hPR : C_PA ≤ R := by dsimp [R]; linarith [le_max_right 1 (C_H+C_PA)]
  obtain ⟨L,hL,hlog⟩ := radius_log_coefficients_of_bounds k R hR
  let w := Elem.b0c n^2+1
  have hw : 1 ≤ w := by dsimp [w]; nlinarith [sq_nonneg (Elem.b0c n)]
  by_cases hk : 2 ≤ k
  · obtain ⟨C,hC,hbound⟩ := scalar_top_of_coefficient_bounds k w L (C_H+Clow) (C_H+Cdu) C_H
      hk hw hL.le (by positivity) (by positivity) hCH
    refine ⟨C,hC,?_⟩
    intro a ε T Λ B rb φb Ω r φ hε ha ha1 hT hT1
    dsimp only
    intro hs h3 h4 h9 hedge h2 h4r hLow hDu
    let D := Icc a (-ε) ×ˢ Icc 0 T
    have hx (u : ℝ) (hu : u ∈ Icc a (-ε)) : 0 < |u| ∧ |u| ≤ 1 := by
      have hu0 : u < 0 := hu.2.trans_lt (neg_neg_of_pos hε)
      have ha0 : a < 0 := ha.trans (neg_neg_of_pos hε)
      refine ⟨abs_pos.mpr hu0.ne,?_⟩
      rw [abs_of_neg hu0,abs_of_neg ha0] at *
      linarith [hu.1]
    have hrad : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, |u|/4 ≤ r (u,V) ∧ r (u,V) ≤ |u| :=
      fun u hu V hV => ⟨(h2 u hu V hV).1,(h2 u hu V hV).2.1⟩
    have hnorm : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] r) (u,V)| ≤ R*|u|^((j:ℝ)*w+1) := by
      intro u hu V hV j hj hjk
      have hj' : j-1+1 = j := by omega
      have hjc : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast hj'
      have hh := ((h2 u hu V hV).2.2 (j-1) (by omega)).1
      rw [hj',hjc] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hPR (by positivity))
    have hmix : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] r) (u,V)| ≤ R*|u|^((j:ℝ)*w) := by
      intro u hu V hV j hj
      have hh := (h4r u hu V hV).2 j hj
      have hb := h9 u hu j hj
      have hp : |u|^(((j:ℝ)+1)*w) ≤ |u|^((j:ℝ)*w) :=
        Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2 (by nlinarith)
      have hinc : C_PA*V*|u|^(((j:ℝ)+1)*w) ≤ C_PA*|u|^((j:ℝ)*w) := by
        calc
          _ ≤ C_PA*1*|u|^((j:ℝ)*w) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hV.2.trans hT1) hPA) hp
              (by positivity) (by positivity)
          _ = _ := by ring
      have ht := abs_add_le
        (partialU D ((partialV D)^[j] r) (u,V)-partialU B ((partialV B)^[j] rb) (u,0))
        (partialU B ((partialV B)^[j] rb) (u,0))
      rw [sub_add_cancel] at ht
      apply (ht.trans (add_le_add (hh.trans hinc) hb)).trans
      have hHR : C_PA+C_H ≤ R := by dsimp [R]; linarith [le_max_right 1 (C_H+C_PA)]
      nlinarith [mul_le_mul_of_nonneg_right hHR (Real.rpow_nonneg (abs_nonneg u) ((j:ℝ)*w))]
    apply hbound a (-ε) T Λ Ω r φ ha (neg_neg_of_pos hε) hT hs hrad
    · exact hlog a (-ε) T w r ha (neg_neg_of_pos hε) hT hs.2.2.2.1 hrad hnorm hmix
    · intro u hu V hV j hj hjk
      exact ExtOwnerB.scalar_weight (hx u hu).1 (hx u hu).2
        ⟨hV.1,hV.2.trans hT1⟩ (by linarith : 0 ≤ w) hlow (h3 u hu j hj (by omega)) (hLow u hu V hV j hjk)
    · intro u hu V hV j hj
      rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hs.2.1
        (hs.2.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ k by omega))) ⟨hu,hV⟩]
      exact ExtOwnerB.scalar_mixed_weight (hx u hu).1 (hx u hu).2
        ⟨hV.1,hV.2.trans hT1⟩ (by linarith : 0 ≤ w) hdu (h4 u hu j hj) (hDu u hu V hV j hj)
    · intro V hV
      rw [ExtOwnerB.outgoing_top_jet ha hT hs.2.2.2.2.1 _ hedge hV]
      exact h3 (-ε) ⟨ha.le,le_rfl⟩ k (by omega) le_rfl
  · refine ⟨1,by norm_num,?_⟩
    intro a ε T Λ B rb φb Ω r φ hε ha ha1 hT hT1
    dsimp only
    intro hs
    exact (hk hs.1).elim

end CriticalCollapse.ExtOwnerA
