module

public import CriticalCollapse.Proofs.ExtOwnerB.Lapse
public import CriticalCollapse.Proofs.ExtOwnerB.Edges
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P52G-TL (P52-GAPS L101–120), conditional export.
The three open scalar predecessors are taken with their full conclusions,
including the top scalar transport clause. PA is taken with all P1–P4
clauses; the remaining PA input can be supplied by the landed provider.
The constant precedes every domain, field, epsilon and point. -/
theorem p52gTl_of_inputs (n k : ℕ) (Λ κ C_H C_PA Clow Cdu Ctop : ℝ)
    (hCH : 0 ≤ C_H) (hlow : 0 ≤ Clow) (hdu : 0 ≤ Cdu) (htop : 0 ≤ Ctop) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a ε T : ℝ) (B : Set (ℝ × ℝ))
      (Ωb rb φb Ω r φ : ℝ × ℝ → ℝ),
      0 < ε → a < -ε → |a| ≤ 1 → 0 < T → T ≤ 1 →
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ u ∈ Icc a (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV B)^[j] φb) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ j ≤ k-1,
      |partialU B ((partialV B)^[j] φb) (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1)) →
    (∀ u ∈ Icc a (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV B)^[j] (fun p => Real.log (Ωb p))) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
    (∀ V ∈ Icc 0 T, Real.log (Ω (-ε,V)) =
      Ode.taylorPoly k (fun j => ((partialV B)^[j] (fun p => Real.log (Ωb p))) (-ε,0)) V) →
    (hP52GPA : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |partialV D r (u,V)-(κ/2)*|u|^(w+1)| ≤ C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
      |r (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
      |u|/4 ≤ r (u,V) ∧ r (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV D)^[i+1] r) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] r) (u,V)-((partialV B)^[i] rb) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
      (C_PA⁻¹*|u|^(w-1) ≤ Ω (u,V) ∧ Ω (u,V) ≤ C_PA*|u|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)| ≤ C_PA*|u|^((j:ℝ)*w)) ∧
      |partialU D r (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU D ((partialV D)^[i] r) (u,V)-partialU B ((partialV B)^[i] rb) (u,0)| ≤
          C_PA*V*|u|^(((i:ℝ)+1)*w))) →
    (hPointwiseDvPhiLow : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] φ) (u,V)-((partialV B)^[i] φb) (u,0)| ≤ Clow*V*|u|^(((i:ℝ)+1)*w)) →
    (hPointwiseDuPhi : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU D ((partialV D)^[i] φ) (u,V)-partialU B ((partialV B)^[i] φb) (u,0)| ≤
        Cdu*V*|u|^(((i:ℝ)+1)*w-1)) →
    (hPointwiseDvkPhi : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV (Icc a (-ε)) D k φ (u,V)+
        partialU D r (u,V)/r (u,V)*((partialV D)^[k] φ) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w-1) ∧
      |((partialV D)^[k] φ) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |((partialV D)^[k] (fun p => Real.log (Ω p))) (u,V)| ≤ C*|u|^((k:ℝ)*w) := by
  let P := C_H+Clow+Cdu+Ctop
  have hP : 0 ≤ P := by dsimp [P]; positivity
  obtain ⟨K,hK,hbound⟩ := lapse_top_bound k (max 1 C_PA) P C_H Λ (le_max_left _ _) hP
  refine ⟨|C_H|+K,by positivity,?_⟩
  intro a ε T B Ωb rb φb Ω r φ hε ha ha1 hT hT1
  dsimp only
  intro hs h3 h4 h12 hout hPA hLow hDu hTop
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let w := Elem.b0c n^2+1
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hk := hs.1
  have hkw : 1 ≤ (k:ℝ)*w := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hw' : 1 ≤ w := by dsimp [w]; nlinarith [sq_nonneg (Elem.b0c n)]
    nlinarith
  have hux (u : ℝ) (hu : u ∈ Icc a (-ε)) : 0 < |u| ∧ |u| ≤ 1 := by
    have hu0 : u < 0 := hu.2.trans_lt (neg_neg_of_pos hε)
    refine ⟨abs_pos.mpr hu0.ne,?_⟩
    have ha0 : a < 0 := ha.trans (neg_neg_of_pos hε)
    rw [abs_of_neg hu0,abs_of_neg ha0] at *
    linarith [hu.1]
  have hφ (u : ℝ) (hu : u ∈ Icc a (-ε)) (V : ℝ) (hV : V ∈ Icc 0 T)
      (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      |((partialV D)^[j] φ) (u,V)| ≤ P*|u|^((j:ℝ)*w) := by
    by_cases hje : j = k
    · subst j
      exact (hTop u hu V hV).2.trans (by gcongr; dsimp [P]; linarith)
    · have hh := scalar_weight (hux u hu).1 (hux u hu).2
        (show V ∈ Icc 0 1 from ⟨hV.1,hV.2.trans hT1⟩) hw hlow
        (h3 u hu j hj hjk) (hLow u hu V hV j (by omega))
      exact hh.trans (by gcongr; dsimp [P]; linarith)
  have huφ (u : ℝ) (hu : u ∈ Icc a (-ε)) (V : ℝ) (hV : V ∈ Icc 0 T)
      (j : ℕ) (hj : j ≤ k-1) :
      |partialU D ((partialV D)^[j] φ) (u,V)| ≤ P*|u|^((j:ℝ)*w-1) := by
    have hh := scalar_mixed_weight (hux u hu).1 (hux u hu).2
      (show V ∈ Icc 0 1 from ⟨hV.1,hV.2.trans hT1⟩) hw hdu
      (h4 u hu j hj) (hDu u hu V hV j hj)
    exact hh.trans (by gcongr; dsimp [P]; linarith)
  apply hbound a ε T w Ω r φ hε ha hT hkw hs
  · intro p hp
    exact (div_pos (hux p.1 hp.1).1 (by norm_num)).trans_le (hPA p.1 hp.1 p.2 hp.2).2.2.1
  · intro u hu V hV
    exact (hPA u hu V hV).2.2.2.2.2.1.2.trans (by gcongr; exact le_max_right _ _)
  · intro u hu V hV j hj hjk
    exact (hPA u hu V hV).2.2.2.2.2.2.1 j hj hjk |>.trans (by gcongr; exact le_max_right _ _)
  · exact hφ
  · exact huφ
  · intro V hV
    have he := outgoing_top_jet ha hT
      (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')) _ hout hV
    rw [he]
    have hh := h12 (-ε) ⟨ha.le,le_rfl⟩ k (by omega) le_rfl
    simpa only [abs_neg,abs_of_pos hε] using hh

end CriticalCollapse.ExtOwnerB
