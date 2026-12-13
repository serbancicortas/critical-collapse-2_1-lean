module

public import CriticalCollapse.Proofs.ExtOwnerB.Radius
public import CriticalCollapse.Proofs.ExtOwnerB.Edges
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P52G-TR (P52-GAPS L122–135), conditional export.
All clauses of the supplied PA and scalar predecessor conclusions are
retained; the full TL conclusion supplies the only missing lapse order.
The coefficient is fixed before domains, fields, epsilon and points. -/
theorem p52gTr_of_inputs (n k : ℕ) (Λ κ C_H C_PA Clow Ctop Clapse : ℝ)
    (hCH : 0 ≤ C_H) (hlow : 0 ≤ Clow) (htop : 0 ≤ Ctop) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (a ε T : ℝ) (B : Set (ℝ × ℝ))
      (rb φb Ω r φ : ℝ × ℝ → ℝ),
      0 < ε → a < -ε → |a| ≤ 1 → 0 < T → T ≤ 1 →
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ u ∈ Icc a (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV B)^[j] φb) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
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
    (hPointwiseDvkPhi : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV (Icc a (-ε)) D k φ (u,V)+
        partialU D r (u,V)/r (u,V)*((partialV D)^[k] φ) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w-1) ∧
      |((partialV D)^[k] φ) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w)) →
    (hP52GTL : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |((partialV D)^[k] (fun p => Real.log (Ω p))) (u,V)| ≤ Clapse*|u|^((k:ℝ)*w)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |((partialV D)^[k+1] r) (u,V)| ≤ C*|u|^(((k:ℝ)+1)*w+1) := by
  let R := |C_PA|+1
  let L := |C_PA|+|Clapse|+1
  let P := C_H+Clow+Ctop+1
  let C := (2:ℝ)^(k-1)*L*R+(2:ℝ)^(k-1)*R*((2:ℝ)^(k-1)*P*P)
  have hC : 0 ≤ C := by dsimp [C,R,L,P]; positivity
  refine ⟨C+1,by positivity,?_⟩
  intro a ε T B rb φb Ω r φ hε ha ha1 hT hT1
  dsimp only
  intro hs h3 hPA hLow hTop hTL u hu V hV
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let w := Elem.b0c n^2+1
  have hk := hs.1
  have hu0 : u < 0 := hu.2.trans_lt (neg_neg_of_pos hε)
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hx1 : |u| ≤ 1 := by
    have ha0 := ha.trans (neg_neg_of_pos hε)
    rw [abs_of_neg hu0,abs_of_neg ha0] at *
    linarith [hu.1]
  have hR : C_PA ≤ R := by dsimp [R]; linarith [le_abs_self C_PA]
  have hL : C_PA ≤ L ∧ Clapse ≤ L := by
    dsimp [L]; constructor <;> linarith [le_abs_self C_PA,le_abs_self Clapse,abs_nonneg C_PA,abs_nonneg Clapse]
  have hrb (j : ℕ) (hj : j ≤ k) :
      |((partialV D)^[j] r) (u,V)| ≤ R*|u|^((j:ℝ)*w+1) := by
    by_cases hj0 : j = 0
    · subst j
      simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
      rw [abs_of_pos ((div_pos hx (by norm_num)).trans_le (hPA u hu V hV).2.2.1)]
      exact (hPA u hu V hV).2.2.2.1.trans (by dsimp [R]; nlinarith [abs_nonneg C_PA])
    · have hh := ((hPA u hu V hV).2.2.2.2.1 (j-1) (by omega)).1
      have hjcast : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by
        rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
      rw [show j-1+1 = j by omega,hjcast] at hh
      exact hh.trans (by gcongr)
  have hlb (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)| ≤ L*|u|^((j:ℝ)*w) := by
    by_cases hje : j = k
    · subst j
      exact (hTL u hu V hV).trans (by gcongr; exact hL.2)
    · exact ((hPA u hu V hV).2.2.2.2.2.2.1 j hj (by omega)).trans (by gcongr; exact hL.1)
  have hpb (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      |((partialV D)^[j] φ) (u,V)| ≤ P*|u|^((j:ℝ)*w) := by
    by_cases hje : j = k
    · subst j
      exact (hTop u hu V hV).2.trans (by gcongr; dsimp [P]; linarith)
    · have hh := scalar_weight hx hx1
        (show V ∈ Icc 0 1 from ⟨hV.1,hV.2.trans hT1⟩)
        (by dsimp [w]; positivity : 0 ≤ w) hlow
        (h3 u hu j hj hjk) (hLow u hu V hV j (by omega))
      exact hh.trans (by gcongr; dsimp [P]; linarith)
  have hJn : (Icc (0:ℝ) T).Nontrivial :=
    ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hh := radius_top_bound ordConnected_Icc hJn hs ⟨hu,hV⟩ hx hrb hlb hpb
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+1)
    (Real.rpow_nonneg hx.le _))

end CriticalCollapse.ExtOwnerB
