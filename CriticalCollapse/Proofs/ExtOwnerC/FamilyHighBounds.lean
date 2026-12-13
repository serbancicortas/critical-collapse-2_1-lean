module

public import CriticalCollapse.Proofs.ExtOwnerB.FamilyCommon
public import CriticalCollapse.Proofs.ExtOwnerB.Edges

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Source auxiliary scales for P53G-DHO (P52-GAPS L229–243):
all normal log-lapse, radius and scalar bounds through their consumed
orders and all lower mixed scalar bounds, on the original common domain.
All auxiliary predecessors and domain restrictions are instantiated
internally. One coefficient precedes both auxiliary parameters. -/
theorem exteriorAuxiliaryFamily_highBounds
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ M U Vstar : ℝ, 1 ≤ M ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a σ ε T : ℝ, 0 < σ → σ ≤ ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    ∀ p ∈ D,
      |p.1|/4 ≤ F.radius σ p ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun q => Real.log (F.lapse σ q))) p| ≤ M*|p.1|^((j:ℝ)*w)) ∧
      (∀ j ≤ k, |((partialV D)^[j] (F.radius σ)) p| ≤ M*|p.1|^((j:ℝ)*w+1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (F.scalar σ)) p| ≤ M*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, j+1 ≤ k → |partialU D ((partialV D)^[j] (F.scalar σ)) p| ≤ M*|p.1|^((j:ℝ)*w-1)) := by
  obtain ⟨A,C,Uc,Vc,hA,hC,hUc,hUc1,hVc,hVc1,hcommon⟩ :=
    ExtOwnerB.exteriorAuxiliaryFamily_commonEstimates n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Ap,Ct,Lt,Rt,Ut,Vt,_hAp,hCt,hLt,_hRt,hUt,_hUt1,hVt,_hVt1,hbounds⟩ :=
    ExtOwnerB.exteriorAuxiliaryFamily_bounds n k hn hk Λ κ C_H hΛ hκ hCH
  let M := 1+A+C+Ct+Lt+C_H
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hAM : A ≤ M := by dsimp [M]; linarith
  have hCM : C_H+C ≤ M := by dsimp [M]; linarith
  have hCtM : Ct ≤ M := by dsimp [M]; linarith
  have hLtM : Lt ≤ M := by dsimp [M]; linarith
  refine ⟨M,min Uc Ut,min Vc Vt,hM,lt_min hUc hUt,(min_le_left _ _).trans hUc1,
    lt_min hVc hVt,(min_le_left _ _).trans hVc1,?_⟩
  intro a σ ε T hσ hσε hεin haU hT hTV B F
  dsimp only
  have hε : 0 < ε := hσ.trans_le hσε
  have hσin : σ < -a := hσε.trans_lt hεin
  have ha : a < -ε := by linarith
  have ha1 : |a| ≤ 1 := (haU.trans ((min_le_left _ _).trans hUc1)).trans (by norm_num)
  have hT1 : T ≤ 1 := (hTV.trans (min_le_left _ _)).trans hVc1
  let D := exteriorAux a ε T
  let E := exteriorAux a σ T
  let w := Elem.b0c n^2+1
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hs := F.solution σ hσ hσin
  have hsε := F.solution ε hε hεin
  have hsub : D ⊆ E := prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
  have hnrm (N j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ N f E) (hj : j ≤ N)
      (p : ℝ × ℝ) (hp : p ∈ D) :=
    normal_subset hsub hsε.2.1 hs.2.1 j (hf.of_le (by exact_mod_cast hj)) hp
  have hc := hcommon a σ ε T hσ hσε hεin (haU.trans (min_le_left _ _)) hT
    (hTV.trans (min_le_left _ _)) B F
  have hb := hbounds a σ T hσ hσin (haU.trans (min_le_right _ _)) hT
    (hTV.trans (min_le_right _ _)) B F
  intro p hp
  have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hε)).ne
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg (hp.1.2.trans_lt (neg_neg_of_pos hε)),abs_of_neg (ha.trans (neg_neg_of_pos hε))] at *
    linarith [hp.1.1]
  have hin : p.1 ∈ Ico a 0 := ⟨hp.1.1,hp.1.2.trans_lt (neg_neg_of_pos hε)⟩
  have hV01 : p.2 ∈ Icc 0 1 := ⟨hp.2.1,hp.2.2.trans hT1⟩
  have hpA := hc.1 p hp
  refine ⟨hpA.2.2.1,?_,?_,?_,?_⟩
  · intro j hj hjk
    by_cases htop : j = k
    · subst j
      rw [hnrm k k _ (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')) le_rfl p hp]
      exact (hb.2.2.2.1 p (hsub hp)).trans (mul_le_mul_of_nonneg_right hLtM (by positivity))
    · exact (hpA.2.2.2.2.2.2.1 j hj (by omega)).trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · intro j hj
    by_cases hz : j = 0
    · subst j
      simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
      rw [abs_of_pos (F.radius_pos σ hσ hσin p (hsub hp))]
      exact hpA.2.2.2.1.trans (by nlinarith [mul_le_mul_of_nonneg_right hM hx.le])
    · have hh := (hpA.2.2.2.2.1 (j-1) (by omega)).1
      have he : j-1+1 = j := by omega
      have he' : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast he
      rw [he,he'] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hAM (by positivity))
  · intro j hj hjk
    by_cases htop : j = k
    · subst j
      rw [hnrm k k _ hs.2.2.2.2.1 le_rfl p hp]
      exact (hb.2.2.1 p (hsub hp)).2.trans (mul_le_mul_of_nonneg_right hCtM (by positivity))
    · have hh := ExtOwnerB.scalar_weight hx hx1 hV01 hw hC.le
        (B.h3 p.1 hin j hj hjk) (hc.2 p hp j (by omega)).1
      exact hh.trans (mul_le_mul_of_nonneg_right hCM (by positivity))
  · intro j hj
    have hbg : |partialU B.domain ((partialV B.domain)^[j] B.scalar) (p.1,0)| ≤ C_H*|p.1|^((j:ℝ)*w-1) := by
      by_cases hz : j = 0
      · subst j
        simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_sub,Real.rpow_neg_one]
          using (B.h2 p.1 hin).2
      · rw [← mixedV_eq_partialU_on_trace B.solution.2.1 (uniqueDiffOn_Ico a 0) j
          (B.solution.2.2.2.2.1.of_le (by exact_mod_cast hj)) hin B.cone]
        exact B.h4 p.1 hin j (by omega) (by omega)
    have hh := ExtOwnerB.scalar_mixed_weight hx hx1 hV01 hw hC.le hbg (hc.2 p hp j hj).2
    exact hh.trans (mul_le_mul_of_nonneg_right hCM (by positivity))

end CriticalCollapse.ExtOwnerC
