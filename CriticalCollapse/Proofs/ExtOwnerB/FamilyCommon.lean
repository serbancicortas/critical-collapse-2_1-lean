module

public import CriticalCollapse.Proofs.ExtOwnerB.FamilyEstimates
public import CriticalCollapse.Proofs.P51x289.Restriction

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P51x289

/-- Auxiliary PA and scalar coefficients on the common rectangle
(source L2172–2174, P52-GAPS L173–204): restriction preserves every
normal and mixed derivative with its frozen within-domain meaning.
Constants are uniform over both auxiliary parameters. -/
theorem exteriorAuxiliaryFamily_commonEstimates
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ A C U Vstar : ℝ, 0 < A ∧ 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a σ ε T : ℝ, 0 < σ → σ ≤ ε → ε < -a → |a| ≤ U →
    0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let w := Elem.b0c n^2+1
    let D := exteriorAux a ε T
    (∀ p ∈ D,
      |partialV D (F.radius σ) p-(κ/2)*|p.1|^(w+1)| ≤ A*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      |F.radius σ p+p.1/2| ≤ A*|p.1|^(w+1) ∧
      |p.1|/4 ≤ F.radius σ p ∧ F.radius σ p ≤ |p.1| ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius σ)) p| ≤ A*|p.1|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] (F.radius σ)) p-((partialV B.domain)^[i] B.radius) (p.1,0)| ≤
          A*p.2*|p.1|^(((i:ℝ)+1)*w+1)) ∧
      (A⁻¹*|p.1|^(w-1) ≤ F.lapse σ p ∧ F.lapse σ p ≤ A*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j+1 ≤ k →
        |((partialV D)^[j] (fun q => Real.log (F.lapse σ q))) p| ≤ A*|p.1|^((j:ℝ)*w)) ∧
      |partialU D (F.radius σ) p+1/2| ≤ A*|p.1|^w ∧
      (∀ i : ℕ, i+1 ≤ k →
        |partialU D ((partialV D)^[i] (F.radius σ)) p-
          partialU B.domain ((partialV B.domain)^[i] B.radius) (p.1,0)| ≤ A*p.2*|p.1|^(((i:ℝ)+1)*w))) ∧
    (∀ p ∈ D, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] (F.scalar σ)) p-((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤
        C*p.2*|p.1|^(((i:ℝ)+1)*w) ∧
      |partialU D ((partialV D)^[i] (F.scalar σ)) p-
        partialU B.domain ((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤
          C*p.2*|p.1|^(((i:ℝ)+1)*w-1)) := by
  obtain ⟨A,C,L,R,U,Vstar,hA,hC,_hL,_hR,hU,hU1,hV,hV1,hbounds⟩ :=
    exteriorAuxiliaryFamily_bounds n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨A,C,U,Vstar,hA,hC,hU,hU1,hV,hV1,?_⟩
  intro a σ ε T hσ hσε hεin haU hT hTV B F
  dsimp only
  have hσin : σ < -a := hσε.trans_lt hεin
  have hε : 0 < ε := hσ.trans_le hσε
  let D := exteriorAux a ε T
  let E := exteriorAux a σ T
  have hsσ := F.solution σ hσ hσin
  have hsε := F.solution ε hε hεin
  have hsub : D ⊆ E := prod_mono (Icc_subset_Icc le_rfl (by linarith)) Subset.rfl
  have hn (N j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ N f E) (hj : j ≤ N) (p : ℝ × ℝ) (hp : p ∈ D) :=
    normal_subset hsub hsε.2.1 hsσ.2.1 j (hf.of_le (by exact_mod_cast hj)) hp
  have hm (N j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ N f E) (hj : j+1 ≤ N) (p : ℝ × ℝ) (hp : p ∈ D) :=
    mixed_subset hsub hsε.2.1 hsσ.2.1 j (hf.of_le (by exact_mod_cast hj)) hp
  have hr := hsσ.2.2.2.1
  have hφ := hsσ.2.2.2.2.1
  have hl := hsσ.2.2.1.log (fun p hp => (hsσ.2.2.2.2.2.1 p hp).ne')
  have hb := hbounds a σ T hσ hσin haU hT hTV B F
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hb.1 p (hsub hp)
    refine ⟨?_,h2,h3,h4,?_,h6,?_,?_,?_⟩
    · have he := hn (k+1) 1 (F.radius σ) hr (by omega) p hp
      simp only [Function.iterate_one] at he
      rw [he]
      exact h1
    · intro i hi
      rw [hn (k+1) (i+1) _ hr (by omega) p hp,hn (k+1) i _ hr (by omega) p hp]
      exact h5 i hi
    · intro j hj hjk
      rw [hn k j _ hl (by omega) p hp]
      exact h7 j hj hjk
    · have he := hm (k+1) 0 (F.radius σ) hr (by omega) p hp
      simp only [Function.iterate_zero_apply] at he
      rw [he]
      exact h8
    · intro i hi
      rw [hm (k+1) i _ hr (by omega) p hp]
      exact h9 i hi
  · intro p hp i hi
    rw [hn k i _ hφ (by omega) p hp,hm k i _ hφ hi p hp]
    exact hb.2.1 p (hsub hp) i hi

end CriticalCollapse.ExtOwnerB
