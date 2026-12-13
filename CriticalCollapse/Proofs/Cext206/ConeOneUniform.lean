module

public import CriticalCollapse.Proofs.Cext206.InverseLocal
public import CriticalCollapse.Proofs.Cext206.YOneComposition
public import CriticalCollapse.Proofs.Cext206.Width

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 Loc4 Loc4b DoubleNull BdBondi YClass GAb1

/-- Graph node CTX-GC(c), uniform level-one cone conversion on the
small triangles used by CTX-NEAR: the
constant is chosen from (K,a,alpha,|Lambda|) before the development,
fields and vertex. The model-width condition guarantees normalized
width at most one. No higher cone or centre norm enters the constant. -/
theorem ctxGc_coneYOne_uniform (K a L α : ℝ) (hK1 : 1 ≤ K) (ha : 0 ≤ a)
    (hα : 1/2 < α ∧ α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ))
        (Ω r φ : ℝ × ℝ → ℝ) (c ℓ : ℝ),
        Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
        LowerBounds K (lowerRegion a D) D Ω r φ →
        0 < ℓ → ℓ ≤ 1 → centreTriangle c (c+ℓ) ⊆ lowerRegion a D →
        2*K*ℓ ≤ 1 →
        sourceY1Norm α (cnConeLength r c ℓ) (cnConeData r φ c ℓ) ≤
          C*sourceY1Norm α ℓ (modelConeData φ c) := by
  have hK : 0 < K := by linarith
  let b := (2*K)⁻¹
  let M := |geometryBound K a L| *K^3/4
  let N := Nat.ceil (2/b^2)+1
  let C := 1+b⁻¹+M+b⁻¹*((N:ℝ)*(b⁻¹)^α/(b/2)^(1/2:ℝ))
  have hb : 0 < b := by dsimp [b]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; omega
  have hNc : 2 ≤ b^2*(N:ℝ) := by
    have hh := Nat.le_ceil (2/b^2)
    have hp : 0 < b^2 := sq_pos_of_pos hb
    have ht : 2 ≤ (Nat.ceil (2/b^2):ℝ)*b^2 := (div_le_iff₀ hp).mp hh
    dsimp [N]
    push_cast
    nlinarith [sq_nonneg b]
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ R d D Ω r φ c ℓ hΛ hL hdev hbounds hℓ _hℓ1 hsub hw
  let δ := cnConeLength r c ℓ
  let g := fun x => Function.invFunOn (coneGauge r c ℓ) (Icc c (c+ℓ)) (c+x)-c
  obtain ⟨hδ,hg,hg0,hm,hd,hdd⟩ := ctxGc_translatedInverse_jets ha hdev hbounds hℓ hsub
  have hδ1 : δ ≤ 1 := ctxNear_normalizedWidth_small hdev hbounds hℓ hsub hw
  have hf : MemY1 α ℓ (modelConeData φ c) :=
    (ctxGc_cone_data_levelOne_class hΛ hα.1 hα.2 hdev hℓ hsub).1
  have hdb : ∀ x ∈ Icc 0 δ, b ≤ derivWithin g (Icc 0 δ) x ∧
      derivWithin g (Icc 0 δ) x ≤ b⁻¹ := by
    simpa only [b,inv_inv] using hd
  have hddb : ∀ x ∈ Icc 0 δ, |iteratedDerivWithin 2 g (Icc 0 δ) x| ≤ M := by
    simpa only [M,hL] using hdd
  have hh := (ctxGc_yOne_comp_bound (show 0 ≤ α ∧ α ≤ 1 by constructor <;> linarith [hα.1,hα.2])
    hb hN hNc hM hδ hδ1 hf hg hg0 hm hdb hddb).2
  have he : modelConeData φ c ∘ g = cnConeData r φ c ℓ := by
    funext x
    dsimp [modelConeData,cnConeData,Function.comp_def,g]
    congr 2
    ring
  rw [he] at hh
  exact hh

end CriticalCollapse.Cext206
