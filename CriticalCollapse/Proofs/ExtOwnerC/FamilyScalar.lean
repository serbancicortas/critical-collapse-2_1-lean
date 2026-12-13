module

public import CriticalCollapse.Proofs.ExtOwnerC.FamilyPreliminary
public import CriticalCollapse.Proofs.ExtOwnerA.ScalarAssembly

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289 P5a288

/-- Graph node P51E3-BASE, scalar predecessor instantiation
(main-2026-12-04.tex L2131–2150): the actual family has all three
scalar predecessor conclusions from the complete preliminary and complete
bootstrap-closure conclusions. All source coefficients, domain changes,
scalar fluxes and top outgoing derivatives are derived internally. -/
theorem exteriorAuxiliaryFamily_scalar_of_preliminary
    (n k : ℕ) (C_H C_PA : ℝ) (hCH : 0 ≤ C_H) (hPA : 0 ≤ C_PA) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ κ a ε T Cw δ₁ δ₂ : ℝ,
    0 < ε → ε < -a → |a| ≤ 1 → 0 < T → T ≤ 1 →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let w := Elem.b0c n^2+1
    let D := exteriorAux a ε T
    let ψ := Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)
    (hBootstrapClosure : D ⊆ D ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV B.domain)^[i+1] B.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
          ((partialV B.domain)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV D ψ (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing (Icc a (-ε)) D (F.radius ε) ψ i (u,V)| ≤
          Cw*V*|u|^(((i:ℝ)+2)*w-1))) →
    (hPreliminaryAuxEstimates : ∀ p ∈ D,
      |partialV D (F.radius ε) p-(κ/2)*|p.1|^(w+1)| ≤ C_PA*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      |F.radius ε p+p.1/2| ≤ C_PA*|p.1|^(w+1) ∧
      |p.1|/4 ≤ F.radius ε p ∧ F.radius ε p ≤ |p.1| ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] (F.radius ε)) p| ≤ C_PA*|p.1|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] (F.radius ε)) p-((partialV B.domain)^[i] B.radius) (p.1,0)| ≤
          C_PA*p.2*|p.1|^(((i:ℝ)+1)*w+1)) ∧
      (C_PA⁻¹*|p.1|^(w-1) ≤ F.lapse ε p ∧ F.lapse ε p ≤ C_PA*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j+1 ≤ k →
        |((partialV D)^[j] (fun q => Real.log (F.lapse ε q))) p| ≤ C_PA*|p.1|^((j:ℝ)*w)) ∧
      |partialU D (F.radius ε) p+1/2| ≤ C_PA*|p.1|^w ∧
      (∀ i : ℕ, i+1 ≤ k →
        |partialU D ((partialV D)^[i] (F.radius ε)) p-
          partialU B.domain ((partialV B.domain)^[i] B.radius) (p.1,0)| ≤ C_PA*p.2*|p.1|^(((i:ℝ)+1)*w)) ∧
      (∀ i : ℕ, i+1 ≤ k →
        |Cm232.renormalizedForcing (Icc a (-ε)) D (F.radius ε)
          (Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)) i p| ≤
          C_PA*p.2*|p.1|^(((i:ℝ)+1)*w+δ₁-1))) →

    (∀ p ∈ D, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] (F.scalar ε)) p-((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤
        C*p.2*|p.1|^(((i:ℝ)+1)*w) ∧
      |partialU D ((partialV D)^[i] (F.scalar ε)) p-
        partialU B.domain ((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤
          C*p.2*|p.1|^(((i:ℝ)+1)*w-1)) ∧
    (∀ p ∈ D,
      |2*Cm232.mixedV (Icc a (-ε)) D k (F.scalar ε) p+
        partialU D (F.radius ε) p/F.radius ε p*((partialV D)^[k] (F.scalar ε)) p| ≤
          C*|p.1|^((k:ℝ)*w-1) ∧
      |((partialV D)^[k] (F.scalar ε)) p| ≤ C*|p.1|^((k:ℝ)*w)) := by
  obtain ⟨C,hC,hscalar⟩ := ExtOwnerA.scalar_estimates_of_a4 n k C_H C_PA 1 hCH hPA (by norm_num)
  refine ⟨C,hC,?_⟩
  intro Λ κ a ε T Cw δ₁ δ₂ hε hεin ha1 hT hT1 B F
  dsimp only
  intro hClosure hPre
  have hk := B.solution.1
  have ha : a < -ε := by linarith
  obtain ⟨S,hS,hsub,_⟩ := exteriorFamily_positive_background_collar B F hε hεin hT.le
  obtain ⟨y,hy,hy0,hy1,m,hD,hΩ,hr,hφ⟩ :=
    exteriorAuxiliaryFamily_development B F hε hεin hT hS hsub
  let Q := Icc a (-ε) ×ˢ Icc (-S) 0
  let D := exteriorAux a ε T
  let w := Elem.b0c n^2+1
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc (by linarith))
  have hs := Model2.isDoubleNullSolution_mono B.solution hsub hQ
  have hin (u : ℝ) (hu : u ∈ Icc a (-ε)) : u ∈ Ico a 0 :=
    ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
  have hp0 (u : ℝ) (hu : u ∈ Icc a (-ε)) : (u,0) ∈ Q :=
    ⟨hu,by constructor <;> linarith⟩
  have hnrm (N j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ N f B.domain) (hj : j ≤ N)
      (u : ℝ) (hu : u ∈ Icc a (-ε)) :
      ((partialV Q)^[j] f) (u,0) = ((partialV B.domain)^[j] f) (u,0) :=
    normal_subset hsub hQ B.solution.2.1 j (hf.of_le (by exact_mod_cast hj)) (hp0 u hu)
  have hmixed (j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ (j+1:ℕ) f B.domain)
      (u : ℝ) (hu : u ∈ Icc a (-ε)) :
      partialU Q ((partialV Q)^[j] f) (u,0) = partialU B.domain ((partialV B.domain)^[j] f) (u,0) :=
    mixed_subset hsub hQ B.solution.2.1 j hf (hp0 u hu)
  have h3 : ∀ u ∈ Icc a (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV Q)^[j] B.scalar) (u,0)| ≤ C_H*|u|^((j:ℝ)*w) := by
    intro u hu j hj hjk
    rw [hnrm k j B.scalar B.solution.2.2.2.2.1 hjk u hu]
    exact B.h3 u (hin u hu) j hj hjk
  have h4 : ∀ u ∈ Icc a (-ε), ∀ j ≤ k-1,
      |partialU Q ((partialV Q)^[j] B.scalar) (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1) := by
    intro u hu j hj
    rw [← Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hQ
      (hs.2.2.2.2.1.of_le (by exact_mod_cast (by omega : j+1 ≤ k))) (hp0 u hu)]
    exact exteriorBackground_scalarMixed_on_collar B hε hεin hS hsub u hu j (by omega)
  have h9 : ∀ u ∈ Icc a (-ε), ∀ j ≤ k-1,
      |partialU Q ((partialV Q)^[j] B.radius) (u,0)| ≤ C_H*|u|^((j:ℝ)*w) := by
    intro u hu j hj
    rw [hmixed j B.radius (B.solution.2.2.2.1.of_le (by exact_mod_cast (by omega : j+1 ≤ k+1))) u hu,
      ← mixedV_eq_partialU_on_trace B.solution.2.1 (uniqueDiffOn_Ico a 0) j
        (B.solution.2.2.2.1.of_le (by exact_mod_cast (by omega : j+1 ≤ k+1))) (hin u hu) B.cone]
    exact B.h9 u (hin u hu) j (by omega)
  have h2 : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |u|/4 ≤ F.radius ε (u,V) ∧ F.radius ε (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV D)^[i+1] (F.radius ε)) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] (F.radius ε)) (u,V)-((partialV Q)^[i] B.radius) (u,0)| ≤
          C_PA*V*|u|^(((i:ℝ)+1)*w+1)) := by
    intro u hu V hV
    have hp := hPre (u,V) ⟨hu,hV⟩
    refine ⟨hp.2.2.1,hp.2.2.2.1,?_⟩
    intro i hi
    rw [hnrm (k+1) i B.radius B.solution.2.2.2.1 (by omega) u hu]
    exact hp.2.2.2.2.1 i (by omega)
  have h4r : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |partialU D (F.radius ε) (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU D ((partialV D)^[i] (F.radius ε)) (u,V)-
          partialU Q ((partialV Q)^[i] B.radius) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w)) := by
    intro u hu V hV
    have hp := hPre (u,V) ⟨hu,hV⟩
    refine ⟨hp.2.2.2.2.2.2.2.1,?_⟩
    intro i hi
    rw [hmixed i B.radius (B.solution.2.2.2.1.of_le (by exact_mod_cast (by omega : i+1 ≤ k+1))) u hu]
    exact hp.2.2.2.2.2.2.2.2.1 i (by omega)
  have hpsi : EqOn (Ren227.renormalizedScalarField k Q B.scalar (F.scalar ε))
      (Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)) D := by
    intro p hp
    unfold Ren227.renormalizedScalarField Ode.taylorPoly
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [hnrm k j B.scalar B.solution.2.2.2.2.1 (by have := Finset.mem_range.mp hj; omega) p.1 hp.1]
  have hA4 : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      exteriorEnergyV D (Ren227.renormalizedScalarField k Q B.scalar (F.scalar ε))
        (-ε) i (u,V) ≤ 1*V^2*|u|^(2*((i:ℝ)+1)*w) := by
    intro u hu V hV i hi
    have he : exteriorEnergyV D (Ren227.renormalizedScalarField k Q B.scalar (F.scalar ε)) (-ε) i (u,V) =
        exteriorEnergyV D (Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)) (-ε) i (u,V) := by
      unfold exteriorEnergyV
      congr 1
      · apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc 0 V := by simpa only [uIcc_of_le hV.1] using ht
        dsimp only
        rw [Calc.iterate_partialV_congr (i+1) hpsi (show (u,t) ∈ D from ⟨hu,ht'.1,ht'.2.trans hV.2⟩)]
      · apply intervalIntegral.integral_congr
        intro s hs
        have hs' : s ∈ Icc u (-ε) := by simpa only [uIcc_of_le hu.2] using hs
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Icc 0 V := by simpa only [uIcc_of_le hV.1] using ht
        dsimp only
        rw [Calc.iterate_partialV_congr (i+1) hpsi (show (s,t) ∈ D from
          ⟨⟨hu.1.trans hs'.1,hs'.2⟩,ht'.1,ht'.2.trans hV.2⟩)]
    rw [he,one_mul]
    exact (hClosure.2.1 u hu V hV i (by omega)).2.2.2
  have hres := hscalar Λ a ε T S B.lapse B.radius B.scalar y hε hεin ha1 hT hT1 hS hs h3 h4 h9
    hy hy0 hy1 m (by rw [hD]; exact Subset.rfl)
    (by simpa only [hD,hr] using h2) (by simpa only [hD,hr] using h4r)
    (by simpa only [hD,hφ] using hA4)
  rw [hD,hr,hφ] at hres
  constructor
  · intro p hp i hi
    have hh := (hres p.1 hp.1 p.2 hp.2).1 i (by omega)
    rw [hnrm k i B.scalar B.solution.2.2.2.2.1 (by omega) p.1 hp.1,
      hmixed i B.scalar (B.solution.2.2.2.2.1.of_le (by exact_mod_cast (by omega : i+1 ≤ k))) p.1 hp.1] at hh
    exact hh
  · intro p hp
    exact (hres p.1 hp.1 p.2 hp.2).2

end CriticalCollapse.ExtOwnerC
