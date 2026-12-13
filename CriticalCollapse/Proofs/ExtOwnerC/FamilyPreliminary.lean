module

public import CriticalCollapse.Proofs.ExtOwnerC.BackgroundBounds
public import CriticalCollapse.Proofs.Fb241.Full
public import CriticalCollapse.Proofs.Fb241.Locality
public import CriticalCollapse.Proofs.P5a288.Energies

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289 P5a288

/-- Graph node P51E3-BASE, preliminary predecessor instantiation
(main-2026-12-04.tex L2062–2072; P51-E3-ROWS L120–140): apply the
landed complete preliminary theorem to the actual family. The only open
predecessor is the complete auxiliary bootstrap closure, including all
four original bounds and all five endpoint clauses. The constant and
threshold precede the background, family and both bootstrap exponents. -/
theorem exteriorAuxiliaryFamily_preliminary_of_bootstrap
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C_PA U : ℝ, 0 < C_PA ∧ 0 < U ∧ U ≤ 1/2 ∧
    ∀ a ε T Cw δ₁ δ₂ : ℝ, 0 < ε → ε < -a → |a| ≤ U →
    0 < T → T ≤ 1 → 1 < δ₁ → δ₁ < δ₂ → δ₂ < Elem.b0c n^2+1 →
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
    ∀ p ∈ D,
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
          C_PA*p.2*|p.1|^(((i:ℝ)+1)*w+δ₁-1)) := by
  let H := C_H*(1+κ/2)
  have hCH0 : 0 ≤ C_H := by linarith
  have hH : C_H ≤ H := by dsimp [H]; nlinarith
  have hHκ : C_H*(κ/2) ≤ H := by dsimp [H]; nlinarith
  obtain ⟨A,U,hA,hU,hU1,hpre⟩ :=
    Fb241.mainPropositionAuxiliaryExteriorRegion_preliminaryAuxEstimates n k hn hk Λ κ H
      hΛ hκ (hCH.trans hH)
  refine ⟨A,U,hA,hU,hU1,?_⟩
  intro a ε T Cw δ₁ δ₂ hε hεin haU hT hT1 hδ₁ hδ₁₂ hδ₂ B F
  dsimp only
  intro hClosure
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
  have hlog := B.solution.2.2.1.log (fun p hp => (B.solution.2.2.2.2.2.1 p hp).ne')
  have h3 : ∀ u ∈ Icc a (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV Q)^[j] B.scalar) (u,0)| ≤ H*|u|^((j:ℝ)*w) := by
    intro u hu j hj hjk
    rw [hnrm k j B.scalar B.solution.2.2.2.2.1 hjk u hu]
    exact (B.h3 u (hin u hu) j hj hjk).trans (mul_le_mul_of_nonneg_right hH (by positivity))
  have h4 := exteriorBackground_scalarMixed_on_collar B hε hεin hS hsub
  have h5 : ∀ u ∈ Icc a (-ε), |B.radius (u,0)+u/2| ≤ H*|u|^(w+1) := by
    intro u hu
    have he : Elem.b0c n^2+2 = w+1 := by dsimp [w]; ring
    have hb := B.h5 u (hin u hu)
    rw [he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg (abs_nonneg u) (w+1)))
  have h6 : ∀ u ∈ Icc a (-ε), |partialU Q B.radius (u,0)+1/2| ≤ H*|u|^w := by
    intro u hu
    rw [show partialU Q B.radius (u,0) = partialU B.domain B.radius (u,0) from
      Model2.partialU_subset hsub hQ (hp0 u hu)
        (B.solution.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega)) _ (hsub (hp0 u hu)))]
    exact (B.h6 u (hin u hu)).trans (mul_le_mul_of_nonneg_right hH (by positivity))
  have h7 : ∀ u ∈ Icc a (-ε),
      |partialV Q B.radius (u,0)-(κ/2)*|u|^(w+1)| ≤ H*|u|^(w+1)*|u|^(2-Elem.b0alpha n) := by
    intro u hu
    have he := hnrm (k+1) 1 B.radius B.solution.2.2.2.1 (by omega) u hu
    simp only [Function.iterate_one] at he
    rw [he]
    have hb := B.h7 u (hin u hu)
    have he : Elem.b0c n^2+2 = w+1 := by dsimp [w]; ring
    rw [he] at hb
    calc
      _ ≤ C_H*((κ/2)*|u|^(w+1))*|u|^(2-Elem.b0alpha n) := hb
      _ = (C_H*(κ/2))*|u|^(w+1)*|u|^(2-Elem.b0alpha n) := by ring
      _ ≤ H*|u|^(w+1)*|u|^(2-Elem.b0alpha n) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hHκ (Real.rpow_nonneg (abs_nonneg u) (w+1)))
          (Real.rpow_nonneg (abs_nonneg u) (2-Elem.b0alpha n))
  have h8 : ∀ u ∈ Icc a (-ε), ∀ i ≤ k,
      |((partialV Q)^[i] B.radius) (u,0)| ≤ H*|u|^((i:ℝ)*w+1) := by
    intro u hu i hi
    rw [hnrm (k+1) i B.radius B.solution.2.2.2.1 (by omega) u hu]
    exact (B.h8 u (hin u hu) i (by omega)).trans (mul_le_mul_of_nonneg_right hH (by positivity))
  have h9 : ∀ u ∈ Icc a (-ε), ∀ j ≤ k,
      |partialU Q ((partialV Q)^[j] B.radius) (u,0)| ≤ H*|u|^((j:ℝ)*w) := by
    intro u hu j hj
    rw [hmixed j B.radius (B.solution.2.2.2.1.of_le (by exact_mod_cast (by omega : j+1 ≤ k+1))) u hu,
      ← mixedV_eq_partialU_on_trace B.solution.2.1 (uniqueDiffOn_Ico a 0) j
        (B.solution.2.2.2.1.of_le (by exact_mod_cast (by omega : j+1 ≤ k+1))) (hin u hu) B.cone]
    exact (B.h9 u (hin u hu) j (by omega)).trans (mul_le_mul_of_nonneg_right hH (by positivity))
  have h10 : ∀ u ∈ Icc a (-ε), H⁻¹*|u|^(w-1) ≤ B.lapse (u,0) ∧ B.lapse (u,0) ≤ H*|u|^(w-1) := by
    intro u hu
    have hh := B.h10 u (hin u hu)
    have he : w-1 = Elem.b0c n^2 := by dsimp [w]; ring
    rw [he]
    refine ⟨?_,hh.2.trans (mul_le_mul_of_nonneg_right hH (by positivity))⟩
    exact (mul_le_mul_of_nonneg_right (inv_le_inv₀ (by linarith : 0 < H) (by linarith : 0 < C_H) |>.mpr hH)
      (Real.rpow_nonneg (abs_nonneg u) _)).trans hh.1
  have h12 : ∀ u ∈ Icc a (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV Q)^[j] (fun p => Real.log (B.lapse p))) (u,0)| ≤ H*|u|^((j:ℝ)*w) := by
    intro u hu j hj hjk
    rw [hnrm k j _ hlog (by omega) u hu]
    exact (B.h12 u (hin u hu) j hj (by omega)).trans (mul_le_mul_of_nonneg_right hH (by positivity))
  have hpre' := hpre a ε hε hεin haU T S hT hT1 hS B.lapse B.radius B.scalar hs h3
    (fun u hu j hj => (h4 u hu j hj).trans (mul_le_mul_of_nonneg_right hH (by positivity)))
    h5 h6 h7 h8 h9 h10 h12 y hy hy0 hy1 m δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
    a ⟨le_rfl,ha.le⟩ T ⟨hT.le,le_rfl⟩
  rw [hD,hΩ,hr,hφ] at hpre'
  have hA1 : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] (F.radius ε)) (u,V)-((partialV Q)^[i+1] B.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) := by
    intro u hu V hV i hi
    rw [hnrm (k+1) (i+1) B.radius B.solution.2.2.2.1 (by omega) u hu]
    exact (hClosure.2.1 u hu V hV i (by omega)).1
  have hA2 : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (F.lapse ε p))) (u,V)-
        ((partialV Q)^[i] (fun p => Real.log (B.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) := by
    intro u hu V hV i hi
    rw [hnrm k i _ hlog (by omega) u hu]
    exact (hClosure.2.1 u hu V hV i (by omega)).2.1
  have hout := hpre' (fun u hu V hV => ⟨hu,hV⟩) hA1 hA2
  have hpsi : EqOn (Ren227.renormalizedScalarField k Q B.scalar (F.scalar ε))
      (Ren227.renormalizedScalarField k B.domain B.scalar (F.scalar ε)) D := by
    intro p hp
    unfold Ren227.renormalizedScalarField Ode.taylorPoly
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [hnrm k j B.scalar B.solution.2.2.2.2.1 (by have := Finset.mem_range.mp hj; omega) p.1 hp.1]
  intro p hp
  obtain ⟨h7p,h5p,hrlo,hrhi,hjet,h10p,hlogp,h6p,hmix,hforce⟩ := hout p.1 hp.1 p.2 hp.2
  refine ⟨h7p,h5p,hrlo,hrhi,?_,h10p,?_,h6p,?_,?_⟩
  · intro i hi
    have hh := hjet i (by omega)
    rw [hnrm (k+1) i B.radius B.solution.2.2.2.1 (by omega) p.1 hp.1] at hh
    exact hh
  · intro j hj hjk
    exact hlogp j hj (by omega)
  · intro i hi
    have hh := hmix i (by omega)
    rw [hmixed i B.radius (B.solution.2.2.2.1.of_le (by exact_mod_cast (by omega : i+1 ≤ k+1))) p.1 hp.1] at hh
    exact hh
  · intro i hi
    have hh := hforce i (by omega)
    have hslice : {u | (u,p.2) ∈ D} = Icc a (-ε) := by
      ext u
      simp only [D,exteriorAux,mem_ofPred_eq,mem_prod,and_iff_left hp.2]
    rw [Fb241.p52gFb_residual_congr hpsi i hp,hslice] at hh
    exact hh

end CriticalCollapse.ExtOwnerC
