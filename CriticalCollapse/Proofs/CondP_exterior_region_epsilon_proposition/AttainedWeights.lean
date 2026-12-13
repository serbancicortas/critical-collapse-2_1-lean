module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.Geometry
public import CriticalCollapse.Proofs.CovRootA.JetRestriction
public import CriticalCollapse.Proofs.B0ChainC.CarrierCongr

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

/-- Transfer all weighted rows from the finite exterior restriction to the
frozen domain spanning both sides of the zero label. -/
theorem exteriorAttained_weightedRows {Λ c C : ℝ} {E PT : Set (ℝ × ℝ)}
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ PT Ω r φ)
    (hSub : E ⊆ PT) (hE : UniqueDiffOn ℝ E)
    (eΩ : EqOn Ω ΩE E) (er : EqOn r rE E) (eφ : EqOn φ φE E)
    (hRows : (∀ p : ℝ × ℝ, p ∈ E →
        |rE p + p.1/2| ≤ C * |p.1| ^ ((c ^ (2 : ℕ))+2) ∧
        |partialU E rE p + 1/2| ≤ C * |p.1| ^ ((c ^ (2 : ℕ))+1) ∧
        C⁻¹ * |p.1| ^ ((c ^ (2 : ℕ))+2) ≤ partialV E rE p ∧
        partialV E rE p ≤ C * |p.1| ^ ((c ^ (2 : ℕ))+2) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV E)^[i] rE) p| ≤
          C * |p.1| ^ ((i : ℝ)*((c ^ (2 : ℕ))+1)+1)) ∧
        C⁻¹ * |p.1| ^ (c ^ (2 : ℕ)) ≤ ΩE p ∧ ΩE p ≤ C * |p.1| ^ (c ^ (2 : ℕ)) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 3 →
          |((partialV E)^[j] (fun p => Real.log (ΩE p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*((c ^ (2 : ℕ))+1))) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 3 →
          |((partialV E)^[j] φE) p| ≤
            C * |p.1| ^ ((j : ℝ)*((c ^ (2 : ℕ))+1))) ∧
        |partialU E φE p| ≤ C * |p.1| ^ (-1 : ℝ))) :
    (∀ p ∈ E,
            let lΩ : ℝ × ℝ → ℝ := fun q => Real.log (Ω q)
            |r p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU PT r p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            C⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV PT r p ∧
            partialV PT r p ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |r p| ≤ C * |p.1| ∧
            |partialV PT r p| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialV PT (partialV PT r) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1) + 1) ∧
            |partialV PT (partialV PT (partialV PT r)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1) + 1) ∧
            |partialV PT (partialV PT (partialV PT (partialV PT r))) p| ≤
              C * |p.1| ^ (4 * (c ^ 2 + 1) + 1) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialV PT lΩ p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV PT (partialV PT lΩ) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
            |partialV PT (partialV PT (partialV PT lΩ)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
            |partialV PT φ p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV PT (partialV PT φ) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
            |partialV PT (partialV PT (partialV PT φ)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
            |partialU PT φ p| ≤ C * |p.1| ^ (-1 : ℝ)) := by
  let L := fun p => Real.log (Ω p)
  let LE := fun p => Real.log (ΩE p)
  have hLog : ContDiffOn ℝ 3 L PT :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have eL : EqOn L LE E := fun _ hp => congrArg Real.log (eΩ hp)
  intro p hp
  have pPT := hSub hp
  have vEq {f g : ℝ × ℝ → ℝ} {j : ℕ} (hf : ContDiffOn ℝ j f PT) (he : EqOn f g E) :
      ((partialV PT)^[j] f) p = ((partialV E)^[j] g) p :=
    (CovRootA.iteratePartialV_subset hSub hs.2.1 hE j hf hp).symm.trans
      (B0ChainC.b0_iterateV_congr he j hp)
  have uEq {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f PT) (he : EqOn f g E) :
      partialU PT f p = partialU E g p :=
    (Model2.partialU_subset hSub hE hp (hf.differentiableOn (by norm_num) _ pPT)).symm.trans
      (partialU_congr he hp)
  obtain ⟨hr0,hrU,hVrLo,hVrHi,hVr,hΩLo,hΩHi,hL,hφ,hφU⟩ := hRows p hp
  have hr := hs.2.2.2.1
  have hφreg := hs.2.2.2.2.1
  have h₁ : c ^ 2 + 1 + 1 = c ^ 2 + 2 := by ring
  simp only [sub_neg_eq_add,neg_div]
  have hv : partialV PT r p = partialV E rE p := vEq (hr.of_le (by norm_num)) er (j := 1)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [er hp]; exact hr0
  · rw [uEq (hr.of_le (by norm_num)) er]; exact hrU
  · rwa [hv]
  · rwa [hv]
  · rw [er hp]; simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,
      Real.rpow_one] using hVr 0 (by decide)
  · rw [hv]
    simpa only [Function.iterate_one,Nat.cast_one,one_mul,h₁] using hVr 1 (by decide)
  · change |((partialV PT)^[2] r) p| ≤ _
    rw [vEq (hr.of_le (by norm_num)) er (j := 2)]
    simpa only [Nat.cast_ofNat] using hVr 2 (by decide)
  · change |((partialV PT)^[3] r) p| ≤ _
    rw [vEq (hr.of_le (by norm_num)) er (j := 3)]
    simpa only [Nat.cast_ofNat] using hVr 3 (by decide)
  · change |((partialV PT)^[4] r) p| ≤ _
    rw [vEq hr er (j := 4)]
    simpa only [Nat.cast_ofNat] using hVr 4 (by decide)
  · rw [eΩ hp]; exact hΩLo
  · rw [eΩ hp]; exact hΩHi
  · change |((partialV PT)^[1] L) p| ≤ _
    rw [vEq (hLog.of_le (by norm_num)) eL (j := 1)]
    simpa only [Nat.cast_one,one_mul] using hL 1 (by decide)
  · change |((partialV PT)^[2] L) p| ≤ _
    rw [vEq (hLog.of_le (by norm_num)) eL (j := 2)]
    simpa only [Nat.cast_ofNat] using hL 2 (by decide)
  · change |((partialV PT)^[3] L) p| ≤ _
    rw [vEq hLog eL (j := 3)]
    simpa only [Nat.cast_ofNat] using hL 3 (by decide)
  · change |((partialV PT)^[1] φ) p| ≤ _
    rw [vEq (hφreg.of_le (by norm_num)) eφ (j := 1)]
    simpa only [Nat.cast_one,one_mul] using hφ 1 (by decide)
  · change |((partialV PT)^[2] φ) p| ≤ _
    rw [vEq (hφreg.of_le (by norm_num)) eφ (j := 2)]
    simpa only [Nat.cast_ofNat] using hφ 2 (by decide)
  · change |((partialV PT)^[3] φ) p| ≤ _
    rw [vEq hφreg eφ (j := 3)]
    simpa only [Nat.cast_ofNat] using hφ 3 (by decide)
  · rw [uEq (hφreg.of_le (by norm_num)) eφ]; exact hφU

end CriticalCollapse.Cond
