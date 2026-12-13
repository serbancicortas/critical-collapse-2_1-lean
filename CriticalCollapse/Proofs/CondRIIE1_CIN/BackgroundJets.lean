module

public import CriticalCollapse.Proofs.CondRIIE1_CIN.Jets
public import CriticalCollapse.Proofs.B0ChainB.PaperChart

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdBondi RiiEps

set_option autoImplicit false

/-- Once the fixed inverse reads the scalar on a negative cone segment,
its within-interval derivatives are the corresponding frozen radial jets. -/
theorem cin_background_bondi_jets {n : ℕ} (hn : 4 ≤ n)
    {Λ u V₀ a b : ℝ} {Ωb rb φb : ℝ × ℝ → ℝ}
    (hu : u < 0) (hV₀ : 0 < V₀) (hab : a < b) (hb : b < 0)
    (hcontain : Icc a b ⊆ Icc (u / 2) 0)
    (hsol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ωb rb φb)
    (hpos : ∀ v ∈ Icc a b, 0 < partialV (b0P n u V₀) rb (u, b0Vchart n v)) :
    let r := rb ∘ toUV n
    let φ := φb ∘ toUV n
    let J := Icc 0 (rb (u, V₀))
    let f := backgroundConeData n u V₀ rb φb
    ContDiffOn ℝ 3 f J → 0 < rb (u, V₀) →
    (∀ v ∈ Icc a b, r (u, v) ∈ J) →
    (∀ v ∈ Icc a b, f (r (u, v)) = φ (u, v)) →
    ∀ i : ℕ, i ≤ 2 → ∀ v ∈ Icc a b,
      iteratedDerivWithin i f J (r (u, v)) = ((radial (b0D u) r)^[i] φ) (u, v) := by
  intro r φ J f hf hEnd hmem hvalues i hi v hv
  obtain ⟨hPaper, hV⟩ := B0ChainB.paperChart_solutionAndPartialV hn hu hV₀ hsol
  have hmap : MapsTo (fun w : ℝ => (u, w)) (Icc a b) (b0D u) := by
    intro w hw
    exact ⟨le_rfl, by linarith [(hcontain hw).1], hw.2.trans_lt hb⟩
  have hpos' : ∀ w ∈ Icc a b, 0 < partialV (b0D u) r (u, w) := by
    intro w hw
    change 0 < partialV (b0D u) (fun p => rb (toUV n p)) (u, w)
    rw [hV (u, w) (hmap hw)]
    exact div_pos (hpos w hw) (by
      have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hz := abs_pos.mpr (b0Vchart_neg (n := n) (hw.2.trans_lt hb)).ne
      change 0 < 2 * (n : ℝ) * |b0Vchart n w| ^ (2 * (n : ℝ) - 1)
      positivity)
  obtain ⟨hMono, hImage, _, hJets⟩ := cin_slice_jets hab hmap hPaper.2.1
    (hPaper.2.2.2.1.of_le (by norm_num)) (hPaper.2.2.2.2.1.of_le (by norm_num)) hpos'
  let K := (fun w => r (u, w)) '' Icc a b
  have hsub : K ⊆ J := by rintro ρ ⟨w, hw, rfl⟩; exact hmem w hw
  have heq : EqOn (radialSliceData r φ u a b) f K := by
    rintro ρ ⟨w, hw, rfl⟩
    have hinv : Function.invFunOn (fun v => r (u, v)) (Icc a b) (r (u, w)) = w :=
      hMono.injOn.leftInvOn_invFunOn hw
    change φ (u, Function.invFunOn (fun v => r (u, v)) (Icc a b) (r (u, w))) = f (r (u, w))
    rw [hinv, hvalues w hw]
  have hvK : r (u, v) ∈ K := mem_image_of_mem _ hv
  have hstrict := hMono (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
    (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩) hab
  have hre : iteratedDerivWithin i f K (r (u, v)) = iteratedDerivWithin i f J (r (u, v)) := by
    change K = _ at hImage
    rw [hImage] at hsub hvK ⊢
    exact radial_restriction_jets (k := 3) hstrict hEnd hsub hf i (by omega) _ hvK
  exact hre.symm.trans ((iteratedDerivWithin_congr (n := i) heq hvK).symm.trans (hJets i hi v hv))

end CriticalCollapse.Cond
