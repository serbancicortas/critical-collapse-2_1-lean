module

public import CriticalCollapse.Proofs.Remainder.ActualBondiChart
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Remainder
open Set P66ExtA

/-- EXT-BD2, EXTE-CLOSE §5.2: restricting the background solution
to the common rectangle preserves all Bondi jets on its actual closed
radial image. The original background solution domain is retained on the
right; equality of within-domain spacetime derivatives is proved first. -/
theorem exterior_bondi_domain_restriction {Λ a b W : ℝ}
    {D : Set (ℝ × ℝ)} (hab : a < b) (hW : 0 < W)
    (hSub : exteriorRectangle a b W ⊆ D)
    (Ω r φ : ℝ × ℝ → ℝ) (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hpos : ∀ p ∈ exteriorRectangle a b W,
      0 < partialV (exteriorRectangle a b W) r p) :
    let Q := exteriorRectangle a b W
    let I := Icc (0:ℝ) W
    ∀ u ∈ Icc a b,
      let R := fun v => r (u,v)
      let J := Icc (R 0) (R W)
      let V := Function.invFunOn R I
      let γ := fun ρ => Gt36.bondiGamma Q Ω r (u,V ρ)
      let γD := fun ρ => Gt36.bondiGamma D Ω r (u,V ρ)
      let g := fun ρ => Gt36.bondiGammabar Q r (u,V ρ)
      let gD := fun ρ => Gt36.bondiGammabar D r (u,V ρ)
      let N := fun ρ => partialU Q φ (u,V ρ)
      let ND := fun ρ => partialU D φ (u,V ρ)
      ∀ v ∈ I,
        (∀ i : ℕ, iteratedDerivWithin i γ J (R v) = iteratedDerivWithin i γD J (R v)) ∧
        g (R v) = gD (R v) ∧
        (∀ i : ℕ, iteratedDerivWithin i g J (R v) = iteratedDerivWithin i gD J (R v)) ∧
        N (R v) = ND (R v) ∧ derivWithin N J (R v) = derivWithin ND J (R v) := by
  intro Q I u hu
  dsimp only
  let R := fun v => r (u,v)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hW
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod hI
  have hsQ := Model2.isDoubleNullSolution_mono hs hSub hQ
  have hR : ContDiffOn ℝ 4 R I := hsQ.2.2.2.1.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun v hv => ⟨hu,hv⟩)
  have dR (v : ℝ) (hv : v ∈ I) : derivWithin R I v = partialV Q r (u,v) := by
    simpa only [R,Q,exteriorRectangle,I,Function.iterate_one,iteratedDerivWithin_one] using
      (GGGou2.iterate_partialV_edge hI hQ hu 1
        (hsQ.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 r Q) v hv).symm
  have hRpos (v : ℝ) (hv : v ∈ I) : 0 < derivWithin R I v := by
    rw [dR v hv]
    exact hpos (u,v) ⟨hu,hv⟩
  obtain ⟨hRW,hImage,hmapV,hleft,hright,hV⟩ := radialChart_interval hW hR hRpos
  let J := Icc (R 0) (R W)
  let V := Function.invFunOn R I
  have hp (ρ : ℝ) (hρ : ρ ∈ J) : (u,V ρ) ∈ Q := ⟨hu,hmapV hρ⟩
  have eU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) {p : ℝ × ℝ} (hp : p ∈ Q) :
      partialU Q f p = partialU D f p :=
    Model2.partialU_subset hSub hQ hp (hf.differentiableOn one_ne_zero _ (hSub hp))
  have eV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) {p : ℝ × ℝ} (hp : p ∈ Q) :
      partialV Q f p = partialV D f p :=
    Model2.partialV_subset hSub hQ hp (hf.differentiableOn one_ne_zero _ (hSub hp))
  have eqγ : EqOn (fun ρ => Gt36.bondiGamma Q Ω r (u,V ρ))
      (fun ρ => Gt36.bondiGamma D Ω r (u,V ρ)) J := by
    intro ρ hρ
    change Ω (u,V ρ)/partialV Q r (u,V ρ) = Ω (u,V ρ)/partialV D r (u,V ρ)
    rw [eV (hs.2.2.2.1.of_le (by norm_num)) (hp ρ hρ)]
  have eqg : EqOn (fun ρ => Gt36.bondiGammabar Q r (u,V ρ))
      (fun ρ => Gt36.bondiGammabar D r (u,V ρ)) J := by
    intro ρ hρ
    change -2*partialU Q r (u,V ρ) = -2*partialU D r (u,V ρ)
    rw [eU (hs.2.2.2.1.of_le (by norm_num)) (hp ρ hρ)]
  have eqN : EqOn (fun ρ => partialU Q φ (u,V ρ)) (fun ρ => partialU D φ (u,V ρ)) J := by
    intro ρ hρ
    exact eU (hs.2.2.2.2.1.of_le (by norm_num)) (hp ρ hρ)
  intro v hv
  have hRv : R v ∈ J := by
    change R v ∈ Icc (R 0) (R W)
    rw [← hImage]
    exact mem_image_of_mem R hv
  exact ⟨fun i => iteratedDerivWithin_congr eqγ hRv,eqg hRv,
    fun i => iteratedDerivWithin_congr eqg hRv,eqN hRv,derivWithin_congr eqN (eqN hRv)⟩

end CriticalCollapse.Remainder
