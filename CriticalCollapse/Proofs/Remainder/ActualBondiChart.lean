module

public import CriticalCollapse.Proofs.Remainder.BondiBounds

@[expose] public section
namespace CriticalCollapse.Remainder
open Set P66ExtA

/-- EXT-BD2, EXTE-CLOSE §§5.2–5.3: construct the actual closed
Bondi slice, its inverse, all pullbacks and their three transport equations
from the frozen double-null solution. Outgoing jets are identified with
the original within-domain spacetime derivatives, including endpoints. -/
theorem exterior_bondi_chart {Λ : ℝ} (hΛ : Λ ≤ 0)
    (a b W : ℝ) (hab : a < b) (hW : 0 < W)
    (Ω r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 3 Λ (exteriorRectangle a b W) Ω r φ)
    (hrPos : ∀ p ∈ exteriorRectangle a b W, 0 < r p)
    (hvPos : ∀ p ∈ exteriorRectangle a b W, 0 < partialV (exteriorRectangle a b W) r p) :
    let Q := exteriorRectangle a b W
    let I := Icc (0:ℝ) W
    ∀ u ∈ Icc a b,
      let R := fun v => r (u,v)
      let J := Icc (R 0) (R W)
      let V := Function.invFunOn R I
      let γ := fun ρ => Gt36.bondiGamma Q Ω r (u,V ρ)
      let g := fun ρ => Gt36.bondiGammabar Q r (u,V ρ)
      let Φ := fun ρ => φ (u,V ρ)
      let N := fun ρ => partialU Q φ (u,V ρ)
      R 0 < R W ∧ MapsTo R I J ∧
      ContDiffOn ℝ 2 R I ∧ ContDiffOn ℝ 3 Φ J ∧
      ContDiffOn ℝ 3 γ J ∧ ContDiffOn ℝ 3 g J ∧
      EqOn (Φ ∘ R) (fun v => φ (u,v)) I ∧
      (∀ v ∈ I,
        γ (R v) = Ω (u,v)/derivWithin R I v ∧
        g (R v) = -2*partialU Q r (u,v) ∧
        N (R v) = partialU Q φ (u,v) ∧
        derivWithin R I v = partialV Q r (u,v) ∧
        iteratedDerivWithin 2 R I v = ((partialV Q)^[2] r) (u,v) ∧
        derivWithin (fun v => φ (u,v)) I v = partialV Q φ (u,v) ∧
        iteratedDerivWithin 2 (fun v => φ (u,v)) I v = ((partialV Q)^[2] φ) (u,v)) ∧
      ∀ ρ ∈ J,
        derivWithin γ J ρ = γ ρ*ρ*(derivWithin Φ J ρ)^2 ∧
        derivWithin g J ρ = |Λ| *ρ*γ ρ ∧
        derivWithin N J ρ = (g ρ*derivWithin Φ J ρ/2-N ρ)/(2*ρ) := by
  let Q := exteriorRectangle a b W
  let I := Icc (0 : ℝ) W
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hW
  have hQ : UniqueDiffOn ℝ Q := hsol.2.1
  have hQClosure : Q ⊆ closure (interior Q) := by
    change Icc a b ×ˢ Icc 0 W ⊆ _
    rw [show interior Q = Ioo a b ×ˢ Ioo 0 W by
      simp only [Q, exteriorRectangle, interior_prod_eq, interior_Icc],
      closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hW.ne]
  obtain ⟨_,hΓ,hG,_⟩ := Gt36.gt36_forward_regularity hsol hvPos
  have hNQ : ContDiffOn ℝ 2 (partialU Q φ) Q :=
    Calc.contDiffOn_partialU hQ hsol.2.2.2.2.1
  dsimp only
  intro u hu
  let R : ℝ → ℝ := fun v => r (u,v)
  have slice {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f Q) :
      ContDiffOn ℝ k (fun v => f (u,v)) I :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hv => ⟨hu,hv⟩)
  have jet {k : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f Q)
      (v : ℝ) (hv : v ∈ I) :
      ((partialV Q)^[k] f) (u,v) = iteratedDerivWithin k (fun v => f (u,v)) I v :=
    GGGou2.iterate_partialV_edge hI hQ hu k hf v hv
  have hR := slice hsol.2.2.2.1
  have dR (v : ℝ) (hv : v ∈ I) : derivWithin R I v = partialV Q r (u,v) := by
    simpa only [Function.iterate_one, iteratedDerivWithin_one] using
      (jet (hsol.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 r Q) v hv).symm
  have hRPos (v : ℝ) (hv : v ∈ I) : 0 < derivWithin R I v := by
    rw [dR v hv]
    exact hvPos (u,v) ⟨hu,hv⟩
  obtain ⟨hRW,hImage,hmapV,hleft,hright,hV⟩ := radialChart_interval hW hR hRPos
  let J := Icc (R 0) (R W)
  let V := Function.invFunOn R I
  let γ : ℝ → ℝ := fun ρ => Gt36.bondiGamma Q Ω r (u,V ρ)
  let g : ℝ → ℝ := fun ρ => Gt36.bondiGammabar Q r (u,V ρ)
  let Φ : ℝ → ℝ := fun ρ => φ (u,V ρ)
  let N : ℝ → ℝ := fun ρ => partialU Q φ (u,V ρ)
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hRW
  have hmapR : MapsTo R I J := by
    intro v hv
    change R v ∈ Icc (R 0) (R W)
    rw [← hImage]
    exact mem_image_of_mem R hv
  have hγ : ContDiffOn ℝ 3 γ J := (slice hΓ).comp (hV.of_le (by norm_num)) hmapV
  have hg : ContDiffOn ℝ 3 g J := (slice hG).comp (hV.of_le (by norm_num)) hmapV
  have hΦ : ContDiffOn ℝ 3 Φ J := (slice hsol.2.2.2.2.1).comp (hV.of_le (by norm_num)) hmapV
  have hN : ContDiffOn ℝ 2 N J := (slice hNQ).comp (hV.of_le (by norm_num)) hmapV
  have pull {f : ℝ × ℝ → ℝ} : EqOn ((fun ρ => f (u,V ρ)) ∘ R) (fun v => f (u,v)) I := by
    intro v hv
    simp only [Function.comp_apply, show V (R v) = v from hleft hv]
  have first {f : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
      (hf : ContDiffOn ℝ 1 f Q) (hF : ContDiffOn ℝ 1 F J)
      (hpull : EqOn (F ∘ R) (fun v => f (u,v)) I)
      (v : ℝ) (hv : v ∈ I) :
      derivWithin F J (R v) = partialV Q f (u,v) / partialV Q r (u,v) := by
    have hd := remainder_radialPullback_first hI hv hmapR (hF.differentiableOn (by norm_num) _ (hmapR hv))
      (hR.differentiableOn (by norm_num) v hv) (hRPos v hv).ne' hpull
    rw [dR v hv] at hd
    have hj := jet hf v hv
    simp only [Function.iterate_one, iteratedDerivWithin_one] at hj
    rw [← hj] at hd
    exact hd
  have hEquations (ρ : ℝ) (hρ : ρ ∈ J) :
      derivWithin γ J ρ = γ ρ*ρ*(derivWithin Φ J ρ)^2 ∧
      derivWithin g J ρ = |Λ| *ρ*γ ρ ∧
      derivWithin N J ρ = (g ρ*derivWithin Φ J ρ/2-N ρ)/(2*ρ) := by
    let v := V ρ
    have hv : v ∈ I := hmapV hρ
    have hRv : R v = ρ := hright hρ
    have hp : (u,v) ∈ Q := ⟨hu,hv⟩
    have hrp : 0 < r (u,v) := hrPos _ hp
    obtain ⟨hγeq,hgeq,hNeq⟩ := bondiPullback_equations hsol hΛ hp (hQClosure hp) hrp (hvPos _ hp)
    have hφfirst := first (hsol.2.2.2.2.1.of_le (by norm_num)) (hΦ.of_le (by norm_num)) pull v hv
    have hγfirst := first (hΓ.of_le (by norm_num)) (hγ.of_le (by norm_num)) pull v hv
    have hgfirst := first (hG.of_le (by norm_num)) (hg.of_le (by norm_num)) pull v hv
    have hNfirst := first (hNQ.of_le (by norm_num)) (hN.of_le (by norm_num)) pull v hv
    rw [hRv] at hφfirst hγfirst hgfirst hNfirst
    have hvne := (hvPos (u,v) hp).ne'
    change r (u,v) = ρ at hRv
    refine ⟨?_,?_,?_⟩
    · rw [hγfirst,hφfirst,hγeq]
      change _ = (Gt36.bondiGamma Q Ω r (u,v))*ρ*(_/_)^2
      rw [← hRv]
      dsimp only [Q] at hvne ⊢
      field_simp [hvne]
    · rw [hgfirst,hgeq]
      change _ = |Λ| *ρ*Gt36.bondiGamma Q Ω r (u,v)
      rw [← hRv]
      dsimp only [Q] at hvne ⊢
      field_simp [hvne]
    · rw [hNfirst,hφfirst,hNeq]
      change _ = (Gt36.bondiGammabar Q r (u,v)*(_/_)/2-partialU Q φ (u,v))/(2*ρ)
      rw [← hRv]
      exact mul_div_cancel_right₀ _ hvne
  refine ⟨hRW,hmapR,hR.of_le (by norm_num),hΦ,hγ,hg,pull,?_,hEquations⟩
  intro v hv
  refine ⟨?_,?_,?_,dR v hv,?_,?_,?_⟩
  · change Ω (u,V (R v))/partialV Q r (u,V (R v)) = _
    rw [show V (R v) = v from hleft hv,show derivWithin (fun v => r (u,v)) I v = partialV Q r (u,v) from dR v hv]
  · change -2*partialU Q r (u,V (R v)) = _
    rw [show V (R v) = v from hleft hv]
  · change partialU Q φ (u,V (R v)) = _
    rw [show V (R v) = v from hleft hv]
  · exact (jet (hsol.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 r Q) v hv).symm
  · simpa only [Function.iterate_one,iteratedDerivWithin_one] using
      (jet (hsol.2.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 1 φ Q) v hv).symm
  · exact (jet (hsol.2.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 φ Q) v hv).symm

end CriticalCollapse.Remainder
