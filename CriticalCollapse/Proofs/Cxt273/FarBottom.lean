module

public import CriticalCollapse.Proofs.Cxt273.WeightedTrace
public import CriticalCollapse.Proofs.GC3.C3xGC3

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b ZClass
open scoped ENNReal

/-- Graph node C3-UPG#far-rectangle, bottom edge: the old closed triangle's tracked quantities give alpha Holder
third scalar data and beta Holder third lapse/fourth radius data on
the actual bottom edge. The distance eta/8 from the centre converts the
scalar weighted bound to the unweighted alpha bound. -/
theorem c3Upg_far_bottom {Λ R α τ eta : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hα : 1/2 < α ∧ α < 1) (hη : 0 < eta) (hητ : eta ≤ τ)
    (hD : centreTriangle 0 τ ⊆ D)
    (hreg : ContDiffOn ℝ 3 Ω (centreTriangle 0 τ) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 τ) ∧ ContDiffOn ℝ 3 φ (centreTriangle 0 τ))
    (hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) < ⊤)
    (hr : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) < ⊤)
    (hw : c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 τ))
      (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤) :
    let uB := τ-eta+eta/4
    let vB := τ-eta/2
    holderSemi1 α (Icc 0 uB) (iteratedDerivWithin 3 (fun u => φ (u,vB)) (Icc 0 uB)) < ⊤ ∧
    holderSemi1 (α-1/2) (Icc 0 uB) (iteratedDerivWithin 3 (fun u => Real.log (Ω (u,vB))) (Icc 0 uB)) < ⊤ ∧
    holderSemi1 (α-1/2) (Icc 0 uB) (iteratedDerivWithin 4 (fun u => r (u,vB)) (Icc 0 uB)) < ⊤ := by
  dsimp only
  let uB := τ-eta+eta/4
  let vB := τ-eta/2
  let A := rhoTDomain (centreTriangle 0 τ)
  let γ : ℝ → ℝ × ℝ := fun u => ((vB-u)/2,(u+vB)/2)
  have hu : 0 < uB := by dsimp [uB]; linarith
  have hτ : 0 < τ := hη.trans_le hητ
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ)
  have hcpt : IsCompact A := GC3.rhoTDomain_compact (LocPos.isCompact_centreTriangle 0 τ)
  have hmap : MapsTo γ (Icc 0 uB) A := by
    intro u hu'
    change 0 ≤ (γ u).2-(γ u).1 ∧ (γ u).2-(γ u).1 ≤ (γ u).2+(γ u).1 ∧
      (γ u).2+(γ u).1 ≤ τ
    dsimp [γ,uB,vB] at *
    exact ⟨by linarith [hu'.1],by linarith [hu'.2],by linarith⟩
  have hγ : ∀ u, HasDerivAt γ (-1/2,1/2) u := by
    intro u
    convert (((hasDerivAt_const u vB).sub (hasDerivAt_id u)).div_const 2).prodMk
      (((hasDerivAt_id u).add (hasDerivAt_const u vB)).div_const 2) using 1 <;> norm_num [γ]
  have hlip : ∀ x ∈ Icc 0 uB, ∀ y ∈ Icc 0 uB, zDist (γ x) (γ y) ≤ |x-y| := by
    intro x _ y _
    dsimp only [zDist,γ]
    apply Real.sqrt_le_iff.mpr
    refine ⟨abs_nonneg _,?_⟩
    nlinarith [sq_abs (x-y)]
  have hρ : ∀ x ∈ Icc 0 uB, eta/8 ≤ (γ x).1 := by
    intro x hx
    dsimp [γ,uB,vB] at *
    linarith [hx.2]
  have heq (f : ℝ × ℝ → ℝ) : (pullbackRhoT f ∘ γ) = (fun u => f (u,vB)) := by
    funext u
    change f ((γ u).2-(γ u).1,(γ u).2+(γ u).1) = f (u,vB)
    congr 1
    dsimp [γ]
    ext <;> dsimp <;> ring
  have hs := affine_trace_holder_of_weighted hu hA hcpt (contDiffOn_pullbackRhoT hreg.2.2)
    hγ hmap (by norm_num) (by norm_num) ⟨by linarith only [hα.1],hα.2.le⟩
    (by positivity : 0 < eta/8) hρ hlip hp
  have hω := contDiffOn_pullbackRhoT (hreg.1.log
    (fun p hp' => (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p (hD hp')).ne'))
  have hsw := affine_trace_holder_of_holder hu hA hω hγ hmap (by norm_num) (by norm_num)
    (by linarith only [hα.1] : 0 ≤ α-1/2) hlip hw
  have hsr := affine_trace_holder_of_holder hu hA (contDiffOn_pullbackRhoT hreg.2.1)
    hγ hmap (by norm_num) (by norm_num) (by linarith only [hα.1] : 0 ≤ α-1/2) hlip hr
  rw [heq] at hs hsw hsr
  exact ⟨hs,hsw,hsr⟩

end CriticalCollapse.Cxt273
