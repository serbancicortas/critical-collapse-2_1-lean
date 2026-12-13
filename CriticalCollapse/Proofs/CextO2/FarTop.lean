module

public import CriticalCollapse.Proofs.CextO2.TopBridge
public import CriticalCollapse.Proofs.CextO2.FarHol

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO BdBondi CtxHol ZClass
open scoped ENNReal

/-- Graph node CTX-STRIP, rho-t geometry (721):
the far band lies in the rho-t box [0,a] squared. -/
theorem ctxStrip_farChart_bounds {a ε τ : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hτ : τ ≤ a)
    {x : ℝ × ℝ} (hx : x ∈ rhoTDomain (farBand ε τ)) :
    0 ≤ x.1 ∧ x.1 ≤ a ∧ 0 ≤ x.2 ∧ x.2 ≤ a := by
  have hs := ctxStrip_far_separation hx
  have hu0 := hx.1.1
  have hu1 := hx.1.2
  have hv1 := hx.2.2
  dsimp [rhoTInv] at hu0 hu1 hv1 hs
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Graph node CTX-STRIP, rho-t geometry (721):
the Euclidean diameter of the far band is at most 2a. -/
theorem ctxStrip_farChart_diameter {a ε τ : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hτ : τ ≤ a)
    {x y : ℝ × ℝ} (hx : x ∈ rhoTDomain (farBand ε τ))
    (hy : y ∈ rhoTDomain (farBand ε τ)) : zDist x y ≤ 2*a := by
  have hbX := ctxStrip_farChart_bounds ha hε hτ hx
  have hbY := ctxStrip_farChart_bounds ha hε hτ hy
  apply (zDist_le_twice_dist x y).trans
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩)
    (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- Graph node CTX-STRIP, completed HOL-to-topTwo step
: source (K), landed P1 and landed HOL give the
actual topTwo bound in terms of the exact tangential edge quantities.
The only missing STRIP step is their transfer from the source data and old
triangle; no BaseBounds or top-order finiteness premise is retained. -/
theorem ctxStrip_farTopTwo (K a L ε : ℝ) (hK : 0 < K) (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Λ R α τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ| = L → 1/2 < α → α < 1 → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      topTwo α (rhoTDomain (farBand ε τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
        (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C *
          (1+edgeTwoSup 0 (τ-3*ε) (τ-2*ε) τ Ω r φ+
            edgeTwo α 0 (τ-3*ε) (τ-2*ε) τ Ω r φ) := by
  obtain ⟨_,C₂,_,hC₂,hH⟩ := ctxStrip_farHol K a L ε hK ha hε
  let F := 1+Real.sqrt (2*a)+Real.sqrt a
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨(1+F)*C₂,mul_nonneg (by positivity) hC₂,?_⟩
  intro Λ R α τ d D Ω r φ hΛ hα0 hα1 hτ0 hτa hdev hfill hb
  have hh := hH Λ R α τ d D Ω r φ hΛ hα0 hα1 hτ0 hτa hdev hfill hb
  let E := 1+edgeTwoSup 0 (τ-3*ε) (τ-2*ε) τ Ω r φ+
    edgeTwo α 0 (τ-3*ε) (τ-2*ε) τ Ω r φ
  have hS : interiorTwoSup (farBand ε τ) Ω r φ ≤ ENNReal.ofReal C₂*E :=
    hh.2.1.trans (mul_le_mul_of_nonneg_left
      (show 1+edgeTwoSup 0 (τ-3*ε) (τ-2*ε) τ Ω r φ ≤ E from le_self_add) (by positivity))
  have hT := topTwo_le_hol (α := α) (Ω := Ω) (r := r) (φ := φ)
    (fun _ hx _ hy => ctxStrip_farChart_diameter ha hε.le hτa.le hx hy)
    (fun _ hx => (ctxStrip_farChart_bounds ha hε.le hτa.le hx).2.1)
  calc _ ≤ interiorTwoSup (farBand ε τ) Ω r φ +
        ENNReal.ofReal F*interiorHolder 2 α (farBand ε τ) Ω r φ := hT
    _ ≤ ENNReal.ofReal C₂*E + ENNReal.ofReal F*(ENNReal.ofReal C₂*E) :=
        add_le_add hS (by gcongr; exact hh.2.2)
    _ = ENNReal.ofReal ((1+F)*C₂)*E := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1+F),ENNReal.ofReal_add (by norm_num) hF]
        simp only [ENNReal.ofReal_one]
        ring

end CriticalCollapse.CextO2
