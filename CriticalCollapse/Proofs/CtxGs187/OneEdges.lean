module

public import CriticalCollapse.Proofs.CtxGs187.OneTools

@[expose] public section

namespace CriticalCollapse.CtxGs187

open Set CentreExt CextO CextO2 CtxHol ZClass DoubleNull BdBondi Loc4b
open scoped ENNReal

/-- Graph node CTX-STRIP, level-one far-edge inputs: on the far band
`[0,τ-3ε] × [τ-2ε,τ]`, the six tangential level-one edge seminorms `E₁` are bounded by the
previous-triangle `𝒯₁(τ-ε) ≤ C`, the data norm `M` and (K):
left edge (in `C`) from the explicit model data (GT-06), bottom edge `{v = τ-2ε}` from `𝒯₁(τ-ε)` at
`ρ ≥ ε/2` (with `[f]_α ≤ ρ₀^{-1/2}⟨f⟩ + 4ρ₀^{-α}|f|₀`, `|∂φ| ≤ K`). -/
theorem ctxStrip_farEdgeOne {Λ R a α K M ε τ C : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω2 r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω2 r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα0 : 1/2 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hε : 0 < ε) (hτε : 3*ε < τ) (hτa : τ < a) (haR : a ≤ 2*R)
    (hTop : truncatedTopOne α (τ-ε) Ω2 r φ ≤ ENNReal.ofReal C) :
    edgeOne α 0 (τ-3*ε) (τ-2*ε) τ Ω2 r φ ≤
      ENNReal.ofReal (((ε/2)^(-(1/2:ℝ))*C + 4*(ε/2)^(-α)*K) + M/4*(2*ε)^(1-α) + C +
        (K^2+a*K*M/2)*(2*ε)^(1-(α-1/2)) + C + 0) := by
  -- geometry
  let Q := centreTriangle 0 (τ-ε)
  let S := rhoTDomain Q
  let I := Icc (0:ℝ) (τ-3*ε)
  let J := Icc (τ-2*ε) τ
  have hprev : τ-ε ∈ Ioo 0 a := ⟨by linarith, by linarith⟩
  have hQlow : Q ⊆ lowerRegion a D := truncatedTriangle_subset_lowerRegion hdev hfill hprev.2
  have hQD : Q ⊆ D := fun _ hp => (hQlow hp).2.2.2
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hprev.1
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by linarith)
  have hmap : ∀ x ∈ I, (x,τ-2*ε) ∈ Q := fun x hx => ⟨hx.1, by linarith [hx.2], by linarith⟩
  have hAS : ∀ x ∈ I, rhoTMap (x,τ-2*ε) ∈ S := fun x hx => by
    change rhoTInv (rhoTMap (x,τ-2*ε)) ∈ Q; rw [rhoTInv_rhoTMap]; exact hmap x hx
  have hs := hdev.2.2.2.2.2.1
  have hφD : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1
  have hωD : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) D :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hrD : ContDiffOn ℝ 3 r D := hs.2.2.2.1
  -- the three summands of 𝒯₁(τ-ε)
  have hT : topOne α S (pullbackRhoT (fun p => Real.log (Ω2 p))) (pullbackRhoT r)
      (pullbackRhoT φ) ≤ ENNReal.ofReal C := hTop
  unfold topOne at hT
  have hX := (le_self_add.trans le_self_add).trans hT
  have hY := (le_add_self.trans le_self_add).trans hT
  have hZ := le_add_self.trans hT
  -- (1) scalar, bottom edge
  have hρ₀ : (0:ℝ) < ε/2 := by linarith
  let A : Set (ℝ × ℝ) := {q | q ∈ S ∧ ε/2 ≤ q.1}
  have hAA : ∀ x ∈ I, rhoTMap (x,τ-2*ε) ∈ A := fun x hx =>
    ⟨hAS x hx, by change ε/2 ≤ (τ-2*ε-x)/2; linarith [hx.2]⟩
  have hsupφ : ∀ q ∈ S, |partialU S (pullbackRhoT φ) q| ≤ K ∧
      |partialV S (pullbackRhoT φ) q| ≤ K := by
    intro q hq
    have hp : rhoTInv q ∈ Q := hq
    have hdf : DifferentiableWithinAt ℝ φ Q (rhoTInv q) :=
      (hφD.differentiableOn (by norm_num)).mono hQD _ hp
    have hE := uniqueDiffOn_rhoTDomain hQ _ hq
    have hdD : DifferentiableWithinAt ℝ φ D (rhoTInv q) :=
      hφD.differentiableOn (by norm_num) _ (hQD hp)
    have eu : partialU Q φ (rhoTInv q) = partialU D φ (rhoTInv q) :=
      congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0))
        (fderivWithin_subset hQD (hQ _ hp) hdD)
    have ev : partialV Q φ (rhoTInv q) = partialV D φ (rhoTInv q) :=
      congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
        (fderivWithin_subset hQD (hQ _ hp) hdD)
    have hK := hb.scalar _ (hQlow hp)
    rw [partialU_pullbackRhoT hE hdf, partialV_pullbackRhoT hE hdf, eu, ev]
    constructor
    · exact (abs_sub _ _).trans (by linarith)
    · exact (abs_add_le _ _).trans (by linarith)
  have hφA : ∀ b : Bool, holderSemi α A (pd S b (pullbackRhoT φ)) ≤
      ENNReal.ofReal ((ε/2)^(-(1/2:ℝ))*C + 4*(ε/2)^(-α)*K) := by
    intro b
    have hz : zSemi α A (pd S b (pullbackRhoT φ)) ≤ ENNReal.ofReal C := by
      refine (zSemi_mono_congr (fun _ hq => hq.1) (fun _ _ => rfl) α).trans (le_trans ?_ hX)
      cases b
      · exact le_max_right _ _
      · exact le_max_left _ _
    have hsn : supNorm A (pd S b (pullbackRhoT φ)) ≤ ENNReal.ofReal K := by
      apply supNorm_le_ofReal
      intro q hq
      cases b
      · exact (hsupφ q hq.1).2
      · exact (hsupφ q hq.1).1
    calc holderSemi α A (pd S b (pullbackRhoT φ)) ≤
        ENNReal.ofReal ((ε/2)^(-(1/2:ℝ)))*zSemi α A (pd S b (pullbackRhoT φ)) +
        ENNReal.ofReal (4*(ε/2)^(-α))*supNorm A (pd S b (pullbackRhoT φ)) :=
          CextO2.holderSemi_le_zSemi_away hρ₀ (by linarith) hα1.le (fun _ hq => hq.2)
      _ ≤ ENNReal.ofReal ((ε/2)^(-(1/2:ℝ)))*ENNReal.ofReal C +
          ENNReal.ofReal (4*(ε/2)^(-α))*ENNReal.ofReal K := by gcongr
      _ = _ := by
        have hK0 : 0 ≤ K := (abs_nonneg _).trans (hsupφ _ (hAS 0 ⟨le_rfl, by linarith⟩)).1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have e1 : holderSemi1 α I (iteratedDerivWithin 1 (fun u => φ (u,τ-2*ε)) I) ≤
      ENNReal.ofReal ((ε/2)^(-(1/2:ℝ))*C + 4*(ε/2)^(-α)*K) :=
    horizontal_first_holder_of_canonical hQ hI ((hφD.mono hQD).differentiableOn (by norm_num))
      hmap hAA (by linarith) (by
        have hK0 : 0 ≤ K := (abs_nonneg _).trans (hsupφ _ (hAS 0 ⟨le_rfl, by linarith⟩)).1
        positivity) (hφA true) (hφA false)
  -- (2) scalar, left edge
  have hcone : ∀ v ∈ J, (0,v) ∈ D := fun v hv =>
    hdev.2.2.2.2.1 ⟨rfl, by linarith [hv.1], hv.2.trans (by linarith)⟩
  have hline (t : ℝ) : HasDerivWithinAt (fun v : ℝ => ((0,v) : ℝ × ℝ)) (0,1) J t := by
    simpa using ((hasDerivAt_const t 0).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hderiv2 : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 2 g J → ∀ t ∈ J,
      HasDerivWithinAt (iteratedDerivWithin 1 g J) (iteratedDerivWithin 2 g J t) J t := by
    intro g hg t ht
    have hgd : ContDiffOn ℝ 1 (derivWithin g J) J := hg.derivWithin hJ (by norm_num)
    have h := (hgd.differentiableOn (by norm_num) _ ht).hasDerivWithinAt
    simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_zero, iteratedDerivWithin_one]
      using h
  have hfφ : ContDiffOn ℝ 2 (fun v => φ (0,v)) J :=
    hφD.comp (contDiffOn_const.prodMk contDiffOn_id) hcone
  have hφ2 : ∀ t ∈ J, |iteratedDerivWithin 2 (fun v => φ (0,v)) J t| ≤ M/4 := by
    have hh := (ctxStrip_coneScalarEdge hdev hd hNorm (by linarith) hα1.le hM
      (by linarith : (0:ℝ) < τ-2*ε) le_rfl (by linarith : τ-2*ε < τ) (by linarith)).1
    intro t ht
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ M/4)).mp
    exact (le_iSup₂_of_le t ht le_rfl).trans hh
  have e2 : holderSemi1 α J (iteratedDerivWithin 1 (fun v => φ (0,v)) J) ≤
      ENNReal.ofReal (M/4*(2*ε)^(1-α)) := by
    have h := holderSemi1_le_of_deriv_bound hα1.le (by positivity) (hderiv2 hfφ) hφ2
    rwa [show τ-(τ-2*ε) = 2*ε by ring] at h
  -- (3) log-lapse, bottom edge
  have e3 : holderSemi1 (α-1/2) I
      (iteratedDerivWithin 1 (fun u => Real.log (Ω2 (u,τ-2*ε))) I) ≤ ENNReal.ofReal C :=
    horizontal_first_holder_of_canonical (A := S) (f := fun p => Real.log (Ω2 p)) hQ hI
      ((hωD.mono hQD).differentiableOn (by norm_num)) hmap hAS (by linarith) hC
      ((le_max_left _ _).trans hY) ((le_max_right _ _).trans hY)
  -- (4) log-lapse, left edge
  have hfω : ContDiffOn ℝ 2 (fun v => Real.log (Ω2 (0,v))) J :=
    hωD.comp (contDiffOn_const.prodMk contDiffOn_id) hcone
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hsupφ _ (hAS 0 ⟨le_rfl, by linarith⟩)).1
  have ha0 : 0 ≤ a := by linarith
  have hKa : 0 ≤ K^2+a*K*M/2 := by positivity
  have hω2 : ∀ t ∈ J, |iteratedDerivWithin 2 (fun v => Real.log (Ω2 (0,v))) J t| ≤
      K^2+a*K*M/2 := by
    have hh := ctxStrip_coneLogLapseSup hdev hb hd hNorm (by linarith) hα1.le hM
      (by linarith : (0:ℝ) < τ-2*ε) (by linarith : τ-2*ε < τ) (by linarith) hτa.le
    intro t ht
    apply (ENNReal.ofReal_le_ofReal_iff hKa).mp
    exact (le_iSup₂_of_le t ht le_rfl).trans hh
  have e4 : holderSemi1 (α-1/2) J (iteratedDerivWithin 1 (fun v => Real.log (Ω2 (0,v))) J) ≤
      ENNReal.ofReal ((K^2+a*K*M/2)*(2*ε)^(1-(α-1/2))) := by
    have h := holderSemi1_le_of_deriv_bound (γ := α-1/2) (by linarith) hKa (hderiv2 hfω) hω2
    rwa [show τ-(τ-2*ε) = 2*ε by ring] at h
  -- (5) radius, bottom edge
  have e5 : holderSemi1 (α-1/2) I (iteratedDerivWithin 2 (fun u => r (u,τ-2*ε)) I) ≤
      ENNReal.ofReal C := by
    apply horizontal_second_holder_of_canonical (A := S) hQ
      (fun _ hp => mem_closure_interior_centreTriangle hprev.1 hp) hI
      ((hrD.mono hQD).of_le (by norm_num)) hmap hAS (by linarith) hC
    intro i
    refine le_trans ?_ hZ
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  -- (6) radius, left edge: r = v/2 on C
  have e6 : holderSemi1 (α-1/2) J (iteratedDerivWithin 2 (fun v => r (0,v)) J) ≤
      ENNReal.ofReal 0 := by
    have he : EqOn (fun v => r (0,v)) (fun v => v/2) J := by
      intro v hv
      exact (hdev.2.2.2.2.2.2.2.2 (0,v) ⟨rfl, by linarith [hv.1], hv.2.trans (by linarith)⟩).1
    have hder : ∀ v ∈ J, iteratedDerivWithin 2 (fun v => r (0,v)) J v = 0 := by
      intro v hv
      rw [iteratedDerivWithin_congr he hv]
      have heq : (fun v : ℝ => v/2) = (fun v : ℝ => (1/2)*id v) := by
        funext v; simp only [id_eq]; ring
      rw [heq, iteratedDerivWithin_const_mul_field,
        iteratedDerivWithin_id (h := hJ) (hx := hv)]
      norm_num
    apply holderSemi1_le_of_pair_bound
    intro x hx y hy _
    rw [hder x hx, hder y hy]
    simp
  -- sum
  unfold edgeOne
  dsimp only
  calc _ ≤ ENNReal.ofReal ((ε/2)^(-(1/2:ℝ))*C + 4*(ε/2)^(-α)*K) +
        ENNReal.ofReal (M/4*(2*ε)^(1-α)) + ENNReal.ofReal C +
        ENNReal.ofReal ((K^2+a*K*M/2)*(2*ε)^(1-(α-1/2))) + ENNReal.ofReal C +
        ENNReal.ofReal 0 := by gcongr
    _ = _ := by
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
