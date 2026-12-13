module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenDefinitions
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.RiiEps.BondiSliceIdentification

@[expose] public section

namespace CriticalCollapse.Cond

open Set GammaCe

set_option autoImplicit false

/-- A scalar expression in the radius coordinate has the first two frozen
Bondi derivatives on the entire closed physical cone segment. -/
theorem regionIIEpsilonPart2_incomingRadialJets
    {D : Set (ℝ × ℝ)} {u a b : ℝ} (hab : a < b)
    {J : Set ℝ} {f : ℝ → ℝ} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D)
    (hCone : ∀ v ∈ Icc a b, (u,v) ∈ D)
    (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hPos : ∀ p ∈ D, 0 < partialV D r p)
    (hJ : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ 2 f J)
    (hMap : MapsTo (fun v => r (u,v)) (Icc a b) J)
    (hTrace : ∀ v ∈ Icc a b, f (r (u,v)) = φ (u,v)) :
    ∀ v ∈ Icc a b,
      iteratedDerivWithin 1 f J (r (u,v)) = bondiDr1 D r φ (u,v) ∧
      iteratedDerivWithin 2 f J (r (u,v)) = bondiDr2 D r φ (u,v) := by
  have hSlope : ∀ v ∈ Icc a b,
      HasDerivWithinAt (fun z => r (u,z)) (partialV D r (u,v)) (Icc a b) v :=
    fun v hv => trace_hasDerivWithinAt hCone (hr.differentiableOn (by norm_num) _ (hCone v hv))
  have hFirst (v : ℝ) (hv : v ∈ Icc a b) :
      derivWithin f J (r (u,v)) = bondiDr1 D r φ (u,v) := by
    have hDer := (hf.differentiableOn (by norm_num) _ (hMap hv)).hasDerivWithinAt
    have hChain := hDer.comp v (hSlope v hv) hMap
    have hPhysical := trace_hasDerivWithinAt hCone (hφ.differentiableOn (by norm_num) _ (hCone v hv))
    have hEq := (uniqueDiffOn_Icc hab v hv).eq_deriv _ hChain
      (hPhysical.congr_of_mem hTrace hv)
    exact (eq_div_iff (hPos _ (hCone v hv)).ne').2 hEq
  have hφV := DoubleNull.contDiffOn_partialV (n := 1) hφ hD
  have hrV := DoubleNull.contDiffOn_partialV (n := 1) hr hD
  have hDiff : ContDiffOn ℝ 1 (bondiDr1 D r φ) D :=
    hφV.div hrV (fun p hp => (hPos p hp).ne')
  have hf' := hf.derivWithin hJ (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  intro v hv
  have hDer := (hf'.differentiableOn one_ne_zero _ (hMap hv)).hasDerivWithinAt
  have hChain := hDer.comp v (hSlope v hv) hMap
  have hPhysical := trace_hasDerivWithinAt hCone (hDiff.differentiableOn one_ne_zero _ (hCone v hv))
  have hEq := (uniqueDiffOn_Icc hab v hv).eq_deriv _ hChain
    (hPhysical.congr_of_mem hFirst hv)
  refine ⟨by simpa only [iteratedDerivWithin_one] using hFirst v hv, ?_⟩
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDerivWithin_succ', iteratedDerivWithin_one]
  exact (eq_div_iff (hPos _ (hCone v hv)).ne').2 hEq

/-- Inclusion and jet comparison on the two radius intervals yield the
frozen incoming-cone clauses at all equal-radius pairs. -/
theorem regionIIEpsilonPart2_frozenIncomingComparison
    {P_full S2T : Set (ℝ × ℝ)} {uIn tildeVEps L V₀ C_in ε : ℝ}
    {rBgV φBgV rTε φTε : ℝ × ℝ → ℝ} {fBg fTε : ℝ → ℝ}
    {J Jε : Set ℝ}
    (hBgSlice : BondiConv2.fixedUSlice P_full uIn = Icc L V₀)
    (hBgImage : (fun V => rBgV (uIn,V)) '' Icc L V₀ = J)
    (hEpsImage : (fun W => rTε (uIn,W)) '' Icc tildeVEps 0 = Jε)
    (hBg : ∀ V ∈ Icc L V₀,
      fBg (rBgV (uIn,V)) = φBgV (uIn,V) ∧
      iteratedDerivWithin 1 fBg J (rBgV (uIn,V)) = bondiDr1 P_full rBgV φBgV (uIn,V) ∧
      iteratedDerivWithin 2 fBg J (rBgV (uIn,V)) = bondiDr2 P_full rBgV φBgV (uIn,V))
    (hEps : ∀ W ∈ Icc tildeVEps 0,
      fTε (rTε (uIn,W)) = φTε (uIn,W) ∧
      iteratedDerivWithin 1 fTε Jε (rTε (uIn,W)) = bondiDr1 S2T rTε φTε (uIn,W) ∧
      iteratedDerivWithin 2 fTε Jε (rTε (uIn,W)) = bondiDr2 S2T rTε φTε (uIn,W))
    (hConv : Jε ⊆ J ∧ ∀ ρ ∈ Jε, ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i fTε Jε ρ - iteratedDerivWithin i fBg J ρ| ≤ C_in * ε) :
    (∀ W ∈ Icc tildeVEps 0,
      ∃ V', (uIn,V') ∈ P_full ∧ rTε (uIn,W) = rBgV (uIn,V')) ∧
    (∀ W V', W ∈ Icc tildeVEps 0 → (uIn,V') ∈ P_full →
      rTε (uIn,W) = rBgV (uIn,V') →
      |φTε (uIn,W) - φBgV (uIn,V')| ≤ C_in * ε ∧
      |bondiDr1 S2T rTε φTε (uIn,W) - bondiDr1 P_full rBgV φBgV (uIn,V')| ≤ C_in * ε ∧
      |bondiDr2 S2T rTε φTε (uIn,W) - bondiDr2 P_full rBgV φBgV (uIn,V')| ≤ C_in * ε) := by
  have hm (W : ℝ) (hW : W ∈ Icc tildeVEps 0) : rTε (uIn,W) ∈ Jε :=
    hEpsImage ▸ mem_image_of_mem _ hW
  constructor
  · intro W hW
    obtain ⟨V,hV,hEq⟩ := hBgImage.symm ▸ hConv.1 (hm W hW)
    refine ⟨V, ?_, hEq.symm⟩
    change V ∈ BondiConv2.fixedUSlice P_full uIn
    rwa [hBgSlice]
  · intro W V hW hV hEq
    have hV' : V ∈ Icc L V₀ := hBgSlice ▸ hV
    obtain ⟨hB₀,hB₁,hB₂⟩ := hBg V hV'
    obtain ⟨hE₀,hE₁,hE₂⟩ := hEps W hW
    have h0 := hConv.2 _ (hm W hW) 0 (by omega)
    have h1 := hConv.2 _ (hm W hW) 1 (by omega)
    have h2 := hConv.2 _ (hm W hW) 2 le_rfl
    rw [← hEq] at hB₀
    change iteratedDerivWithin 1 fBg J (rBgV (uIn,V)) = _ at hB₁
    change iteratedDerivWithin 2 fBg J (rBgV (uIn,V)) = _ at hB₂
    rw [← hEq] at hB₁ hB₂
    exact ⟨by simpa only [iteratedDerivWithin_zero,hE₀,hB₀] using h0,
      by simpa only [hE₁,hB₁] using h1,
      by simpa only [hE₂,hB₂] using h2⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_incomingRadialJets
#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenIncomingComparison
