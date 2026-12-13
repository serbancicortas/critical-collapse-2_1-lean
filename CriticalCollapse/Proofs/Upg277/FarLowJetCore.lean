module

public import CriticalCollapse.Proofs.Upg277.LowJetTools
public import CriticalCollapse.Proofs.CtxHol3.ScalarTwo
public import CriticalCollapse.Proofs.CextO2.BaseBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 Loc4b CentreExt CtxHol
open scoped ENNReal

/-- Graph node C3-UPG(iv), low-only rectangle jet caps
(619–622): quantitative level-two HOL yields
all low jets required by the affine top-order estimate. The radius
cap stops at three, and both scalar and log-lapse caps stop at two.
All constants precede the fields and rectangle. -/
theorem c3Upg_low_jets_of_base (r0 k ell S V : ℝ)
    (hr0 : 0 < r0) (hk : 0 ≤ k) (hell : 1 ≤ ell) (hS : 0 ≤ S) (hV : 0 ≤ V) :
    ∃ B J : ℝ, 0 ≤ B ∧ 0 ≤ J ∧
    ∀ (Λ u0 u1 v0 v1 : ℝ), u0 < u1 → v0 < v1 → u1-u0 ≤ ell → v1-v0 ≤ ell →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u0 u1 ×ˢ Icc v0 v1
      IsDoubleNullSolution 2 Λ Q Ω r φ → BaseBounds Λ r0 k Q Ω r φ →
      edgeTwoSup u0 u1 v0 v1 Ω r φ ≤ ENNReal.ofReal S →
      (∀ p ∈ Q, |φ p| ≤ V) →
      |Λ| ≤ B ∧ JetDist 2 Q Ω (fun _ => 0) J ∧
      JetDist 3 Q r (fun _ => 0) B ∧ JetDist 2 Q φ (fun _ => 0) B ∧
      JetDist 2 Q (fun p => Real.log (Ω p)) (fun _ => 0) B := by
  obtain ⟨N,hN,hTop⟩ := Long.ctxHol_levelTwo_null_word_bounds r0 k hr0 ell hell
  let B := 1+k+N*(1+S)+V
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hkB : k ≤ B := by dsimp [B]; nlinarith [mul_nonneg hN.le hS]
  have hVB : V ≤ B := by dsimp [B]; nlinarith [mul_nonneg hN.le hS]
  have hNB : N*(1+S) ≤ B := by dsimp [B]; linarith
  obtain ⟨J,hJ,hExp⟩ := gt22_expJets_uniform 2 B k hB hk
  refine ⟨B,J,hB,hJ,?_⟩
  intro Λ u0 u1 v0 v1 hu hv hul hvl Ω r φ Q hs hb he hφ
  let ω := fun p => Real.log (Ω p)
  have hE : (edgeTwoSup u0 u1 v0 v1 Ω r φ).toReal ≤ S := by
    simpa only [ENNReal.toReal_ofReal hS] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  obtain ⟨hp,hw,hr⟩ := hTop Λ u0 u1 v0 v1 hu hv hul hvl Ω r φ hs hb
  have htopBound : N*(1+(edgeTwoSup u0 u1 v0 v1 Ω r φ).toReal) ≤ B :=
    (mul_le_mul_of_nonneg_left (by linarith) hN.le).trans hNB
  have hlow (p : ℝ × ℝ) (hp : p ∈ Q) := ctxHol_base_null_bounds hu hv hs hb hp
  have hωval (p : ℝ × ℝ) (hp : p ∈ Q) : |ω p| ≤ B := by
    obtain ⟨_,_,_,_,_,_,_,_,heΩ⟩ := hb
    have hh : Real.exp |ω p| ≤ k := by
      have hh := (ENNReal.ofReal_le_ofReal_iff hk).mp
        ((le_iSup₂_of_le p hp le_rfl).trans heΩ)
      simpa only [abs_of_pos (Real.exp_pos _)] using hh
    have hle := Real.add_one_le_exp |ω p|
    exact (by linarith : |ω p| ≤ k).trans hkB
  have one {f : ℝ × ℝ → ℝ} (h0 : ∀ p ∈ Q, |f p| ≤ B)
      (h1 : ∀ p ∈ Q, |partialU Q f p| ≤ k ∧ |partialV Q f p| ≤ k) :
      JetDist 1 Q f (fun _ => 0) B := by
    rw [jetDist_zero_succ]
    refine ⟨h0,?_,?_⟩ <;> intro p hp <;> simp only [sub_zero]
    · exact (h1 p hp).1.trans hkB
    · exact (h1 p hp).2.trans hkB
  have bp1 := one (fun p hp => (hφ p hp).trans hVB) (fun p hp => (hlow p hp).2.2.1)
  have bw1 := one hωval (fun p hp => (hlow p hp).2.2.2.1)
  have br1 := one (fun p hp => (hlow p hp).2.1.trans hkB) (fun p hp => (hlow p hp).2.2.2.2.1)
  have bp : JetDist 2 Q φ (fun _ => 0) B :=
    jetDist_succ_of_top bp1 (fun d p hp' => (hp d p hp').trans htopBound)
  have bw : JetDist 2 Q ω (fun _ => 0) B :=
    jetDist_succ_of_top bw1 (fun d p hp' => (hw d p hp').trans htopBound)
  have br2 : JetDist 2 Q r (fun _ => 0) B := by
    apply jetDist_succ_of_top br1
    intro d p hp'
    obtain ⟨huu,huv,hvu,hvv⟩ := (hlow p hp').2.2.2.2.2
    exact (CextO2.second_word_bound huu huv hvu hvv d).trans hkB
  have br : JetDist 3 Q r (fun _ => 0) B :=
    jetDist_succ_of_top br2 (fun d p hp' => (hr d p hp').trans htopBound)
  have cw : ContDiffOn ℝ 2 ω Q := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have be := hExp Q hs.2.1 ω cw bw (fun p hp => by
    rw [Real.exp_log (hs.2.2.2.2.2.1 p hp)]
    exact (le_abs_self _).trans (hlow p hp).1)
  have bΩ : JetDist 2 Q Ω (fun _ => 0) J :=
    be.congr (fun p hp => Real.exp_log (hs.2.2.2.2.2.1 p hp)) (fun _ _ => rfl)
  exact ⟨hb.2.1.trans hkB,bΩ,br,bp,bw⟩

end CriticalCollapse.Upg277
