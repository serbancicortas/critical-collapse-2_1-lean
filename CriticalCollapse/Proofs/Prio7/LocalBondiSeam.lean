module

public import CriticalCollapse.Proofs.Prio7.CornerPairedSeam

@[expose] public section
namespace CriticalCollapse.Prio7

open Set Filter Topology Gt36 BdBondi Calc

/-- Restricting to an open neighborhood preserves the iterated within-domain
radial derivatives there, including at a boundary of the original domain. -/
private theorem radialIterate_inter_open {D N : Set (ℝ × ℝ)}
    (hN : IsOpen N) (r : ℝ × ℝ → ℝ) (j : ℕ) {F f : ℝ × ℝ → ℝ}
    (hf : EqOn F f (D ∩ N)) :
    EqOn ((radial (D ∩ N) r)^[j] F) ((radial D r)^[j] f) (D ∩ N) := by
  induction j generalizing F f with
  | zero => exact hf
  | succ j ih =>
    apply ih
    intro q hq
    have hEq : D ∩ N =ᶠ[𝓝 q] D := by
      filter_upwards [hN.mem_nhds hq.2] with z hz
      exact propext ⟨And.left,fun h => ⟨h,hz⟩⟩
    unfold radial partialV
    rw [fderivWithin_congr' hf hq, fderivWithin_congr_set hEq, fderivWithin_congr_set hEq]

/-- RR-65-6 (BDFAM-CLOSE §2.5). The restrictions of a single solution to
two chart domains give equal Bondi jets on their common seam. A positive
outgoing radius derivative at the seam point suffices. This includes the
terminal cone, since the two-dimensional domains supply the derivatives. -/
theorem rr656_bondiSeamJets {E B₁ B₂ : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 3 Λ E Ω r φ)
    (h₁ : B₁ ⊆ E) (h₂ : B₂ ⊆ E)
    (hD₁ : UniqueDiffOn ℝ B₁) (hD₂ : UniqueDiffOn ℝ B₂)
    (hp₁ : p ∈ B₁) (hp₂ : p ∈ B₂)
    (hv : 0 < partialV E r p) :
    (∀ j ≤ 2, (radial B₁ r)^[j] (bondiGamma B₁ Ω r) p =
      (radial B₂ r)^[j] (bondiGamma B₂ Ω r) p) ∧
    (∀ j ≤ 2, (radial B₁ r)^[j] (bondiGammabar B₁ r) p =
      (radial B₂ r)^[j] (bondiGammabar B₂ r) p) ∧
    (∀ j ≤ 2, (radial B₁ r)^[j] φ p = (radial B₂ r)^[j] φ p) ∧
    (∀ j ≤ 1, (radial B₁ r)^[j] (partialU B₁ φ) p =
      (radial B₂ r)^[j] (partialU B₂ φ) p) := by
  obtain ⟨N,hN,hEq⟩ := continuousOn_iff'.mp
    (contDiffOn_partialV hs.2.1 hs.2.2.2.1).continuousOn (Ioi 0) isOpen_Ioi
  have hpN : p ∈ N := ((Set.ext_iff.mp hEq p).mp ⟨hv,h₁ hp₁⟩).1
  let T := E ∩ N
  have hT : UniqueDiffOn ℝ T := hs.2.1.inter hN
  have hTE : T ⊆ E := inter_subset_left
  have hsT := Model2.isDoubleNullSolution_mono hs hTE hT
  have hvT (q : ℝ × ℝ) (hq : q ∈ T) : 0 < partialV T r q := by
    rw [Model2.partialV_subset hTE hT hq
      (hs.2.2.2.1.differentiableOn (by norm_num) _ hq.1)]
    exact ((Set.ext_iff.mp hEq q).mpr ⟨hq.2,hq.1⟩).1
  have hReg := gt36_forward_regularity hsT hvT
  have jet {B : Set (ℝ × ℝ)} (hBE : B ⊆ E) (hB : UniqueDiffOn ℝ B) (hp : p ∈ B)
      {F f : ℝ × ℝ → ℝ} (j : ℕ) (hj : j ≤ 2) (hF : EqOn F f (B ∩ N))
      (hf : ContDiffOn ℝ 2 f T) :
      (radial B r)^[j] F p = (radial T r)^[j] f p := by
    have hBT : B ∩ N ⊆ T := fun _ hq => ⟨hBE hq.1,hq.2⟩
    have hRegular : (j+1 : ℕ) ≤ 4 := by omega
    refine (radialIterate_inter_open hN r j (fun _ _ => rfl) ⟨hp,hpN⟩).symm.trans ?_
    exact rr656_radialIterate_restrict hBT (hB.inter hN) hT
      (fun q hq => (hvT q hq).ne') j
      (hsT.2.2.2.1.of_le (by exact_mod_cast hRegular))
      (hf.of_le (by exact_mod_cast hj)) hF ⟨hp,hpN⟩
  have fields {B : Set (ℝ × ℝ)} (hBE : B ⊆ E) (hB : UniqueDiffOn ℝ B) (hp : p ∈ B) :
      (∀ j ≤ 2, (radial B r)^[j] (bondiGamma B Ω r) p =
        (radial T r)^[j] (bondiGamma T Ω r) p) ∧
      (∀ j ≤ 2, (radial B r)^[j] (bondiGammabar B r) p =
        (radial T r)^[j] (bondiGammabar T r) p) ∧
      (∀ j ≤ 2, (radial B r)^[j] φ p = (radial T r)^[j] φ p) ∧
      (∀ j ≤ 1, (radial B r)^[j] (partialU B φ) p =
        (radial T r)^[j] (partialU T φ) p) := by
    have hdR := hs.2.2.2.1.differentiableOn (by norm_num)
    have hdP := hs.2.2.2.2.1.differentiableOn (by norm_num)
    have ht (q : ℝ × ℝ) (hq : q ∈ B ∩ N) : q ∈ T := ⟨hBE hq.1,hq.2⟩
    refine ⟨fun j hj => jet hBE hB hp j hj ?_ (hReg.2.1.of_le (by norm_num)),
      fun j hj => jet hBE hB hp j hj ?_ (hReg.2.2.1.of_le (by norm_num)),
      fun j hj => jet hBE hB hp j hj (fun _ _ => rfl) (hReg.2.2.2.of_le (by norm_num)),
      fun j hj => jet hBE hB hp j (by omega) ?_ (contDiffOn_partialU hT hsT.2.2.2.2.1)⟩
    · intro q hq
      unfold bondiGamma
      rw [Model2.partialV_subset hBE hB hq.1 (hdR _ (hBE hq.1)),
        Model2.partialV_subset hTE hT (ht q hq) (hdR _ (hBE hq.1))]
    · intro q hq
      unfold bondiGammabar
      rw [Model2.partialU_subset hBE hB hq.1 (hdR _ (hBE hq.1)),
        Model2.partialU_subset hTE hT (ht q hq) (hdR _ (hBE hq.1))]
    · intro q hq
      rw [Model2.partialU_subset hBE hB hq.1 (hdP _ (hBE hq.1)),
        Model2.partialU_subset hTE hT (ht q hq) (hdP _ (hBE hq.1))]
  obtain ⟨g₁,b₁,f₁,n₁⟩ := fields h₁ hD₁ hp₁
  obtain ⟨g₂,b₂,f₂,n₂⟩ := fields h₂ hD₂ hp₂
  exact ⟨fun j hj => (g₁ j hj).trans (g₂ j hj).symm,
    fun j hj => (b₁ j hj).trans (b₂ j hj).symm,
    fun j hj => (f₁ j hj).trans (f₂ j hj).symm,
    fun j hj => (n₁ j hj).trans (n₂ j hj).symm⟩

end CriticalCollapse.Prio7
