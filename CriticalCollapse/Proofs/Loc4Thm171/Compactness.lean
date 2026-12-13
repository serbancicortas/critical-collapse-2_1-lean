module

public import CriticalCollapse.Proofs.GtCt14e.Main
public import CriticalCollapse.Proofs.Ext154.Basic

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Filter Topology Abel Loc4 Loc4b GtCt14 CextO

/-- Graph node LOC4-THM#limit-regularity: uniform jet
convergence is preserved by extraction of a strictly increasing subsequence. -/
theorem uniformJetLimit_subseq {D : Set (ℝ × ℝ)} {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∀ {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ},
      UniformJetLimit n D fs f → UniformJetLimit n D (fun k => fs (φ k)) f := by
  have h0 : ∀ {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}, TendstoUniformlyOn fs f atTop D →
      TendstoUniformlyOn (fun k => fs (φ k)) f atTop D := by
    intro fs f h
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    exact hφ.tendsto_atTop.eventually (h ε hε)
  intro n
  induction n with
  | zero => intro fs f h; exact h0 h
  | succ n ih => intro fs f h; exact ⟨h0 h.1, ih h.2.1, ih h.2.2⟩

/-- Graph node LOC4-THM#limit-regularity: convergent jets
are uniformly Cauchy. -/
theorem uniformJetLimit_cauchy {D : Set (ℝ × ℝ)} :
    ∀ {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ},
      UniformJetLimit n D fs f → UniformJetCauchy n D fs
  | 0, _, _, h => h.uniformCauchySeqOn
  | _ + 1, _, _, h => ⟨h.1.uniformCauchySeqOn, uniformJetLimit_cauchy h.2.1,
      uniformJetLimit_cauchy h.2.2⟩

/-- Graph node LOC4-THM#limit-regularity: uniformly
bounded first jets on a compact convex carrier have a uniformly convergent subsequence. -/
theorem loc4Thm_compactC0 {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hv : Convex ℝ D)
    {fs : ℕ → ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfs : ∀ k, ContDiffOn ℝ 1 (fs k) D) (hb : ∀ k, JetDist 1 D (fs k) (fun _ => 0) C) :
    ∃ (φ : ℕ → ℕ) (f : ℝ × ℝ → ℝ), StrictMono φ ∧ ContinuousOn f D ∧ TendstoUniformlyOn (fun k => fs (φ k)) f atTop D := by
  have hl : ∀ k, ∀ x ∈ D, ∀ y ∈ D, dist (fs k y) (fs k x) ≤ 2 * C * dist y x := by
    intro k x hx y hy
    have hd : ∀ p ∈ D, ‖fderivWithin ℝ (fs k) D p‖ ≤ 2 * C := by
      intro p hp
      rw [← derivativeFromPartials_eq]
      exact norm_derivativeFromPartials_le hC
        (by simpa [pd] using ((hb k).pd_zero true).zero p hp) (by simpa [pd] using ((hb k).pd_zero false).zero p hp)
    simpa only [dist_eq_norm] using hv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun p hp => ((hfs k).differentiableOn one_ne_zero p hp).hasFDerivWithinAt) hd hx hy
  apply Ext154.extArzelaAscoli hc fs (fun k => (hfs k).continuousOn)
    ⟨C, fun k p hp => by simpa only [Real.norm_eq_abs, sub_zero] using (hb k).1 p hp⟩
  intro x hx ε hε
  refine ⟨ε / (2 * C + 1), by positivity, fun k y hy hxy => ?_⟩
  have he := (lt_div_iff₀ (show 0 < 2 * C + 1 by positivity)).mp hxy
  have hnon : 0 ≤ dist y x := dist_nonneg
  exact (hl k x hx y hy).trans_lt (by nlinarith)

/-- Graph node LOC4-THM#limit-regularity: a bounded
C^(n+1) sequence on a compact convex carrier has a subsequence converging in all
within-domain jets through order n to a C^n function. -/
theorem loc4Thm_compactJets {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hv : Convex ℝ D)
    (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) {C : ℝ} (hC : 0 ≤ C) :
    ∀ (n : ℕ) (fs : ℕ → ℝ × ℝ → ℝ),
      (∀ k, ContDiffOn ℝ (n + 1 : ℕ) (fs k) D) →
      (∀ k, JetDist (n + 1) D (fs k) (fun _ => 0) C) →
      ∃ (φ : ℕ → ℕ) (f : ℝ × ℝ → ℝ), StrictMono φ ∧ ContDiffOn ℝ n f D ∧
        UniformJetLimit n D (fun k => fs (φ k)) f := by
  intro n
  induction n with
  | zero =>
    intro fs hfs hb
    obtain ⟨φ, f, hφ, hf, hl⟩ := loc4Thm_compactC0 hc hv hC hfs hb
    exact ⟨φ, f, hφ, by simpa only [Nat.cast_zero, contDiffOn_zero] using hf, hl⟩
  | succ n ih =>
    intro fs hfs hb
    obtain ⟨α, gU, hα, _, hlU⟩ := ih (fun k => partialU D (fs k))
      (fun k => Calc.contDiffOn_partialU hu (hfs k))
      (fun k => (hb k).pd_zero true)
    obtain ⟨β, gV, hβ, _, hlV⟩ := ih (fun k => partialV D (fs (α k)))
      (fun k => Calc.contDiffOn_partialV hu (hfs (α k)))
      (fun k => (hb (α k)).pd_zero false)
    have hreg1 : ∀ k, ContDiffOn ℝ 1 (fs (α (β k))) D := fun k =>
      (hfs _).of_le (by exact_mod_cast (by omega : 1 ≤ n + 1 + 1))
    have hbound1 : ∀ k, JetDist 1 D (fs (α (β k))) (fun _ => 0) C := fun k =>
      ⟨(hb _).zero, (hb _).2.1.zero, (hb _).2.2.zero⟩
    obtain ⟨γ, _, hγ, _, hl0⟩ := loc4Thm_compactC0 hc hv hC hreg1 hbound1
    have hcauchy : UniformJetCauchy (n + 1) D (fun k => fs (α (β (γ k)))) :=
      ⟨hl0.uniformCauchySeqOn,
        uniformJetLimit_cauchy (uniformJetLimit_subseq hγ (uniformJetLimit_subseq hβ hlU)),
        uniformJetLimit_cauchy (uniformJetLimit_subseq hγ hlV)⟩
    obtain ⟨f, hf, hl⟩ := exists_contDiffOn_uniformJetLimit hv hu hcl (n + 1)
      (fun k => fs (α (β (γ k))))
      (fun k => (hfs _).of_le (by exact_mod_cast Nat.le_succ (n + 1))) hcauchy
    exact ⟨fun k => α (β (γ k)), f, hα.comp (hβ.comp hγ), hf, hl⟩

end CriticalCollapse.Loc4Thm171
