module

public import CriticalCollapse.Proofs.Core239.Constants
public import CriticalCollapse.Proofs.Ext154.Basic
public import CriticalCollapse.Proofs.Calc.OneSide

@[expose] public section
namespace CriticalCollapse.Core239
open Set Filter Topology YClass

/-- Graph node GT-CT-CORE, compactness step:
a bounded equi-Holder sequence on a closed interval has a uniform subsequential limit. -/
theorem compactHolder {δ β C : ℝ} (hβ : 0 < β) {fs : ℕ → ℝ → ℝ}
    (hc : ∀ n, ContinuousOn (fs n) (Icc 0 δ))
    (hb : ∀ n x, x ∈ Icc 0 δ → |fs n x| ≤ C)
    (hH : ∀ n x, x ∈ Icc 0 δ → ∀ y, y ∈ Icc 0 δ →
      |fs n y - fs n x| ≤ C * |y - x| ^ β) :
    ∃ (σ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono σ ∧ ContinuousOn f (Icc 0 δ) ∧
      TendstoUniformlyOn (fun n => fs (σ n)) f atTop (Icc 0 δ) := by
  apply Ext154.extArzelaAscoli isCompact_Icc fs hc
    ⟨C, fun n x hx => by simpa only [Real.norm_eq_abs] using hb n x hx⟩
  intro x hx ε hε
  have hh : Continuous (fun y : ℝ => C * |y - x| ^ β) :=
    continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
      (fun _ => Or.inr hβ.le))
  have hz : C * |x - x| ^ β = 0 := by simp [Real.zero_rpow hβ.ne']
  have hn : {y : ℝ | C * |y - x| ^ β < ε} ∈ 𝓝 x :=
    hh.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simpa only [hz] using hε))
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨d, hd, fun n y hy hxy => by
    simpa only [Real.dist_eq] using (hH n x hx y hy).trans_lt (hball hxy)⟩

/-- Graph node GT-CT-CORE, closedness step:
uniform value and derivative limits identify the derivative at both endpoints
as well as in the interior; all differentiability is within the closed interval. -/
theorem derivWithin_of_uniformLimit {δ : ℝ} (hδ : 0 < δ)
    {fs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hfs : ∀ n, ContDiffOn ℝ 1 (fs n) (Icc 0 δ))
    (hf : TendstoUniformlyOn fs f atTop (Icc 0 δ))
    (hg : TendstoUniformlyOn (fun n => derivWithin (fs n) (Icc 0 δ)) g atTop (Icc 0 δ))
    (hgc : ContinuousOn g (Icc 0 δ)) :
    ContDiffOn ℝ 1 f (Icc 0 δ) ∧ EqOn (derivWithin f (Icc 0 δ)) g (Icc 0 δ) := by
  have hfc := hf.continuousOn (Frequently.of_forall fun n => (hfs n).continuousOn)
  have hi : ∀ x ∈ Ioo 0 δ, HasDerivAt f (g x) x := by
    intro x hx
    apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hg.mono Ioo_subset_Icc_self)
      (Eventually.of_forall ?_) (fun y hy => hf.tendsto_at (Ioo_subset_Icc_self hy)) hx
    intro n y hy
    exact ((hfs n).differentiableOn one_ne_zero y (Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)
  have hd : ∀ x ∈ Icc 0 δ, HasDerivWithinAt f (g x) (Icc 0 δ) x := by
    intro x hx
    have h := Calc.hasFDerivWithinAt_of_continuousOn_extension (convex_Ioo 0 δ)
      Ioo_subset_Icc_self (by rw [closure_Ioo hδ.ne])
      (fun y hy => (hi y hy).hasFDerivAt) hfc
      (ContinuousLinearMap.toSpanSingletonCLE.continuous.comp_continuousOn hgc) hx
    simpa using h.hasDerivWithinAt
  have he : EqOn (derivWithin f (Icc 0 δ)) g (Icc 0 δ) :=
    fun x hx => (hd x hx).derivWithin ((uniqueDiffOn_Icc hδ) x hx)
  exact ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hδ)).2
    ⟨fun x hx => (hd x hx).differentiableWithinAt, hgc.congr (fun x hx => he hx)⟩, he⟩

/-- Graph node GT-CT-CORE, compactness step:
bounded equi-Holder jets through order n have a C^n uniform jet limit on
the same interval. This includes within-domain derivatives at its endpoints. -/
theorem compactJets {δ β C : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    ∀ (n : ℕ) (fs : ℕ → ℝ → ℝ),
      (∀ k, ContDiffOn ℝ n (fs k) (Icc 0 δ)) →
      (∀ k j, j ≤ n → ∀ x, x ∈ Icc 0 δ →
        |iteratedDerivWithin j (fs k) (Icc 0 δ) x| ≤ C) →
      (∀ k j, j ≤ n → ∀ x, x ∈ Icc 0 δ → ∀ y, y ∈ Icc 0 δ →
        |iteratedDerivWithin j (fs k) (Icc 0 δ) y -
          iteratedDerivWithin j (fs k) (Icc 0 δ) x| ≤ C * |y - x| ^ β) →
      ∃ (σ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono σ ∧ ContDiffOn ℝ n f (Icc 0 δ) ∧
        ∀ j, j ≤ n → TendstoUniformlyOn
          (fun k => iteratedDerivWithin j (fs (σ k)) (Icc 0 δ))
          (iteratedDerivWithin j f (Icc 0 δ)) atTop (Icc 0 δ) := by
  intro n
  induction n with
  | zero =>
    intro fs hfs hb hH
    obtain ⟨σ, f, hσ, hf, hl⟩ := compactHolder hβ (fun k => (hfs k).continuousOn)
      (by simpa only [iteratedDerivWithin_zero] using fun k => hb k 0 le_rfl)
      (by simpa only [iteratedDerivWithin_zero] using fun k => hH k 0 le_rfl)
    refine ⟨σ, f, hσ, by simpa using hf, ?_⟩
    intro j hj
    have : j = 0 := by omega
    simpa [this] using hl
  | succ n ih =>
    intro fs hfs hb hH
    have hu := uniqueDiffOn_Icc hδ
    have hds : ∀ k, ContDiffOn ℝ n (derivWithin (fs k) (Icc 0 δ)) (Icc 0 δ) :=
      fun k => (hfs k).derivWithin hu (by norm_cast)
    obtain ⟨σ, g, hσ, hg, hl⟩ := ih (fun k => derivWithin (fs k) (Icc 0 δ)) hds
      (fun k j hj x hx => by
        simpa only [← iteratedDerivWithin_succ'] using hb k (j + 1) (by omega) x hx)
      (fun k j hj x hx y hy => by
        simpa only [← iteratedDerivWithin_succ'] using hH k (j + 1) (by omega) x hx y hy)
    obtain ⟨τ, f, hτ, _, hfl⟩ := compactHolder hβ
      (fun k => (hfs (σ k)).continuousOn)
      (by simpa only [iteratedDerivWithin_zero] using fun k => hb (σ k) 0 (Nat.zero_le _))
      (by simpa only [iteratedDerivWithin_zero] using fun k => hH (σ k) 0 (Nat.zero_le _))
    have hsub {a : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
        (h : TendstoUniformlyOn a b atTop (Icc 0 δ)) :
        TendstoUniformlyOn (fun k => a (τ k)) b atTop (Icc 0 δ) := by
      rw [Metric.tendstoUniformlyOn_iff] at h ⊢
      intro ε hε
      exact hτ.tendsto_atTop.eventually (h ε hε)
    have hdlim : TendstoUniformlyOn (fun k => derivWithin (fs (σ (τ k))) (Icc 0 δ))
        g atTop (Icc 0 δ) := by simpa using hsub (hl 0 (Nat.zero_le _))
    obtain ⟨hf1, he⟩ := derivWithin_of_uniformLimit hδ
      (fun k => (hfs (σ (τ k))).of_le (by exact_mod_cast Nat.succ_pos n)) hfl hdlim hg.continuousOn
    have hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc 0 δ) := by
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
        contDiffOn_succ_iff_derivWithin hu]
      exact ⟨hf1.differentiableOn one_ne_zero, by simp, hg.congr (fun x hx => he hx)⟩
    refine ⟨fun k => σ (τ k), f, hσ.comp hτ, hf, ?_⟩
    intro j hj
    cases j with
    | zero => simpa using hfl
    | succ j =>
      have hh := hsub (hl j (by omega))
      have he' : EqOn (iteratedDerivWithin j (derivWithin f (Icc 0 δ)) (Icc 0 δ))
          (iteratedDerivWithin j g (Icc 0 δ)) (Icc 0 δ) :=
        fun x hx => iteratedDerivWithin_congr he hx
      rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
      intro ε hε
      filter_upwards [hh ε hε] with k hk x hx
      simpa only [iteratedDerivWithin_succ', he' hx] using hk x hx

end CriticalCollapse.Core239
