module

public import CriticalCollapse.Proofs.C3Fwd.UniformLimit

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology MeasureTheory

/-- Graph node P53G-CONV, compatibility of closed-interval jet limits
(P52-GAPS L268–273): a pointwise function limit and a uniformly convergent
derivative limit with a power rate have the expected classical derivative
on the whole closed interval, including its two endpoints. -/
theorem p53gConv_closed_interval_derivative
    {a b ε0 C χ : ℝ} {F dF : ℝ → ℝ → ℝ} {g G : ℝ → ℝ}
    (hab : a < b) (hε0 : 0 < ε0) (hχ : 0 < χ)
    (hf : ∀ ε ∈ Ioo 0 ε0, ∀ x ∈ Icc a b,
      HasDerivWithinAt (F ε) (dF ε x) (Icc a b) x)
    (hg : ∀ x ∈ Icc a b, Tendsto (fun ε => F ε x) (𝓝[>] (0:ℝ)) (𝓝 (g x)))
    (hGc : ContinuousOn G (Icc a b))
    (hrate : ∀ ε ∈ Ioo 0 ε0, ∀ x ∈ Icc a b, |dF ε x-G x| ≤ C*ε^χ) :
    ∀ x ∈ Icc a b, HasDerivWithinAt g (G x) (Icc a b) x := by
  let Ge := fun x => G (projIcc a b hab.le x)
  have hGe : Continuous Ge := hGc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun x => (projIcc a b hab.le x).property)
  have hGeq : EqOn Ge G (Icc a b) := by
    intro x hx
    dsimp [Ge]
    rw [projIcc_of_mem hab.le hx]
  let H := fun x => ∫ t in a..x, Ge t
  have hH (x : ℝ) : HasDerivAt H (Ge x) x :=
    intervalIntegral.integral_hasDerivAt_right (hGe.intervalIntegrable a x)
      hGe.stronglyMeasurable.stronglyMeasurableAtFilter hGe.continuousAt
  have hId : EqOn g (fun x => H x+(g a-H a)) (Icc a b) := by
    intro x hx
    have hvar (ε : ℝ) (hε : ε ∈ Ioo 0 ε0) :
        |(F ε x-H x)-(F ε a-H a)| ≤ C*ε^χ*|a-x| := by
      have hd : ∀ y ∈ Icc a b,
          HasDerivWithinAt (fun y => F ε y-H y) (dF ε y-Ge y) (Icc a b) y :=
        fun y hy => (hf ε hε y hy).sub (hH y).hasDerivWithinAt
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
        (fun y hy => by simpa only [Real.norm_eq_abs,hGeq hy] using hrate ε hε y hy)
        (convex_Icc a b) hx (left_mem_Icc.mpr hab.le)
      simpa only [Real.norm_eq_abs,abs_sub_comm (F ε a-H a) (F ε x-H x)] using hh
    have ht := (((hg x hx).sub_const (H x)).sub
      ((hg a (left_mem_Icc.mpr hab.le)).sub_const (H a))).abs
    have hχ0 : 0 ≤ χ := hχ.le
    have hc : ContinuousAt (fun ε : ℝ => C*ε^χ*|a-x|) 0 := by fun_prop
    have ht0 : Tendsto (fun ε : ℝ => C*ε^χ*|a-x|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow hχ.ne',mul_zero,zero_mul] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    have he : ∀ᶠ ε in 𝓝[>] (0:ℝ),
        |(F ε x-H x)-(F ε a-H a)| ≤ C*ε^χ*|a-x| := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hε0).filter_mono nhdsWithin_le_nhds] with ε hε hεup
      exact hvar ε ⟨hε,hεup⟩
    have hh := le_of_tendsto_of_tendsto ht ht0 he
    have heq : (g x-H x)-(g a-H a)=0 := abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    linarith only [heq]
  intro x hx
  have hh : HasDerivWithinAt (fun y => H y+(g a-H a)) (Ge x) (Icc a b) x :=
    (hH x).hasDerivWithinAt.add_const (g a-H a)
  rw [hGeq hx] at hh
  exact hh.congr (fun y hy => hId hy) (hId hx)

/-- Graph node P53G-CONV, closed-interval Ck compactness
(P52-GAPS L268–273): an ordered power Cauchy estimate for all classical
jets gives a classical Cn limit, with uniform convergence and the same
rate for the actual within-domain derivatives of that limit. Endpoint
compatibility is proved, rather than assumed for independently chosen
jet limits. This applies to each closed coordinate slice of K0. -/
theorem p53gConv_closed_interval_Ck (n : ℕ)
    {a b ε0 C χ : ℝ} {F : ℝ → ℝ → ℝ}
    (hab : a < b) (hε0 : 0 < ε0) (hχ : 0 < χ)
    (hF : ∀ ε ∈ Ioo 0 ε0, ContDiffOn ℝ n (F ε) (Icc a b))
    (hCauchy : ∀ j ≤ n, ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < ε0 →
      ∀ x ∈ Icc a b,
        |iteratedDerivWithin j (F δ) (Icc a b) x-
          iteratedDerivWithin j (F ε) (Icc a b) x| ≤ C*ε^χ) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ n g (Icc a b) ∧
      ∀ j ≤ n,
        TendstoUniformlyOn (fun ε => iteratedDerivWithin j (F ε) (Icc a b))
          (iteratedDerivWithin j g (Icc a b)) (𝓝[>] (0:ℝ)) (Icc a b) ∧
        ∀ ε ∈ Ioo 0 ε0, ∀ x ∈ Icc a b,
          |iteratedDerivWithin j (F ε) (Icc a b) x-
            iteratedDerivWithin j g (Icc a b) x| ≤ C*ε^χ := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 ε0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε0).filter_mono nhdsWithin_le_nhds] with ε hε hεup
    exact ⟨hε,hεup⟩
  have hJ := uniqueDiffOn_Icc hab
  induction n generalizing F with
  | zero =>
    obtain ⟨g,hg,hr⟩ := p53gConv_uniform_limit_of_power_rate (F := F) (C := C)
      (S := Icc a b) hε0 hχ
      (fun δ ε hδ hδε hεup x hx => by
        simpa only [iteratedDerivWithin_zero,Real.norm_eq_abs] using
          hCauchy 0 le_rfl δ ε hδ hδε hεup x hx)
    have hc : ContinuousOn g (Icc a b) := hg.continuousOn
      (hsmall.mono (fun ε hε => (hF ε hε).continuousOn)).frequently
    refine ⟨g,contDiffOn_zero.mpr hc,?_⟩
    intro j hj
    have hj0 : j=0 := by omega
    subst j
    simp only [iteratedDerivWithin_zero]
    exact ⟨hg,fun ε hε x hx => by simpa only [Real.norm_eq_abs] using hr ε hε.1 hε.2 x hx⟩
  | succ n ih =>
    let dF := fun ε => derivWithin (F ε) (Icc a b)
    have hdF : ∀ ε ∈ Ioo 0 ε0, ContDiffOn ℝ n (dF ε) (Icc a b) :=
      fun ε hε => (hF ε hε).derivWithin hJ (by norm_cast)
    have hdC : ∀ j ≤ n, ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < ε0 →
        ∀ x ∈ Icc a b,
          |iteratedDerivWithin j (dF δ) (Icc a b) x-
            iteratedDerivWithin j (dF ε) (Icc a b) x| ≤ C*ε^χ := by
      intro j hj δ ε hδ hδε hεup x hx
      simpa only [iteratedDerivWithin_succ'] using
        hCauchy (j+1) (by omega) δ ε hδ hδε hεup x hx
    obtain ⟨G,hG,hGjets⟩ := ih hdF hdC
    obtain ⟨g,hg,hr⟩ := p53gConv_uniform_limit_of_power_rate (F := F) (C := C)
      (S := Icc a b) hε0 hχ
      (fun δ ε hδ hδε hεup x hx => by
        simpa only [iteratedDerivWithin_zero,Real.norm_eq_abs] using
          hCauchy 0 (by omega) δ ε hδ hδε hεup x hx)
    have hdg := p53gConv_closed_interval_derivative hab hε0 hχ
      (fun ε hε x hx =>
        ((hF ε hε).differentiableOn (by exact_mod_cast (show n+1 ≠ 0 by omega)) x hx).hasDerivWithinAt)
      (fun x hx => hg.tendsto_at hx) hG.continuousOn
      (fun ε hε x hx => by
        simpa only [iteratedDerivWithin_zero] using (hGjets 0 (by omega)).2 ε hε x hx)
    have heq : EqOn (derivWithin g (Icc a b)) G (Icc a b) :=
      fun x hx => (hdg x hx).derivWithin (hJ x hx)
    have hreg : ContDiffOn ℝ (n+1:ℕ) g (Icc a b) := by
      rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_derivWithin hJ]
      exact ⟨fun x hx => (hdg x hx).differentiableWithinAt,by simp,
        hG.congr (fun x hx => heq hx)⟩
    refine ⟨g,hreg,?_⟩
    intro j hj
    rcases j with _ | j
    · simp only [iteratedDerivWithin_zero]
      exact ⟨hg,fun ε hε x hx => by simpa only [Real.norm_eq_abs] using hr ε hε.1 hε.2 x hx⟩
    · have hjn : j ≤ n := by omega
      obtain ⟨hU,hR⟩ := hGjets j hjn
      have hjet : EqOn (iteratedDerivWithin j (derivWithin g (Icc a b)) (Icc a b))
          (iteratedDerivWithin j G (Icc a b)) (Icc a b) := iteratedDerivWithin_congr heq
      constructor
      · simpa only [iteratedDerivWithin_succ'] using hU.congr_right hjet.symm
      · intro ε hε x hx
        rw [iteratedDerivWithin_succ',iteratedDerivWithin_succ',hjet hx]
        exact hR ε hε x hx

end CriticalCollapse.C3Fwd
