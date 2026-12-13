module

public import CriticalCollapse.Proofs.BnChainE.JetErrorBridge
public import CriticalCollapse.Proofs.BnChainE.TopDataRegularity
public import CriticalCollapse.Proofs.BnChainE.StabilityAssembly

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Bnc181

/-- Graph node BND-THMp, continuity of the actual source W
. Classical C3 of X gives continuous
within-domain jets through order two on the extended polygon. -/
theorem bndThmp_jet_continuous {D : Set (ℝ × ℝ)}
    {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hX : ContDiffOn ℝ 3 X D) :
    ContinuousOn (bndJet D X) D := by
  have hu := bndBulk_partial_regular (1,0) hD hX
  have hv := bndBulk_partial_regular (0,1) hD hX
  exact hX.continuousOn.prodMk (hu.continuousOn.prodMk
    (hv.continuousOn.prodMk ((bndBulk_partial_regular (1,0) hD hu).continuousOn.prodMk
      (bndBulk_partial_regular (0,1) hD hv).continuousOn)))

/-- Graph node BND-THMp, actual closed-cone fibre jets
. The three tangential derivatives
are the X, X_xi and X_xixi coordinates of W, including both
endpoints. No ambient extension or slice derivative is assumed. -/
theorem bndThmp_fibre_jet {D : Set (ℝ × ℝ)}
    {X : ℝ × ℝ → ℝ × ℝ × ℝ} {a b : ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hX : ContDiffOn ℝ 2 X D)
    (hm : MapsTo (fun ξ : ℝ => (a,ξ)) (Icc a b) D)
    {ξ : ℝ} (hξ : ξ ∈ Icc a b) :
    ![iteratedDerivWithin 0 (fun ξ => X (a,ξ)) (Icc a b) ξ,
      iteratedDerivWithin 1 (fun ξ => X (a,ξ)) (Icc a b) ξ,
      iteratedDerivWithin 2 (fun ξ => X (a,ξ)) (Icc a b) ξ] =
    ![(bndJet D X (a,ξ)).1,(bndJet D X (a,ξ)).2.2.1,
      (bndJet D X (a,ξ)).2.2.2.2] := by
  have hpath (ξ : ℝ) : HasDerivAt (fun ξ : ℝ => (a,ξ)) (0,1) ξ :=
    (hasDerivAt_const ξ a).prodMk (hasDerivAt_id ξ)
  have he : EqOn (derivWithin (fun ξ => X (a,ξ)) (Icc a b))
      (fun ξ => bndPartial D (0,1) X (a,ξ)) (Icc a b) :=
    fun ξ hξ => bndData_fibre_derivative hab (hX.differentiableOn two_ne_zero)
      hpath hm hξ
  have hsecond : iteratedDerivWithin 2 (fun ξ => X (a,ξ)) (Icc a b) ξ =
      bndPartial D (0,1) (bndPartial D (0,1) X) (a,ξ) := by
    rw [show (2:ℕ)=1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]
    rw [derivWithin_congr he (he hξ)]
    exact bndData_fibre_derivative hab
      ((bndBulk_partial_regular (0,1) hD hX).differentiableOn one_ne_zero) hpath hm hξ
  funext i
  fin_cases i
  · rfl
  · change iteratedDerivWithin 1 (fun ξ => X (a,ξ)) (Icc a b) ξ = _
    rw [iteratedDerivWithin_one]
    exact he hξ
  · exact hsecond

/-- Graph node BND-THMp, passing from the actual W limit to
all closed-cone tangential jets.
The domains may move. Their source solutions supply regularity,
and eventual slice inclusion suffices for the endpoint calculus. -/
theorem bndThmp_fibre_jet_limit
    {a b : ℝ} {D : ℕ → Set (ℝ × ℝ)} {Q : Set (ℝ × ℝ)}
    {X : ℕ → ℝ × ℝ → ℝ × ℝ × ℝ} {Y : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hab : a < b) (hD : ∀ n, UniqueDiffOn ℝ (D n)) (hQ : UniqueDiffOn ℝ Q)
    (hX : ∀ n, ContDiffOn ℝ 2 (X n) (D n)) (hY : ContDiffOn ℝ 2 Y Q)
    (hm : ∀ᶠ n in atTop, MapsTo (fun ξ : ℝ => (a,ξ)) (Icc a b) (D n))
    (hq : MapsTo (fun ξ : ℝ => (a,ξ)) (Icc a b) Q)
    (hlim : TendstoUniformlyOn (fun n ξ => bndJet (D n) (X n) (a,ξ))
      (fun ξ => bndJet Q Y (a,ξ)) atTop (Icc a b)) :
    ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fun ξ => X n (a,ξ)) (Icc a b))
      (iteratedDerivWithin j (fun ξ => Y (a,ξ)) (Icc a b)) atTop (Icc a b) := by
  intro j hj
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  filter_upwards [hm,hlim ε hε] with n hn hl ξ hξ
  have heX := bndThmp_fibre_jet hab (hD n) (hX n) hn hξ
  have heY := bndThmp_fibre_jet hab hQ hY hq hξ
  have hlξ := hl ξ hξ
  rw [dist_eq_norm] at hlξ ⊢
  have h0 := norm_fst_le (bndJet Q Y (a,ξ)-bndJet (D n) (X n) (a,ξ))
  have h1 := (norm_fst_le
    (bndJet Q Y (a,ξ)-bndJet (D n) (X n) (a,ξ)).2.2).trans
      ((norm_snd_le _).trans (norm_snd_le _))
  have h2 := (norm_snd_le
    (bndJet Q Y (a,ξ)-bndJet (D n) (X n) (a,ξ)).2.2.2).trans
      ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _)))
  interval_cases j
  · rw [show iteratedDerivWithin 0 (fun ξ => Y (a,ξ)) (Icc a b) ξ =
        (bndJet Q Y (a,ξ)).1 from congrFun heY 0,
      show iteratedDerivWithin 0 (fun ξ => X n (a,ξ)) (Icc a b) ξ =
        (bndJet (D n) (X n) (a,ξ)).1 from congrFun heX 0]
    exact h0.trans_lt hlξ
  · rw [show iteratedDerivWithin 1 (fun ξ => Y (a,ξ)) (Icc a b) ξ =
        (bndJet Q Y (a,ξ)).2.2.1 from congrFun heY 1,
      show iteratedDerivWithin 1 (fun ξ => X n (a,ξ)) (Icc a b) ξ =
        (bndJet (D n) (X n) (a,ξ)).2.2.1 from congrFun heX 1]
    exact h1.trans_lt hlξ
  · rw [show iteratedDerivWithin 2 (fun ξ => Y (a,ξ)) (Icc a b) ξ =
        (bndJet Q Y (a,ξ)).2.2.2.2 from congrFun heY 2,
      show iteratedDerivWithin 2 (fun ξ => X n (a,ξ)) (Icc a b) ξ =
        (bndJet (D n) (X n) (a,ξ)).2.2.2.2 from congrFun heX 2]
    exact h2.trans_lt hlξ

end CriticalCollapse.BnChainE
