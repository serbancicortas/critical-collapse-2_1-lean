module

public import CriticalCollapse.Proofs.BnChainE.NearCentreJets

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Loc4 Loc4b GtCt14

/-- Graph node BND-NC, construction of the common data ball
. Convergence of all three data
jets gives one finite positive bound before the sliding interval
is chosen. No sequence-uniform data norm is an extra premise. -/
theorem bndNc_common_ball {a b : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hab : a < b) (hG : ContDiffOn ℝ 2 G (Icc a b))
    (hjets : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (F n) (Icc a b))
      (iteratedDerivWithin j G (Icc a b)) atTop (Icc a b)) :
    ∃ A > 0, (∀ᶠ n in atTop, fC2Norm a (b-a) (F n) ≤ A) ∧
      fC2Norm a (b-a) G ≤ A := by
  let A := fC2Norm a (b-a) G+1
  have hA : 0 < A := by dsimp [A]; linarith [fC2Norm_nonneg a (b-a) G]
  refine ⟨A,hA,?_,by dsimp [A]; linarith⟩
  have hh := (Filter.eventually_all (ι := Fin 3)).mpr (fun j =>
    Metric.tendstoUniformlyOn_iff.mp (hjets j (by omega)) 1 (by norm_num))
  filter_upwards [hh] with n hn
  apply Bnc238.fC2Norm_le_of_pointwise hA.le
  intro j hj x hx
  have hx' : x ∈ Icc a b := by simpa using hx
  have hd : |iteratedDerivWithin j (F n) (Icc a b) x-
      iteratedDerivWithin j G (Icc a b) x| < 1 := by
    simpa only [Real.dist_eq,abs_sub_comm] using hn ⟨j,by omega⟩ x hx'
  have hreg : ContDiffOn ℝ 2 G (Icc a (a+(b-a))) := by simpa using hG
  have hg := abs_iteratedDerivWithin_le_fC2Norm (by linarith : 0 < b-a) hreg hj hx
  simp only [add_sub_cancel] at hg ⊢
  have hi : |iteratedDerivWithin j (F n) (Icc a b) x| ≤
      |iteratedDerivWithin j (F n) (Icc a b) x-iteratedDerivWithin j G (Icc a b) x|+
        |iteratedDerivWithin j G (Icc a b) x| := by
    simpa only [sub_add_cancel] using abs_add_le
      (iteratedDerivWithin j (F n) (Icc a b) x-iteratedDerivWithin j G (Icc a b) x)
      (iteratedDerivWithin j G (Icc a b) x)
  dsimp [A]
  linarith

/-- Graph node BND-NC, quantitative lower-triangle comparison
. The complete C2 jet distance is
controlled by the exact source data norm with the same constant
on every triangle in the common GT-CT-14 ball. -/
theorem bndNc_triangle_lipschitz {Λ M t₀ δ : ℝ} (hΛ : Λ < 0)
    (hδ : 0 < δ) (hδM : δ ≤ delta14 M) {F G : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    (hMF : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M)
    (hMG : 4*(1+|Λ|+fC2Norm t₀ δ G^2) ≤ M)
    {X Y : Triple} (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    let C := (lipschitz14Constant M+2)*fC2Norm t₀ δ (fun t => F t-G t)
    JetDist 2 (deltaJ t₀ δ) X.1 Y.1 C ∧
      JetDist 2 (deltaJ t₀ δ) X.2.1 Y.2.1 C ∧ JetDist 2 (deltaJ t₀ δ) X.2.2 Y.2.2 C := by
  have hM : 4 ≤ M := by nlinarith [abs_nonneg Λ,sq_nonneg (fC2Norm t₀ δ F)]
  have hsize := (delta14_properties hM hδM).2.1
  have hδ2 : δ ≤ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hδ.le]
  have hbound := bndNc_class_lipschitz hΛ hδ hδM hF hG hMF hMG hX hY
  obtain ⟨hr,hw,hf⟩ := bndNc_class_full_jets hδ hδ2 hF hG hX hY
  exact ⟨hr.mono (by linarith),hw.mono (by linarith),hf.mono (by linarith)⟩

/-- Graph node BND-NC, uniformity over all sliding lower
triangles. Data convergence on
I_tot and one common ball give full C2 convergence on every
triangle of length delta, uniformly in its starting point. The
quantifiers include all classical class solutions, identified by
GT-CT-14; no chosen solution map is an input. -/
theorem bndNc_uniform_triangles {Λ M A a b δ : ℝ} (hΛ : Λ < 0)
    (hab : a < b) (hδ : 0 < δ) (hδM : δ ≤ delta14 M)
    {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hF : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (F n) (Icc a b))
    (hG : ContDiffOn ℝ 2 G (Icc a b))
    (hFA : ∀ᶠ n in atTop, fC2Norm a (b-a) (F n) ≤ A)
    (hGA : fC2Norm a (b-a) G ≤ A)
    (hM : 4*(1+|Λ|+A^2) ≤ M)
    (hjets : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (F n) (Icc a b))
      (iteratedDerivWithin j G (Icc a b)) atTop (Icc a b)) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ t, Icc t (t+δ) ⊆ Icc a b →
      ∀ X Y : Triple, X ∈ classUJ Λ (F n) t δ → Y ∈ classUJ Λ G t δ →
        JetDist 2 (deltaJ t δ) X.1 Y.1 η ∧
        JetDist 2 (deltaJ t δ) X.2.1 Y.2.1 η ∧ JetDist 2 (deltaJ t δ) X.2.2 Y.2.2 η := by
  have hA : 0 ≤ A := (fC2Norm_nonneg _ _ _).trans hGA
  have hMbase : 4*(1+|Λ|) ≤ M := by nlinarith [sq_nonneg A]
  have hL : 0 < lipschitz14Constant M+2 := by
    linarith [(GtCt14e.gtCt14 Λ hΛ M hMbase).2.1]
  have hlim := bndNc_data_norm_tendsto hab hF hG hjets
  have hscaled : Tendsto (fun n => (lipschitz14Constant M+2)*
      fC2Norm a (b-a) (fun s => F n s-G s)) atTop (𝓝 0) := by
    simpa using hlim.const_mul (lipschitz14Constant M+2)
  intro η hη
  filter_upwards [hscaled.eventually (eventually_lt_nhds hη),hFA,hF] with n hn hFAn hFnGlobal t hsub X Y hX hY
  have hFn : ContDiffOn ℝ 2 (F n) (Icc t (t+δ)) := hFnGlobal.mono hsub
  have hGn : ContDiffOn ℝ 2 G (Icc t (t+δ)) := hG.mono hsub
  have hFnA := (bndNc_data_norm_restrict hab hδ hFnGlobal hsub).trans hFAn
  have hGnA := (bndNc_data_norm_restrict hab hδ hG hsub).trans hGA
  have hMF : 4*(1+|Λ|+fC2Norm t δ (F n)^2) ≤ M := by
    have hs := pow_le_pow_left₀ (fC2Norm_nonneg t δ (F n)) hFnA 2
    linarith
  have hMG : 4*(1+|Λ|+fC2Norm t δ G^2) ≤ M := by
    have hs := pow_le_pow_left₀ (fC2Norm_nonneg t δ G) hGnA 2
    linarith
  obtain ⟨hr,hw,hf⟩ := bndNc_triangle_lipschitz hΛ hδ hδM hFn hGn hMF hMG hX hY
  have he := mul_le_mul_of_nonneg_left
    (bndNc_data_norm_restrict hab hδ (hFnGlobal.sub hG) hsub) hL.le
  have hbound : (lipschitz14Constant M+2)*fC2Norm t δ (fun s => F n s-G s) ≤ η :=
    he.trans hn.le
  exact ⟨hr.mono hbound,hw.mono hbound,hf.mono hbound⟩

end CriticalCollapse.BnChainE
