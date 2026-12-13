module

public import CriticalCollapse.Proofs.BnChainD.SliceJets
public import CriticalCollapse.Proofs.BnChainD.Margins
public import CriticalCollapse.Proofs.CovRootB.Parametrization

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology YClass

/-- Graph node BNC-07, assembly on the
actual ambient cone. The radial inverse is constructed from C4 radius
and the positive ambient slope. The same fixed interior segment works
eventually for the moving domains. Ambient derivatives restrict to the
closed cone interval before taking the inverse and composition limits.
No inverse regularity, inverse identity or endpoint jet formula is an
extra hypothesis. The displayed convergence inputs are analytic inputs
from the source compact convergence, not a named predecessor fragment. -/
theorem bnc07_data_of_spacetime {E : Type*} {a rIn μ c C : ℝ}
    (hrIn : 0 < rIn) (hμ : 0 < μ) (hc : 0 < c) (hC : 0 < C)
    {X : E → ℝ} {D : E → Set (ℝ × ℝ)}
    {r φ : E → ℝ × ℝ → ℝ} {e : ℕ → E} {e₀ : E}
    (hX : ∀ i, a < X i) (hDX : ∀ i, UniqueDiffOn ℝ (D i))
    (hcone : ∀ i, ∀ ξ ∈ Icc a (X i), (a,ξ) ∈ D i)
    (hr : ∀ i, ContDiffOn ℝ 4 (r i) (D i))
    (hφ : ∀ i, ContDiffOn ℝ 3 (φ i) (D i))
    (hcentre : ∀ i, r i (a,a) = 0)
    (hslope : ∀ i, ∀ ξ ∈ Icc a (X i),
      c ≤ partialV (D i) (r i) (a,ξ) ∧ |partialV (D i) (r i) (a,ξ)| ≤ C)
    (hmargin : ∀ i, rIn+μ ≤ r i (a,X i))
    (hlimX : Tendsto (fun n => X (e n)) atTop (𝓝 (X e₀)))
    (hlr : ∀ b < X e₀, ∀ j ≤ 2,
      TendstoUniformlyOn (fun n => ((partialV (D (e n)))^[j] (r (e n))))
        ((partialV (D e₀))^[j] (r e₀)) atTop ({a} ×ˢ Icc a b))
    (hlφ : ∀ b < X e₀, ∀ j ≤ 2,
      TendstoUniformlyOn (fun n => ((partialV (D (e n)))^[j] (φ (e n))))
        ((partialV (D e₀))^[j] (φ e₀)) atTop ({a} ×ˢ Icc a b)) :
    let H := rIn+μ/2
    let b := X e₀-μ/(4*C)
    let ξ := fun i => Function.invFunOn (fun t => r i (a,t)) (Icc a (X i))
    a < b ∧
    (∀ᶠ n in atTop, MapsTo (ξ (e n)) (Icc 0 H) (Icc a b)) ∧
    (∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fun t => r (e n) (a,t)) (Icc a b))
      (iteratedDerivWithin j (fun t => r e₀ (a,t)) (Icc a b)) atTop (Icc a b)) ∧
    (∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fun t => φ (e n) (a,t)) (Icc a b))
      (iteratedDerivWithin j (fun t => φ e₀ (a,t)) (Icc a b)) atTop (Icc a b)) ∧
    (∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (ξ (e n)) (Icc 0 H))
      (iteratedDerivWithin j (ξ e₀) (Icc 0 H)) atTop (Icc 0 H)) ∧
    (∀ ρ ∈ Icc 0 H,
      derivWithin (ξ e₀) (Icc 0 H) ρ =
        1/derivWithin (fun t => r e₀ (a,t)) (Icc a b) (ξ e₀ ρ) ∧
      iteratedDerivWithin 2 (ξ e₀) (Icc 0 H) ρ =
        -iteratedDerivWithin 2 (fun t => r e₀ (a,t)) (Icc a b) (ξ e₀ ρ)/
          (derivWithin (fun t => r e₀ (a,t)) (Icc a b) (ξ e₀ ρ))^3) ∧
    Tendsto (fun n => ckNorm 2 rIn
      ((fun ρ => φ (e n) (a,ξ (e n) ρ))-(fun ρ => φ e₀ (a,ξ e₀ ρ))))
      atTop (𝓝 0) := by
  let H := rIn+μ/2
  let b := X e₀-μ/(4*C)
  let R (i : E) (t : ℝ) := r i (a,t)
  let P (i : E) (t : ℝ) := φ i (a,t)
  let ξ (i : E) := Function.invFunOn (R i) (Icc a (X i))
  have hH : 0 < H := by dsimp [H]; positivity
  have hR (i : E) : ContDiffOn ℝ 4 (R i) (Icc a (X i)) :=
    (hr i).comp (contDiffOn_const.prodMk contDiffOn_id) (hcone i)
  have hP (i : E) : ContDiffOn ℝ 3 (P i) (Icc a (X i)) :=
    (hφ i).comp (contDiffOn_const.prodMk contDiffOn_id) (hcone i)
  have hd (i : E) (t : ℝ) (ht : t ∈ Icc a (X i)) :
      derivWithin (R i) (Icc a (X i)) t = partialV (D i) (r i) (a,t) := by
    simpa only [iteratedDerivWithin_one,Function.iterate_one] using
      BnChainB.bncdTU_slice_jet (hDX i) (uniqueDiffOn_Icc (hX i)) a (hcone i) 1
        ((hr i).of_le (by norm_num)) t ht
  have hpos (i : E) (t : ℝ) (ht : t ∈ Icc a (X i)) :
      0 < derivWithin (R i) (Icc a (X i)) t := by
    rw [hd i t ht]
    exact hc.trans_le (hslope i t ht).1
  have hM (i : E) : H+μ/2 ≤ R i (X i) := by dsimp [H,R]; linarith [hmargin i]
  have hparam (i : E) := CovRootB.covCutm_parametrization_of_inputs (hX i) hH
    (by positivity : 0 < μ/2) ⟨hR i,hP i,hpos i⟩ (hcentre i) (hM i)
  have hsub (i : E) : Icc (0:ℝ) H ⊆ Icc 0 (R i (X i)) :=
    Icc_subset_Icc le_rfl (by linarith [hM i])
  have hξreg (i : E) : ContDiffOn ℝ 2 (ξ i) (Icc 0 H) :=
    ((hparam i).2.2.2.2.1.of_le (by norm_num)).mono (hsub i)
  have hξmap (i : E) : MapsTo (ξ i) (Icc 0 H) (Icc a (X i)) := by
    intro ρ hρ
    exact Function.invFunOn_mem ((hparam i).2.2.1.surjOn (hsub i hρ))
  have hξeq (i : E) (ρ : ℝ) (hρ : ρ ∈ Icc 0 H) : R i (ξ i ρ) = ρ :=
    Function.invFunOn_eq ((hparam i).2.2.1.surjOn (hsub i hρ))
  have hder (i : E) (t : ℝ) (ht : t ∈ Icc a (X i)) :=
    ((hR i).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hupper (i : E) (t : ℝ) (ht : t ∈ Icc a (X i)) :
      |derivWithin (R i) (Icc a (X i)) t| ≤ C := by
    rw [hd i t ht]
    exact (hslope i t ht).2
  have hm₀ : MapsTo (ξ e₀) (Icc 0 H) (Icc a b) := by
    intro ρ hρ
    refine ⟨(hξmap e₀ hρ).1,?_⟩
    have he := bnc07_inverse_margin hC (hder e₀) (hupper e₀) (hξmap e₀ hρ)
      hρ.2 (hξeq e₀ ρ hρ) (hmargin e₀)
    dsimp [b]
    have hdiv : μ/(4*C) ≤ μ/(2*C) := by
      apply div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith)
    linarith
  have hab : a < b := by
    have hρ : H ∈ Icc (0:ℝ) H := ⟨hH.le,le_rfl⟩
    have he := bnc07_inverse_margin hC (hder e₀) (hupper e₀) (hξmap e₀ hρ)
      hρ.2 (hξeq e₀ H hρ) (hmargin e₀)
    have hgap : 0 < μ/(4*C) := by positivity
    have heq : μ/(2*C) = 2*(μ/(4*C)) := by field_simp; ring
    rw [heq] at he
    dsimp [b]
    linarith [(hξmap e₀ hρ).1]
  have hbX : b < X e₀ := by
    dsimp [b]
    have hp : 0 < μ/(4*C) := by positivity
    linarith
  have hm : ∀ᶠ n in atTop, MapsTo (ξ (e n)) (Icc 0 H) (Icc a b) :=
    bnc07_eventual_common_segment hμ hC hlimX
      (fun n => hder (e n)) (fun n => hupper (e n))
      (fun n => hξmap (e n)) (fun n => hξeq (e n)) (fun n => hmargin (e n))
  have hdom : ∀ᶠ n in atTop, Icc a b ⊆ Icc a (X (e n)) := by
    filter_upwards [hlimX.eventually (eventually_gt_nhds hbX)] with n hn
    exact Icc_subset_Icc le_rfl hn.le
  have hdom₀ : Icc a b ⊆ Icc a (X e₀) := Icc_subset_Icc le_rfl hbX.le
  have hconeS : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, (a,t) ∈ D (e n) := by
    filter_upwards [hdom] with n hn t ht
    exact hcone _ _ (hn ht)
  have hRlim := bnc07_slice_jet_limit hab (fun n => hDX (e n)) (hDX e₀)
    (fun n => (hr (e n)).of_le (by norm_num)) ((hr e₀).of_le (by norm_num))
    hconeS (fun t ht => hcone e₀ t (hdom₀ ht)) (hlr b hbX)
  have hPlim := bnc07_slice_jet_limit hab (fun n => hDX (e n)) (hDX e₀)
    (fun n => (hφ (e n)).of_le (by norm_num)) ((hφ e₀).of_le (by norm_num))
    hconeS (fun t ht => hcone e₀ t (hdom₀ ht)) (hlφ b hbX)
  have hdS (i : E) (hi : Icc a b ⊆ Icc a (X i)) (t : ℝ) (ht : t ∈ Icc a b) :
      derivWithin (R i) (Icc a b) t = partialV (D i) (r i) (a,t) := by
    simpa only [iteratedDerivWithin_one,Function.iterate_one] using
      BnChainB.bncdTU_slice_jet (hDX i) (uniqueDiffOn_Icc hab) a
        (fun y hy => hcone i y (hi hy)) 1 ((hr i).of_le (by norm_num)) t ht
  have hlower (i : E) (hi : Icc a b ⊆ Icc a (X i)) (t : ℝ) (ht : t ∈ Icc a b) :
      c ≤ derivWithin (R i) (Icc a b) t := by rw [hdS i hi t ht]; exact (hslope i t (hi ht)).1
  have hreg : ∀ᶠ n in atTop,
      ContDiffOn ℝ 2 (R (e n)) (Icc a b) ∧ ContDiffOn ℝ 2 (P (e n)) (Icc a b) ∧
      ContDiffOn ℝ 2 (ξ (e n)) (Icc 0 H) ∧ MapsTo (ξ (e n)) (Icc 0 H) (Icc a b) ∧
      (∀ ρ ∈ Icc 0 H, R (e n) (ξ (e n) ρ)=ρ) ∧
      ∀ t ∈ Icc a b, c ≤ derivWithin (R (e n)) (Icc a b) t := by
    filter_upwards [hdom,hm] with n hn hmn
    exact ⟨((hR _).of_le (by norm_num)).mono hn,((hP _).of_le (by norm_num)).mono hn,
      hξreg _,hmn,hξeq _,hlower _ hn⟩
  obtain ⟨hInv,_⟩ := bnc07_equal_radius_eventually hab hH hc
    (((hR e₀).of_le (by norm_num)).mono hdom₀)
    (((hP e₀).of_le (by norm_num)).mono hdom₀)
    (hξreg e₀) hm₀ (hξeq e₀) (hlower e₀ hdom₀) hreg hRlim hPlim
  have hI : Icc (0:ℝ) rIn ⊆ Icc 0 H := Icc_subset_Icc le_rfl (by dsimp [H]; linarith)
  have hregI : ∀ᶠ n in atTop,
      ContDiffOn ℝ 2 (R (e n)) (Icc a b) ∧ ContDiffOn ℝ 2 (P (e n)) (Icc a b) ∧
      ContDiffOn ℝ 2 (ξ (e n)) (Icc 0 rIn) ∧ MapsTo (ξ (e n)) (Icc 0 rIn) (Icc a b) ∧
      (∀ ρ ∈ Icc 0 rIn, R (e n) (ξ (e n) ρ)=ρ) ∧
      ∀ t ∈ Icc a b, c ≤ derivWithin (R (e n)) (Icc a b) t := by
    filter_upwards [hreg] with n hn
    exact ⟨hn.1,hn.2.1,hn.2.2.1.mono hI,hn.2.2.2.1.mono hI Subset.rfl,
      fun ρ hρ => hn.2.2.2.2.1 ρ (hI hρ),hn.2.2.2.2.2⟩
  obtain ⟨_,hData⟩ := bnc07_equal_radius_eventually hab hrIn hc
    (((hR e₀).of_le (by norm_num)).mono hdom₀)
    (((hP e₀).of_le (by norm_num)).mono hdom₀)
    ((hξreg e₀).mono hI) (hm₀.mono hI Subset.rfl) (fun ρ hρ => hξeq e₀ ρ (hI hρ))
    (hlower e₀ hdom₀) hregI hRlim hPlim
  exact ⟨hab,hm,hRlim,hPlim,hInv,
    bnc07_inverse_jets hab hH (((hR e₀).of_le (by norm_num)).mono hdom₀)
      (hξreg e₀) hm₀ (hξeq e₀) (fun t ht => hc.trans_le (hlower e₀ hdom₀ t ht)),hData⟩

end CriticalCollapse.BnChainD
