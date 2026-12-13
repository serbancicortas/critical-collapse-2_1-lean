module

public import CriticalCollapse.Proofs.P5a288.Flux
public import CriticalCollapse.Proofs.Ren227.Field

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288
open scoped ContDiff

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-dv-phi-low
(source L2131–2134): vertical-trace scalar-jet step, including a zero-width bootstrap rectangle. The Taylor coefficients
are the source characteristic jets; the correction has zero bottom jets
and its A4 outgoing flux bound. The coefficient is uniform in the point
and the derivative order. -/
theorem scalar_low_on_vertical_trace {a b T w C_H C : ℝ} {k : ℕ}
    {D : Set (ℝ × ℝ)} {φa : ℝ × ℝ → ℝ} (c : ℕ → ℝ → ℝ)
    (_hT : 0 < T) (hT1 : T ≤ 1) (hw : 0 ≤ w)
    (hCH : 0 ≤ C_H) (hC : 0 ≤ C)
    (hD : UniqueDiffOn ℝ D) (hDI : D ⊆ Icc a b ×ˢ (univ : Set ℝ))
    {u : ℝ} (hu : u ∈ Icc a b) (hx : 0 < |u|) (hx1 : |u| ≤ 1)
    (htrace : ∀ v ∈ Icc 0 T, (u,v) ∈ D)
    (hφa : ContDiffOn ℝ k φa D)
    (hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) (Icc a b))
    (hcoef : ∀ u ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |c j u| ≤ C_H * |u| ^ ((j:ℝ)*w))
    (hjets : ∀ u ∈ Icc a b, ∀ j ≤ k,
      ((partialV D)^[j] φa) (u,0) = c j u)
    (hflux : ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      (∫ t in 0..V, (((partialV D)^[i+1]
        (fun p => φa p - Ren227.taylorVPart k c 0 p)) (u,t))^2) ≤
          C * V^2 * |u| ^ (2*((i:ℝ)+1)*w)) :
    ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] φa) (u,V) - c i u| ≤
        (C+1+(k+1)*C_H) * V * |u| ^ (((i:ℝ)+1)*w) := by
  intro V hV i hik
  let P := Ode.taylorPoly k (fun j => c j u)
  let f := fun t => ((partialV D)^[i] φa) (u,t) - iteratedDeriv i P t
  let g := fun t => ((partialV D)^[i+1] φa) (u,t) - iteratedDeriv (i+1) P t
  have hpoly : ContDiff ℝ ∞ P := Ode.contDiff_taylorPoly k _
  have hpj (j : ℕ) : Differentiable ℝ (iteratedDeriv j P) :=
    hpoly.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))
  have hreg : ContDiffOn ℝ 1 ((partialV D)^[i] φa) D :=
    Calc.contDiffOn_iterate_partialV hD i 1
      (hφa.of_le (by exact_mod_cast (show 1+i ≤ k by omega)))
  have hregg : ContinuousOn ((partialV D)^[i+1] φa) D := by
    have hh := Calc.contDiffOn_iterate_partialV hD (i+1) 0
      (hφa.of_le (by exact_mod_cast (show 0+(i+1) ≤ k by omega)))
    exact hh.continuousOn
  have hsub : ∀ t ∈ Icc 0 V, (u,t) ∈ D :=
    fun t ht => htrace t ⟨ht.1,ht.2.trans hV.2⟩
  have hf : ContinuousOn f (Icc 0 V) :=
    (hreg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsub).sub
      (hpj i).continuous.continuousOn
  have hg : ContinuousOn g (Icc 0 V) :=
    (hregg.comp (continuous_const.prodMk continuous_id).continuousOn hsub).sub
      (hpj (i+1)).continuous.continuousOn
  have hd : ∀ t ∈ Icc 0 V, HasDerivWithinAt f (g t) (Icc 0 V) t := by
    intro t ht
    have hl : HasDerivWithinAt (fun v : ℝ => (u,v)) (0,1) (Icc 0 V) t :=
      (hasDerivWithinAt_const t (Icc 0 V) u).prodMk (hasDerivWithinAt_id t (Icc 0 V))
    have hh := (hreg.differentiableOn one_ne_zero (u,t) (hsub t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hl hsub
    have hp := ((hpj i t).hasDerivAt).hasDerivWithinAt (s := Icc 0 V)
    have he : deriv (iteratedDeriv i P) t = iteratedDeriv (i+1) P t := by
      rw [iteratedDeriv_succ]
    rw [he] at hp
    convert hh.sub hp using 1
    · rfl
    · dsimp only [g]
      rw [Function.iterate_succ_apply']
      rfl
  have hp0 : iteratedDeriv i P 0 = c i u :=
    P52gData.iteratedTaylor_at_zero k (fun j => c j u) (by omega)
  have hz : f 0 = 0 := by dsimp only [f]; rw [hp0,hjets u hu i (by omega),sub_self]
  have hrep (j : ℕ) (hj : j ≤ k) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ((partialV D)^[j] (fun p => φa p - Ren227.taylorVPart k c 0 p)) (u,t) =
        ((partialV D)^[j] φa) (u,t) - iteratedDeriv j P t := by
    rw [Ren227.iterate_partialV_sub_taylor hDI hD hφa c hc hj (htrace t ht)]
    dsimp only
    rw [Ren227.taylorVPart_eq]
  have hfluxg : (∫ t in 0..V, (g t)^2) ≤
      (C+1)^2*V^2*(|u|^(((i:ℝ)+1)*w))^2 := by
    have hh := hflux V hV i (by omega)
    have he : (∫ t in 0..V, (((partialV D)^[i+1]
        (fun p => φa p - Ren227.taylorVPart k c 0 p)) (u,t))^2) =
        ∫ t in 0..V, (g t)^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hV.1] at ht
      dsimp only
      rw [hrep (i+1) hik t ⟨ht.1,ht.2.trans hV.2⟩]
    rw [he] at hh
    have hpow : |u|^(2*((i:ℝ)+1)*w) = (|u|^(((i:ℝ)+1)*w))^2 := by
      rw [← Real.rpow_mul_natCast hx.le]
      congr 1
      ring
    rw [hpow] at hh
    apply hh.trans
    have hc2 : C ≤ (C+1)^2 := by nlinarith
    gcongr
  have hfbound := vanishing_jet_bound_of_flux
    (show V ∈ Icc 0 1 from ⟨hV.1,hV.2.trans hT1⟩)
    (by linarith : 0 ≤ C+1) (Real.rpow_nonneg hx.le _) hf hg hd hz hfluxg
  have htbound := P52gData.iteratedTaylor_increment_bound k (fun j => c j u)
    (m := i) hx hx1 hw hCH (hcoef u hu) ⟨hV.1,hV.2.trans hT1⟩
  rw [hp0] at htbound
  calc
    |((partialV D)^[i] φa) (u,V) - c i u| =
        |f V + (iteratedDeriv i P V - c i u)| := by dsimp only [f]; congr 1; ring
    _ ≤ |f V| + |iteratedDeriv i P V - c i u| := abs_add_le _ _
    _ ≤ (C+1)*V*|u|^(((i:ℝ)+1)*w) +
        ((k+1)*C_H*|u|^(((i:ℝ)+1)*w))*V := add_le_add hfbound htbound
    _ = _ := by ring

end CriticalCollapse.ExtOwnerA
