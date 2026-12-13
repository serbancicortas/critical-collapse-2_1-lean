module

public import CriticalCollapse.Proofs.BnChainB.Weights

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-W, first-strip moving boundary (BNCD-CLOSE
§3.1 W2). Continuity and nonvanishing of the registered boundary
coordinate give a single positive lower bound before epsilon. -/
theorem bncdW_first_strip_boundary {E : Set ℝ} {Vedge : ℝ → ℝ}
    (hE : IsCompact E) (hc : ContinuousOn Vedge E)
    (hn : ∀ ε ∈ E, Vedge ε ≠ 0) :
    ∃ b > 0, ∀ ε ∈ E, ∀ V : ℝ, |Vedge ε| ≤ |V| → b ≤ |V| := by
  by_cases hne : E.Nonempty
  · obtain ⟨ε,hε,hmin⟩ := hE.exists_isMinOn hne hc.abs
    exact ⟨|Vedge ε|,abs_pos.mpr (hn ε hε),fun e he V hV => (hmin he).trans hV⟩
  · exact ⟨1,by norm_num,fun ε hε => (hne ⟨ε,hε⟩).elim⟩

/-- Graph node BNCD-W, all three Region-I anomalies (BNCD-CLOSE
§3.1 W3, using the RR-P4/BN-01 coordinate bounds). The exponent a
may vary throughout its compact paper range. The three literal anomaly
majorants share one constant before epsilon, radius and coordinate.
The radius may vanish; only the outgoing-coordinate denominator has
an explicit positive lower bound. This is a supplier application lemma,
not an assumption of bounded anomalies. -/
theorem bncdW_anomaly_majorants
    (εa εb Umax vmin vmax Rmax alo ahi : ℝ)
    (hεa : 0 < εa) (hv : 0 < vmin) :
    ∃ C > 0, ∀ ε ∈ Icc εa εb, ∀ U ∈ Icc |Elem.uEps ε| Umax,
      ∀ v ∈ Icc vmin vmax, ∀ r ∈ Icc (0 : ℝ) Rmax, ∀ a ∈ Icc alo ahi,
      ε*r*(U/v)^(a+1) ≤ C ∧
      ε*(U^(a+2)*v^(-a-2)+r^2*(U/v)^(2*a+2)) ≤ C ∧
      ε*U^(a+2)*v^(-a-3) ≤ C := by
  let t0 : ℝ := (2 : ℝ)^(-(1/εa))
  have ht0 : 0 < t0 := Real.rpow_pos_of_pos (by norm_num) _
  let L : Fin 5 → ℝ := ![εa,t0,vmin,0,alo]
  let H : Fin 5 → ℝ := ![εb,Umax,vmax,Rmax,ahi]
  let K : Set (Fin 5 → ℝ) := Set.pi Set.univ (fun i => Icc (L i) (H i))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  let F : (Fin 5 → ℝ) → Fin 3 → ℝ := fun x =>
    ![x 0*x 3*(x 1/x 2)^(x 4+1),
      x 0*((x 1)^(x 4+2)*(x 2)^(-x 4-2)+(x 3)^2*(x 1/x 2)^(2*x 4+2)),
      x 0*(x 1)^(x 4+2)*(x 2)^(-x 4-3)]
  have hFc : ContinuousOn F K := by
    intro x hx
    have hxU : 0 < x 1 := ht0.trans_le (hx 1 (mem_univ _)).1
    have hxV : 0 < x 2 := hv.trans_le (hx 2 (mem_univ _)).1
    have hi (i : Fin 5) : ContinuousAt (fun y : Fin 5 → ℝ => y i) x :=
      (continuous_apply i).continuousAt
    have hd := (hi 1).div (hi 2) hxV.ne'
    have hrp : ContinuousAt (fun y : Fin 5 → ℝ => (y 1/y 2)^(y 4+1)) x := hd.rpow ((hi 4).add continuousAt_const) (Or.inl (div_pos hxU hxV).ne')
    have hU2 : ContinuousAt (fun y : Fin 5 → ℝ => (y 1)^(y 4+2)) x := (hi 1).rpow ((hi 4).add continuousAt_const) (Or.inl hxU.ne')
    have hV2 : ContinuousAt (fun y : Fin 5 → ℝ => (y 2)^(-y 4-2)) x := (hi 2).rpow ((hi 4).neg.sub continuousAt_const) (Or.inl hxV.ne')
    have hV3 : ContinuousAt (fun y : Fin 5 → ℝ => (y 2)^(-y 4-3)) x := (hi 2).rpow ((hi 4).neg.sub continuousAt_const) (Or.inl hxV.ne')
    have hrp2 : ContinuousAt (fun y : Fin 5 → ℝ => (y 1/y 2)^(2*y 4+2)) x := hd.rpow ((continuousAt_const.mul (hi 4)).add continuousAt_const)
      (Or.inl (div_pos hxU hxV).ne')
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact ((hi 0).mul (hi 3)).mul hrp
    · exact (hi 0).mul ((hU2.mul hV2).add (((hi 3).pow 2).mul hrp2))
    · exact ((hi 0).mul hU2).mul hV3
  obtain ⟨B,hB⟩ := hK.bddAbove_image hFc.norm
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro ε hε U hUU v hvv r hrr a haa
  let x : Fin 5 → ℝ := ![ε,U,v,r,a]
  have hx : x ∈ K := by
    intro i _
    fin_cases i
    · exact hε
    · exact ⟨(Elem.bn01_lower_bound (e2 := εb) hεa).2 ε hε |>.trans hUU.1,hUU.2⟩
    · exact hvv
    · exact hrr
    · exact haa
  have hb : ‖F x‖ ≤ max 1 B := (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  have hh (i : Fin 3) : F x i ≤ max 1 B :=
    (le_abs_self _).trans ((show |F x i| ≤ ‖F x‖ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F x) i).trans hb)
  exact ⟨hh 0,hh 1,hh 2⟩

end CriticalCollapse.BnChainB
