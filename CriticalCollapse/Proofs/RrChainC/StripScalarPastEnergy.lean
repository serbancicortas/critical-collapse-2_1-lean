module

public import CriticalCollapse.Proofs.RrChainC.StripTransversalEnergyClosed

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.6): the scalar
energy inequality and identity use only the characteristic rectangle
ending at the point in question. All partials stay on the solution
domain, even when the rectangle collapses to either data edge. -/
theorem strip2B_scalarPastEnergy {D : Set (ℝ × ℝ)} {u uEnd VEnd V a : ℝ}
    {ψ G : ℝ × ℝ → ℝ} (hu : u ≤ uEnd) (hEnd : uEnd < 0) (hV : VEnd ≤ V)
    (hD : UniqueDiffOn ℝ D) (hψ : ContDiffOn ℝ 2 ψ D)
    (hsub : Icc u uEnd ×ˢ Icc VEnd V ⊆ D)
    (hG : ContinuousOn G (Icc u uEnd ×ˢ Icc VEnd V))
    (hleft : ∀ t ∈ Icc VEnd V, ψ (uEnd,t) = 0)
    (hbottom : ∀ s ∈ Icc u uEnd, ψ (s,VEnd) = 0)
    (hode : ∀ p ∈ Icc u uEnd ×ˢ Icc VEnd V,
      partialU D (partialV D ψ) p = partialV D ψ p/(2*|p.1|) + G p) :
    let f := partialU D ψ
    let g := partialV D ψ
    ((∫ t in VEnd..V, g (u,t)^2) +
      (∫ s in u..uEnd, ∫ t in VEnd..V, |s|⁻¹*g (s,t)^2) ≤
      4*(∫ s in u..uEnd, ∫ t in VEnd..V, |s| * G (s,t)^2)) ∧
    ((∫ s in u..uEnd, |s|^a*f (s,V)^2) =
      ∫ s in u..uEnd, ∫ t in VEnd..V,
        (|s|^(a-1)*f (s,t)*g (s,t) + 2*|s|^a*f (s,t)*G (s,t))) := by
  intro f g
  let Q := Icc u uEnd ×ˢ Icc VEnd V
  have hf := contDiffOn_partialU (n := 1) hψ hD
  have hg := contDiffOn_partialV (n := 1) hψ hD
  have hneg (p : ℝ × ℝ) (hp : p ∈ Q) : p.1 < 0 := hp.1.2.trans_lt hEnd
  have hE : ContinuousOn (fun p : ℝ × ℝ => |p.1|⁻¹*g p^2) Q :=
    (continuous_fst.abs.continuousOn.inv₀
      (fun p hp => (abs_pos.mpr (hneg p hp).ne).ne')).mul
        ((hg.continuousOn.mono hsub).pow 2)
  have hF : ContinuousOn (fun p : ℝ × ℝ => |p.1| * G p^2) Q :=
    continuous_fst.abs.continuousOn.mul (hG.pow 2)
  have hEin := strip2B_outerIntervalIntegrable hu hV hE
  have hFin := strip2B_outerIntervalIntegrable hu hV hF
  constructor
  · rcases hV.eq_or_lt with rfl | hV'
    · simp
    have hboundary : ContinuousOn (fun t => g (u,t)^2) (Icc VEnd V) :=
      (hg.continuousOn.pow 2).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => hsub ⟨⟨le_rfl,hu⟩,ht⟩)
    have hline (t : ℝ) (ht : t ∈ Icc VEnd V) :
        g (u,t)^2 + (∫ s in u..uEnd, |s|⁻¹*g (s,t)^2) ≤
          4*(∫ s in u..uEnd, |s| * G (s,t)^2) := by
      have hprod : MapsTo (fun s : ℝ => (s,t)) (Icc u uEnd) Q := fun s hs => ⟨hs,ht⟩
      have hpath : MapsTo (fun s : ℝ => (s,t)) (Icc u uEnd) D :=
        fun _ hs => hsub (hprod hs)
      apply strip2B_energyLine hu hEnd
        (hg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          hpath)
        (hG.comp (continuous_id.prodMk continuous_const).continuousOn hprod)
      · exact RiiEps.vertical_zero_partial hV'
          (fun v hv => hsub ⟨⟨hu,le_rfl⟩,hv⟩) hleft ht
      · intro s hs
        have hline : HasDerivWithinAt (fun w : ℝ => (w,t)) (1,0) (Icc u uEnd) s :=
          (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ t)
        have hd := ((hg (s,t) (hsub (hprod hs))).differentiableWithinAt (by norm_num))
          |>.hasFDerivWithinAt
          |>.comp_hasDerivWithinAt s hline hpath
        change HasDerivWithinAt (fun w => g (w,t)) (partialU D g (s,t)) (Icc u uEnd) s at hd
        rw [show partialU D g (s,t) = g (s,t)/(2*|s|)+G (s,t) from hode (s,t) (hprod hs)] at hd
        exact hd
    have hi := intervalIntegral.integral_mono_on (μ := volume) hV'.le
      ((hboundary.intervalIntegrable_of_Icc hV'.le).add hEin.2) (hFin.2.const_mul 4) hline
    rw [intervalIntegral.integral_add (hboundary.intervalIntegrable_of_Icc hV'.le) hEin.2,
      intervalIntegral.integral_const_mul, ← strip2B_rectangleSwap hu hV'.le hE,
      ← strip2B_rectangleSwap hu hV'.le hF] at hi
    exact hi
  · rcases hu.eq_or_lt with rfl | hu'
    · simp
    have hz (s : ℝ) (hs : s ∈ Icc u uEnd) : f (s,VEnd) = 0 :=
      RiiEps.horizontal_zero_partial hu' (fun t ht => hsub ⟨ht,⟨le_rfl,hV⟩⟩) hbottom hs
    rcases hV.eq_or_lt with rfl | hV'
    · simp only [intervalIntegral.integral_same,intervalIntegral.integral_zero]
      rw [← intervalIntegral.integral_zero (a := u) (b := uEnd)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hu'.le] at hs
      simp [hz s hs]
    have hcl : closure (interior Q) = Q := by
      dsimp [Q]
      rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hu'.ne,
        closure_interior_Icc hV'.ne]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu'.le] at hs
    have hsU := abs_pos.mpr (hs.2.trans_lt hEnd).ne
    have hprod : MapsTo (fun t : ℝ => (s,t)) (Icc VEnd V) Q := fun t ht => ⟨hs,ht⟩
    have hpath : MapsTo (fun t : ℝ => (s,t)) (Icc VEnd V) D :=
      fun _ ht => hsub (hprod ht)
    have hf' := hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hpath
    have hg' := hg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hpath
    have hG' := hG.comp (continuous_const.prodMk continuous_id).continuousOn hprod
    have hder (t : ℝ) (ht : t ∈ Ioo VEnd V) :
        HasDerivAt (fun t => |s|^a*f (s,t)^2)
          (|s|^(a-1)*f (s,t)*g (s,t)+2*|s|^a*f (s,t)*G (s,t)) t := by
      have ht' : t ∈ Icc VEnd V := ⟨ht.1.le,ht.2.le⟩
      have hp := hprod ht'
      have hmem : (s,t) ∈ closure (interior D) :=
        closure_mono (interior_mono hsub) (hcl.symm ▸ hp)
      have hcomm := partialU_partialV_comm hψ hD (hsub hp) hmem
      have hd := GammaCe.trace_hasDerivWithinAt hpath
        ((hf (s,t) (hsub hp)).differentiableWithinAt (by norm_num))
      rw [← hcomm,hode (s,t) hp] at hd
      have h := ((hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).pow 2).const_mul (|s|^a)
      convert h using 1
      rw [Real.rpow_sub hsU,Real.rpow_one]
      ring
    have hc : ContinuousOn (fun t => |s|^(a-1)*f (s,t)*g (s,t)+
        2*|s|^a*f (s,t)*G (s,t)) (Icc VEnd V) :=
      ((hf'.const_mul _).mul hg').add ((hf'.const_mul _).mul hG')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hV'.le
      ((hf'.pow 2).const_mul (|s|^a)) hder (hc.intervalIntegrable_of_Icc hV'.le)
    change (∫ t in VEnd..V, |s|^(a-1)*f (s,t)*g (s,t)+2*|s|^a*f (s,t)*G (s,t)) =
      |s|^a*f (s,V)^2 - |s|^a*f (s,VEnd)^2 at hftc
    simpa only [hz s hs,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using hftc.symm

end CriticalCollapse.RrChainC
