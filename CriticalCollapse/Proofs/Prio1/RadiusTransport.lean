module

public import CriticalCollapse.Proofs.RiiOwnerA.OutgoingSlice

@[expose] public section

namespace CriticalCollapse.Prio1

open Set MeasureTheory DoubleNull Riixi300 RiiOwnerA

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): the exact logarithmic error transport
relative to the source outgoing-radius model. This is the integral identity
behind the extension argument; no regularity at the excluded vertex is used. -/
theorem radiusLogRatio_integral {c Λ uIn : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsub : regionII c Λ uIn ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hpos : ∀ p ∈ regionII c Λ uIn, 0 < partialV D r p)
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) :
    let s := uCurve c Λ p.2
    Real.log (partialV D r p / dvRA c Λ p) =
      Real.log (partialV D r (s,p.2) / dvRA c Λ (s,p.2)) -
      ∫ t in p.1..s, Λ/2 *
        ((Ω2 (t,p.2) / partialV D r (t,p.2))*r (t,p.2) -
          ((4:ℝ)^(2*c^2-1/2)*|p.2|^(c^2)*|t|^(-c^2) +
            |Λ|/(4*(c^2+2))*|t|^(2:ℕ))⁻¹*(-t/2)) := by
  intro s
  let R := regionII c Λ uIn
  let γ := Model2.renormLapse D Ω2 r
  let g : ℝ × ℝ → ℝ := fun z =>
    ((4:ℝ)^(2*c^2-1/2)*|z.2|^(c^2)*|z.1|^(-c^2) +
      |Λ|/(4*(c^2+2))*|z.1|^2)⁻¹
  have hs : s < 0 := xi_uCurve_neg_of_neg hc hΛ hp.2.2.2
  have has : p.1 ≤ s := (xi_vCurve_le_iff_le_uCurve hc hΛ hp.2.1 hp.2.2.2).1 hp.2.2.1
  have hmapR : MapsTo (fun t => (t,p.2)) (Icc p.1 s) R := by
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt hs
    exact ⟨hp.1.trans ht.1,ht0,
      (xi_vCurve_le_iff_le_uCurve hc hΛ ht0 hp.2.2.2).2 ht.2,hp.2.2.2⟩
  have hmapD : MapsTo (fun t => (t,p.2)) (Icc p.1 s) D := fun t ht => hsub (hmapR ht)
  have hr3 : ContDiffOn ℝ 3 r D := hSol.2.2.2.1
  have hv1 : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (hr3.of_le (by norm_num)) hSol.2.1
  have hpair : ContinuousOn (fun t : ℝ => (t, p.2)) (Icc p.1 s) :=
    continuous_id.prodMk continuous_const |>.continuousOn
  have hvC := hv1.continuousOn.comp hpair hmapD
  have hrC := hr3.continuousOn.comp hpair hmapD
  have hΩC := hSol.2.2.1.continuousOn.comp hpair hmapD
  have hγC : ContinuousOn (fun t => γ (t, p.2)) (Icc p.1 s) :=
    hΩC.div hvC (fun t ht => (hpos _ (hmapR ht)).ne')
  have hda : ContDiffOn ℝ 1 (dvRA c Λ) R := Rii283.dvRA_contDiffOn
  have hdaCont := hda.continuousOn.comp hpair hmapR
  have hfCont : ContinuousOn (fun t => Real.log (partialV D r (t, p.2) / dvRA c Λ (t, p.2)))
      (Icc p.1 s) :=
    (hvC.div hdaCont (fun _ _ => Phias301.dvRA_pos.ne')).log
      (fun t ht => (div_pos (hpos _ (hmapR ht)) Phias301.dvRA_pos).ne')
  have hdenpos : ∀ t ∈ Icc p.1 s,
      0 < (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |t| ^ (-c ^ 2) +
        |Λ| / (4 * (c ^ 2 + 2)) * |t| ^ 2 := by
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt hs
    have hv0 : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
    have hx0 : 0 < |t| := abs_pos.mpr ht0.ne
    positivity
  have hgC : ContinuousOn (fun t => g (t, p.2)) (Icc p.1 s) := by
    have hcP : ContinuousOn (fun t : ℝ => |t| ^ (-c ^ 2)) (Icc p.1 s) :=
      continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hs).ne))
    exact ((continuousOn_const.mul hcP).add (continuousOn_const.mul (continuous_abs.pow 2).continuousOn)).inv₀
      (fun t ht => (hdenpos t ht).ne')
  let d : ℝ → ℝ := fun t => Λ / 2 * (γ (t, p.2) * r (t, p.2) - g (t, p.2) * (-t / 2))
  have hdC : ContinuousOn d (Icc p.1 s) :=
    continuousOn_const.mul ((hγC.mul hrC).sub (hgC.mul (continuous_id.neg.div_const 2).continuousOn))
  have hd : ∀ t ∈ Icc p.1 s,
      HasDerivWithinAt (fun t => Real.log (partialV D r (t, p.2) / dvRA c Λ (t, p.2)))
        (d t) (Icc p.1 s) t := by
    intro t ht
    have htD := hmapD ht
    have hdv := (hv1.differentiableOn one_ne_zero _ htD).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t (Icc p.1 s)).prodMk (hasDerivWithinAt_const t (Icc p.1 s) p.2)) hmapD
    have hdv' : HasDerivWithinAt (fun t => partialV D r (t, p.2))
        (partialU D (partialV D r) (t, p.2)) (Icc p.1 s) t := hdv
    have hlogv := hdv'.log (hpos _ (hmapR ht)).ne'
    have heq : partialU D (partialV D r) (t, p.2) / partialV D r (t, p.2) =
        Λ / 2 * γ (t, p.2) * r (t, p.2) := by
      have hw := (hSol.2.2.2.2.2.2 _ htD).2.1
      dsimp [γ, Model2.renormLapse]
      field_simp [(hpos _ (hmapR ht)).ne']
      nlinarith only [hw]
    rw [heq] at hlogv
    have hloga : DifferentiableOn ℝ (fun z => Real.log (dvRA c Λ z)) R :=
      (hda.log (fun _ _ => Phias301.dvRA_pos.ne')).differentiableOn one_ne_zero
    have hdaD := (hloga _ (hmapR ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t (Icc p.1 s)).prodMk (hasDerivWithinAt_const t (Icc p.1 s) p.2)) hmapR
    have hdaD' : HasDerivWithinAt (fun t => Real.log (dvRA c Λ (t, p.2)))
        (partialU R (fun z => Real.log (dvRA c Λ z)) (t, p.2)) (Icc p.1 s) t := hdaD
    rw [approximate_outgoing_log_derivative hc hΛ (hmapR ht)] at hdaD'
    convert (hlogv.sub hdaD').congr
      (fun z hz => Real.log_div (hpos _ (hmapR hz)).ne' Phias301.dvRA_pos.ne')
      (Real.log_div (hpos _ (hmapR ht)).ne' Phias301.dvRA_pos.ne') using 1
    dsimp [d, g]
    ring
  have hi := hdC.intervalIntegrable_of_Icc (μ := volume) has
  have he : (∫ t in p.1..s, d t) =
      Real.log (partialV D r (s,p.2) / dvRA c Λ (s,p.2)) -
        Real.log (partialV D r p / dvRA c Λ p) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le has hfCont
      (fun t ht => (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hi
  change Real.log (partialV D r p / dvRA c Λ p) =
    Real.log (partialV D r (s,p.2) / dvRA c Λ (s,p.2)) - ∫ t in p.1..s, d t
  linarith

end CriticalCollapse.Prio1
