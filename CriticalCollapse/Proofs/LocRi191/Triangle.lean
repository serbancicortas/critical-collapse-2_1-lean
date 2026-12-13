module

public import CriticalCollapse.Proofs.Gt18p.PastIntegration
public import CriticalCollapse.Proofs.GarfR2.Energy

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set MeasureTheory DoubleNull CentreExt

/-- Graph node RIA-IE: Fubini on the closed centre
triangle, with the original (possibly negative) endpoints. -/
theorem riaIe_triangle_swap {u v : ℝ} (huv : u ≤ v) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (centreTriangle u v)) :
    (∫ s in u..v, ∫ t in s..v, f (s,t)) =
      ∫ t in u..v, ∫ s in u..t, f (s,t) := by
  let g : ℝ × ℝ → ℝ := fun p => f (p.1+u,p.2+u)
  have hg : ContinuousOn g (centreTriangle 0 (v-u)) := by
    apply hf.comp (by fun_prop)
    intro p hp
    exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hi := Gt18p.past_integral_swap (sub_nonneg.mpr huv) le_rfl hg
  have he : (∫ t in 0..(v-u), ∫ s in 0..min (v-u) t, g (s,t)) =
      ∫ t in 0..(v-u), ∫ s in 0..t, g (s,t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (sub_nonneg.mpr huv)] at ht
    dsimp only
    rw [min_eq_right ht.2]
  rw [he] at hi
  have hleft : (∫ s in 0..(v-u), ∫ t in s..(v-u), g (s,t)) =
      ∫ s in u..v, ∫ t in s..v, f (s,t) := by
    calc
      _ = ∫ s in 0..(v-u), ∫ t in (s+u)..v, f (s+u,t) := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp only [g]
        simpa only [sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right (fun t => f (s+u,t)) u (a := s) (b := v-u))
      _ = _ := by
        simpa only [zero_add, sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right (fun s => ∫ t in s..v, f (s,t)) u
            (a := 0) (b := v-u))
  have hright : (∫ t in 0..(v-u), ∫ s in 0..t, g (s,t)) =
      ∫ t in u..v, ∫ s in u..t, f (s,t) := by
    calc
      _ = ∫ t in 0..(v-u), ∫ s in u..(t+u), f (s,t+u) := by
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only [g]
        simpa only [zero_add] using
          (intervalIntegral.integral_comp_add_right (fun s => f (s,t+u)) u (a := 0) (b := t))
      _ = _ := by
        simpa only [zero_add, sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right (fun t => ∫ s in u..t, f (s,t)) u
            (a := 0) (b := v-u))
  exact hleft.symm.trans (hi.trans hright)

/-- Graph node RIA-IE: the outgoing derivative
integrates to its upper flux, with zero centre flux, in the original domain D. -/
theorem riaIe_integral_partialV {D : Set (ℝ × ℝ)} {u v : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (huv : u ≤ v) (hsub : centreTriangle u v ⊆ D)
    (hc : ∀ t ∈ Icc u v, f (t,t) = 0) :
    (∫ s in u..v, ∫ t in s..v, partialV D f (s,t)) = ∫ s in u..v, f (s,v) := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le huv] at hs
  have hm : MapsTo (fun t => (s,t)) (Icc s v) D :=
    fun t ht => hsub ⟨hs.1, ht.1, ht.2⟩
  dsimp only
  rw [Gt18p.integral_partialV hs.2 hD hf hm, hc s hs, sub_zero]

/-- Graph node RIA-IE: the incoming derivative
integrates to minus its left flux, with zero centre flux. This is the
sign needed for 's a=partialU, b=partialV convention. -/
theorem riaIe_integral_partialU {D : Set (ℝ × ℝ)} {u v : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (huv : u ≤ v) (hsub : centreTriangle u v ⊆ D)
    (hc : ∀ t ∈ Icc u v, f (t,t) = 0) :
    (∫ s in u..v, ∫ t in s..v, partialU D f (s,t)) = -(∫ t in u..v, f (u,t)) := by
  rw [riaIe_triangle_swap huv ((contDiffOn_partialU (n := 0) hf hD).continuousOn.mono hsub)]
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le huv] at ht
  have hm : MapsTo (fun s => (s,t)) (Icc u t) D :=
    fun s hs => hsub ⟨hs.1, hs.2, ht.2⟩
  dsimp only
  rw [Gt18p.integral_partialU ht.1 hD hf hm, hc t ht, zero_sub]

/-- Graph node RIA-IE: continuity on the compact
triangle supplies integrability of its iterated integral. -/
theorem riaIe_inner_integrable {u v : ℝ} (huv : u ≤ v) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (centreTriangle u v)) :
    IntervalIntegrable (fun s => ∫ t in s..v, f (s,t)) volume u v := by
  let g : ℝ × ℝ → ℝ := fun p => f (p.1+u,p.2+u)
  have hg : ContinuousOn g (centreTriangle 0 (v-u)) := by
    apply hf.comp (by fun_prop)
    intro p hp
    exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hi := Gt18p.past_inner_integrable (sub_nonneg.mpr huv) le_rfl hg
  have hi' : IntervalIntegrable (fun s => ∫ t in (s+u)..v, f (s+u,t))
      volume 0 (v-u) := by
    apply hi.congr
    intro s hs
    dsimp only [g]
    simpa only [sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right (fun t => f (s+u,t)) u (a := s) (b := v-u))
  simpa only [zero_add, sub_add_cancel] using
    (IntervalIntegrable.comp_add_right_iff (f := fun s => ∫ t in s..v, f (s,t))
      (c := u)).mp hi'

/-- Graph node RIA-IE: linearity of integration
on the triangle, with all integrability obligations discharged by continuity. -/
theorem riaIe_triangle_integral_sub {u v : ℝ} (huv : u ≤ v) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (centreTriangle u v)) (hg : ContinuousOn g (centreTriangle u v)) :
    (∫ s in u..v, ∫ t in s..v, (f (s,t) - g (s,t))) =
      (∫ s in u..v, ∫ t in s..v, f (s,t)) - ∫ s in u..v, ∫ t in s..v, g (s,t) := by
  calc
    _ = ∫ s in u..v, ((∫ t in s..v, f (s,t)) - ∫ t in s..v, g (s,t)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le huv] at hs
      dsimp only
      have hm : MapsTo (fun t => (s,t)) (Icc s v) (centreTriangle u v) :=
        fun t ht => ⟨hs.1, ht.1, ht.2⟩
      apply intervalIntegral.integral_sub
      · exact (hf.comp (by fun_prop) hm).intervalIntegrable_of_Icc hs.2
      · exact (hg.comp (by fun_prop) hm).intervalIntegrable_of_Icc hs.2
    _ = _ := intervalIntegral.integral_sub (riaIe_inner_integrable huv hf)
      (riaIe_inner_integrable huv hg)

/-- Graph node RIA-IE: the exact
energy-divergence identity for a C² scalar difference whose first derivatives
vanish on the centre. The first-jet conditions are precisely RIA-JET(i)'s
conclusions; no regularity outside D is used. -/
theorem riaIe_energy_divergence {D : Set (ℝ × ℝ)} {u v : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (huv : u ≤ v) (hsub : centreTriangle u v ⊆ D)
    (hc : ∀ t ∈ Icc u v, partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0) :
    (∫ t in u..v, (partialV D f (u,t))^2) +
        (∫ s in u..v, (partialU D f (s,v))^2) =
      ∫ s in u..v, ∫ t in s..v,
        (partialV D (fun q => (partialU D f q)^2) (s,t) -
          partialU D (fun q => (partialV D f q)^2) (s,t)) := by
  have hA : ContDiffOn ℝ 1 (fun q => (partialU D f q)^2) D :=
    (contDiffOn_partialU (n := 1) hf hD).pow 2
  have hB : ContDiffOn ℝ 1 (fun q => (partialV D f q)^2) D :=
    (contDiffOn_partialV (n := 1) hf hD).pow 2
  rw [riaIe_triangle_integral_sub huv
    ((contDiffOn_partialV (n := 0) hA hD).continuousOn.mono hsub)
    ((contDiffOn_partialU (n := 0) hB hD).continuousOn.mono hsub),
    riaIe_integral_partialV hD hA huv hsub (fun t ht => by rw [(hc t ht).1]; norm_num),
    riaIe_integral_partialU hD hB huv hsub (fun t ht => by rw [(hc t ht).2]; norm_num)]
  ring

end CriticalCollapse.LocRi191
