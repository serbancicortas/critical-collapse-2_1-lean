module

public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri
public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

set_option autoImplicit false

/-- The first four outgoing radius derivatives at a normalized centre are
fixed by the mixed radius equation, independently of the scalar trace. -/
theorem bndThmp_centre_radius_jets {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D))
    (hdiag : ∀ t, (t,t) ∈ D → UniqueDiffWithinAt ℝ {x : ℝ | (x,x) ∈ D} t)
    (hcentre : ∀ t, (t,t) ∈ D → r (t,t) = 0 ∧
      Ω (t,t) = 1 ∧ partialV D r (t,t) = 1 / 2)
    {t : ℝ} (ht : (t,t) ∈ D) :
    partialV D r (t,t) = 1 / 2 ∧
    partialV D (partialV D r) (t,t) = 0 ∧
    partialV D (partialV D (partialV D r)) (t,t) = -Λ / 4 ∧
    partialV D (partialV D (partialV D (partialV D r))) (t,t) = 0 := by
  let V := partialV D
  let U := partialU D
  let f := fun p => (Λ / 2) * (Ω p * r p)
  have hD := hsol.2.1
  have hr : ContDiffOn ℝ 4 r D := hsol.2.2.2.1
  have hΩ : ContDiffOn ℝ 3 Ω D := hsol.2.2.1
  have hVr : ContDiffOn ℝ 3 (V r) D := Calc.contDiffOn_partialV hD hr
  have hVVr : ContDiffOn ℝ 2 (V (V r)) D := Calc.contDiffOn_partialV hD hVr
  have hVVVr : ContDiffOn ℝ 1 (V (V (V r))) D := Calc.contDiffOn_partialV hD hVVr
  have hwave : EqOn (U (V r)) f D := by
    intro p hp
    have heq := (hsol.2.2.2.2.2.2 p hp).2.1
    change 2 * U (V r) p = _ at heq
    dsimp only [f]
    linarith only [heq]
  have htan {F : ℝ × ℝ → ℝ} {c : ℝ} (hF : DifferentiableOn ℝ F D)
      (htrace : ∀ s, (s,s) ∈ D → F (s,s) = c) {s : ℝ} (hs : (s,s) ∈ D) :
      U F (s,s) + V F (s,s) = 0 :=
    Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
      (hF _ hs) htrace (hdiag s hs) (hD _ hs) hs
  have htwo (s : ℝ) (hs : (s,s) ∈ D) : V (V r) (s,s) = 0 := by
    have he := htan (hVr.differentiableOn (by norm_num))
      (fun x hx => (hcentre x hx).2.2) hs
    rw [hwave hs] at he
    simpa [f, (hcentre s hs).1] using he
  have hΩV (s : ℝ) (hs : (s,s) ∈ D) : V Ω (s,s) = 0 := by
    have hpure := (GtMisc.gt22_pureRadius_equations hsol hs).2
    have hv : V r (s,s) = 1 / 2 := (hcentre s hs).2.2
    change V (V r) (s,s) = V (fun p => Real.log (Ω p)) (s,s) * V r (s,s) - _ at hpure
    rw [htwo s hs, (hcentre s hs).1, hv, zero_mul, sub_zero] at hpure
    rw [show V (fun p => Real.log (Ω p)) (s,s) =
        (Ω (s,s))⁻¹ * V Ω (s,s) from GT03.partialV_log (hD _ hs)
          (hΩ.differentiableOn (by norm_num) _ hs) (hsol.2.2.2.2.2.1 _ hs).ne',
      (hcentre s hs).2.1, inv_one, one_mul] at hpure
    linarith only [hpure]
  have hfactor {g : ℝ × ℝ → ℝ} (hg : DifferentiableOn ℝ g D) {p : ℝ × ℝ}
      (hp : p ∈ D) : V (fun q => (Λ / 2) * g q) p = (Λ / 2) * V g p := by
    simp [V, partialV, fderivWithin_const_mul (hD _ hp) (hg _ hp)]
  have hdΩ := hΩ.differentiableOn (by norm_num)
  have hdr := hr.differentiableOn (by norm_num)
  have hdf : EqOn (V f) (fun p => (Λ / 2) * (V Ω p * r p + Ω p * V r p)) D := by
    intro p hp
    rw [show V f p = (Λ / 2) * V (fun q => Ω q * r q) p from hfactor (hdΩ.mul hdr) hp]
    dsimp only [V]
    rw [DoubleNull.partialV_mul (hD _ hp) (hdΩ _ hp) (hdr _ hp)]
  have hUtwo : EqOn (U (V (V r))) (V f) D := by
    intro p hp
    exact (Calc.partialV_partialU_comm hD hcl (hVr.of_le (by norm_num)) hp).symm.trans
      (Calc.partialV_congr hwave hp)
  have hthree (s : ℝ) (hs : (s,s) ∈ D) : V (V (V r)) (s,s) = -Λ / 4 := by
    have he := htan (hVVr.differentiableOn (by norm_num)) htwo hs
    rw [hUtwo hs, hdf hs] at he
    dsimp only [V] at he
    rw [(hcentre s hs).1, (hcentre s hs).2.1, (hcentre s hs).2.2] at he
    linarith only [he]
  have hddf : V (V f) (t,t) = 0 := by
    have hdVΩ : DifferentiableOn ℝ (V Ω) D :=
      (Calc.contDiffOn_partialV hD hΩ).differentiableOn (by norm_num)
    have hdVr := hVr.differentiableOn (by norm_num)
    have he : V (V f) (t,t) = V (fun p => Λ / 2 * (V Ω p * r p + Ω p * V r p)) (t,t) :=
      Calc.partialV_congr hdf ht
    have hf' : DifferentiableOn ℝ (fun p => V Ω p * r p + Ω p * V r p) D :=
      (hdVΩ.mul hdr).add (hdΩ.mul hdVr)
    rw [he, hfactor hf' ht]
    have hadd : V (fun p => V Ω p * r p + Ω p * V r p) (t,t) =
        V (fun p => V Ω p * r p) (t,t) + V (fun p => Ω p * V r p) (t,t) :=
      DoubleNull.partialV_add (hD _ ht) ((hdVΩ.mul hdr) _ ht) ((hdΩ.mul hdVr) _ ht)
    rw [hadd]
    dsimp only [V]
    rw [DoubleNull.partialV_mul (f := partialV D Ω) (g := r) (hD _ ht) (hdVΩ _ ht) (hdr _ ht),
      DoubleNull.partialV_mul (f := Ω) (g := partialV D r) (hD _ ht) (hdΩ _ ht) (hdVr _ ht)]
    have hv : partialV D Ω (t,t) = 0 := hΩV t ht
    have hvv : partialV D (partialV D r) (t,t) = 0 := htwo t ht
    rw [(hcentre t ht).1, hv, hvv]
    ring
  have hUthree : U (V (V (V r))) (t,t) = 0 := by
    exact (Calc.partialV_partialU_comm hD hcl hVVr ht).symm.trans
      ((Calc.partialV_congr hUtwo ht).trans hddf)
  have hfour := htan (hVVVr.differentiableOn (by norm_num)) hthree ht
  rw [hUthree, zero_add] at hfour
  exact ⟨(hcentre t ht).2.2, htwo t ht, hthree t ht, hfour⟩

/-- Restriction to a nondegenerate outgoing interval preserves the pure
outgoing derivatives, including the derivatives at the closed endpoints. -/
theorem bndThmp_outgoing_trace_jet {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {t l b : ℝ} (hI : l < b) (hD : UniqueDiffOn ℝ D)
    (hmap : MapsTo (fun v => (t,v)) (Icc l b) D) (j : ℕ)
    (hf : ContDiffOn ℝ j f D) {v : ℝ} (hv : v ∈ Icc l b) :
    iteratedDerivWithin j (fun z => f (t,z)) (Icc l b) v = (partialV D)^[j] f (t,v) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [iteratedDerivWithin_succ', Function.iterate_succ_apply]
    have hder : EqOn (derivWithin (fun z => f (t,z)) (Icc l b))
        (fun z => partialV D f (t,z)) (Icc l b) := by
      intro z hz
      exact (GammaCe.trace_hasDerivWithinAt hmap
        (hf.differentiableOn (by simp) _ (hmap hz))).derivWithin (uniqueDiffOn_Icc hI z hz)
    rw [iteratedDerivWithin_congr hder hv]
    exact ih (Calc.contDiffOn_partialV hD (by simpa using hf))

end CriticalCollapse.Cond
