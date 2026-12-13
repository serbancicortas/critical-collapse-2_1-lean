module

public import CriticalCollapse.Proofs.B0ChainA.H1Initial

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 B0x287 Elem

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.284): integrating
the actual REG41 within-domain u derivative gives the profile and its exact
exponential threshold from a uniform initial error. The coefficient is fixed
before uIn; no abstract trace function or trace derivative is an input. -/
theorem h1_cone_profile (n : ℕ) (hn : 4 ≤ n) (Λ C C0 : ℝ)
    (hC : 0 < C) (hC0 : 0 < C0) :
    ∃ Cφ > 0, ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ 1 →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
      IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ u ∈ Ico uIn 0,
        |partialU D φ (u,0)-b0c n/(|u|)| ≤ C*|u|^(1-b0alpha n)) →
      |φ (uIn,0)+b0c n*Real.log (-uIn)| ≤ C0 →
      ∀ u ∈ Ico uIn 0,
        |φ (u,0)+b0c n*Real.log (-u)| ≤ Cφ ∧
        (|uIn| ≤ Real.exp (-2*Cφ/b0c n) →
          b0c n/2*|Real.log (-u)| ≤ |φ (u,0)| ∧
          |φ (u,0)| ≤ 3*b0c n/2*|Real.log (-u)|) := by
  let Cφ := C0+C/(2-b0alpha n)
  have hβ := (b0Par_two_sub_alpha n hn).2.1
  have hCφ : 0 < Cφ := by dsimp only [Cφ]; positivity
  refine ⟨Cφ,hCφ,?_⟩
  intro uIn huIn hU Ω r φ
  dsimp only
  intro hs hdu hinit
  let I := Ico uIn 0
  let D := toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn
  have hm : MapsTo (fun u => (u,(0 : ℝ))) I D := fun _ hu => Or.inr ⟨hu.1,hu.2,rfl⟩
  have htrace : ContinuousOn (fun u => φ (u,0)) I :=
    hs.2.2.2.2.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hm
  have hd : ∀ u ∈ Ioo uIn 0,
      HasDerivAt (fun t => φ (t,0)) (partialU D φ (u,0)) u := by
    intro u hu
    have hp := hm ⟨hu.1.le,hu.2⟩
    have hdf := (hs.2.2.2.2.1.differentiableOn (by norm_num) (u,0) hp).hasFDerivWithinAt
    have hh := hdf.comp_hasDerivWithinAt u
      ((hasDerivWithinAt_id u I).prodMk (hasDerivWithinAt_const u I (0 : ℝ))) hm
    have hh' : HasDerivWithinAt (fun t => φ (t,0)) (partialU D φ (u,0)) I u := by
      simpa only [Function.comp_def,id_eq,partialU] using hh
    exact hh'.hasDerivAt (Ico_mem_nhds hu.1 hu.2)
  have hlog := h1_logError hβ hC.le huIn hU htrace hd
    (fun u hu => hdu u ⟨hu.1.le,hu.2⟩) hinit
  intro u hu
  refine ⟨hlog u hu,?_⟩
  intro hsmall
  exact h1_threshold (b0Par_c_pos n hn) hCφ.le huIn hsmall hlog u hu

end CriticalCollapse.B0ChainA
