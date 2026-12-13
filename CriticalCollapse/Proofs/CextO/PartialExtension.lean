module

public import CriticalCollapse.Proofs.CextO.Removable

@[expose] public section

namespace CriticalCollapse.CextO

open Set Filter Topology DoubleNull

/-- The linear derivative reconstructed from its two coordinate partials,
used in the extension argument CT L752. -/
noncomputable def derivativeFromPartials (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): a within-domain
Frechet derivative is reconstructed by its frozen null partials. -/
theorem derivativeFromPartials_eq {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    derivativeFromPartials (partialU D f p) (partialV D f p) = fderivWithin ℝ f D p := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have he := congrArg (fderivWithin ℝ f D p) hv
  simp only [map_add, map_smul, smul_eq_mul] at he
  simpa [derivativeFromPartials, partialU, partialV, mul_comm] using he.symm

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): bounded scalar partials
bound the norm of the full derivative, with an absolute coordinate constant. -/
theorem norm_derivativeFromPartials_le {a b M : ℝ} (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) : ‖derivativeFromPartials a b‖ ≤ 2 * M := by
  apply (derivativeFromPartials a b).opNorm_le_bound (by positivity)
  intro v
  have h1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
  change |a * v.1 + b * v.2| ≤ 2 * M * ‖v‖
  calc |a * v.1 + b * v.2| ≤ |a| * |v.1| + |b| * |v.2| := by
        simpa only [abs_mul] using abs_add_le (a * v.1) (b * v.2)
    _ ≤ M * ‖v‖ + M * ‖v‖ := by gcongr
    _ = 2 * M * ‖v‖ := by ring

/-- All ordered partial derivatives at one specified order are uniformly continuous,
recursively expressed using the two frozen within-domain partials. This is an internal
carrier for the uniform-continuity step in CT L752, before commuting mixed partials. -/
def UniformPartialTree : ℕ → Set (ℝ × ℝ) → (ℝ × ℝ → ℝ) → Prop
  | 0, D, f => UniformContinuousOn f D
  | n + 1, D, f => UniformPartialTree n D (partialU D f) ∧
      UniformPartialTree n D (partialV D f)

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): extended coordinate
partials of class C^n make a continuous field extension C^(n+1) on the closed carrier. -/
theorem contDiffOn_extension_of_partials
    {T : Set (ℝ × ℝ)} {o : ℝ × ℝ}
    (hconv : Convex ℝ T) (hcl : closure (interior T) = T)
    (hoI : o ∉ interior T) (hUT : UniqueDiffOn ℝ T)
    {n : ℕ} {f g gU gV : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (T \ {o}))
    (heg : EqOn g f (T \ {o})) (hcg : ContinuousOn g T)
    (hU : ContDiffOn ℝ n gU T) (hV : ContDiffOn ℝ n gV T)
    (heU : EqOn gU (partialU (T \ {o}) f) (T \ {o}))
    (heV : EqOn gV (partialV (T \ {o}) f) (T \ {o})) :
    ContDiffOn ℝ (n + 1 : ℕ) g T := by
  let G := fun p => derivativeFromPartials (gU p) (gV p)
  have hCG : ContDiffOn ℝ n G T :=
    (hU.smul contDiffOn_const).add (hV.smul contDiffOn_const)
  have hID : interior T ⊆ T \ {o} := fun p hp =>
    ⟨interior_subset hp, fun he => hoI (he ▸ hp)⟩
  have hdD : ∀ p ∈ T \ {o}, HasFDerivWithinAt g (G p) T p := by
    intro p hp
    have h := (hf.differentiableOn (by simp) p hp).hasFDerivWithinAt
    have hG : G p = fderivWithin ℝ f (T \ {o}) p := by
      dsimp [G]
      rw [heU hp, heV hp, derivativeFromPartials_eq]
    rw [← hG] at h
    apply (h.congr heg (heg hp)).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hp.2))
  have hdT : ∀ p ∈ T, HasFDerivWithinAt g (G p) T p := by
    intro p hp
    by_cases hpo : p = o
    · subst p
      have hdiff : DifferentiableOn ℝ g (interior T) := fun q hq =>
        ((hdD q (hID hq)).mono interior_subset).differentiableWithinAt
      have hlim : Tendsto (fderiv ℝ g) (𝓝[interior T] o) (𝓝 (G o)) := by
        apply ((hCG.continuousOn o hp).mono interior_subset).tendsto.congr'
        filter_upwards [self_mem_nhdsWithin] with q hq
        exact ((hdD q (hID hq)).hasFDerivAt (mem_interior_iff_mem_nhds.mp hq)).fderiv.symm
      have h := hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff hconv.interior isOpen_interior
        (fun q hq => (hcg q (hcl ▸ hq)).mono interior_subset) hlim
      rwa [hcl] at h
    · exact hdD p ⟨hp, hpo⟩
  have horder : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by simp
  rw [horder, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hUT]
  exact ⟨by simp, G, hCG, hdT⟩

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): uniform continuity of
the highest ordered scalar partials yields a classical C^n extension at the missing
boundary point, on a compact convex carrier. This is the component version of the
Frechet-jet extension lemma, matching PERS's tracked partials. -/
theorem exists_contDiffOn_extension_of_partialTree
    {T : Set (ℝ × ℝ)} {o : ℝ × ℝ}
    (hcpt : IsCompact T) (hconv : Convex ℝ T) (hconvD : Convex ℝ (T \ {o}))
    (hcl : closure (interior T) = T) (hoT : o ∈ T) (hoI : o ∉ interior T)
    (hUD : UniqueDiffOn ℝ (T \ {o})) (hUT : UniqueDiffOn ℝ T)
    (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f (T \ {o}))
    (hu : UniformPartialTree n (T \ {o}) f) :
    ∃ g : ℝ × ℝ → ℝ, EqOn g f (T \ {o}) ∧ ContDiffOn ℝ n g T := by
  have hID : interior T ⊆ T \ {o} := fun p hp =>
    ⟨interior_subset hp, fun he => hoI (he ▸ hp)⟩
  have hoD : o ∈ closure (T \ {o}) := by
    rw [← hcl] at hoT
    exact closure_mono hID hoT
  induction n generalizing f with
  | zero =>
    obtain ⟨g, he, hc⟩ := exists_continuousOn_fill_point hoD hu
    exact ⟨g, he, contDiffOn_zero.mpr hc⟩
  | succ n ih =>
    obtain ⟨gU, heU, hU⟩ := ih (contDiffOn_partialU (n := n) hf hUD) hu.1
    obtain ⟨gV, heV, hV⟩ := ih (contDiffOn_partialV (n := n) hf hUD) hu.2
    obtain ⟨BU, hBU⟩ := hcpt.exists_bound_of_continuousOn hU.continuousOn
    obtain ⟨BV, hBV⟩ := hcpt.exists_bound_of_continuousOn hV.continuousOn
    let M := max (max BU BV) 0
    have hM : 0 ≤ M := le_max_right _ _
    have hb : ∀ p ∈ T \ {o}, ‖fderivWithin ℝ f (T \ {o}) p‖ ≤ 2 * M := by
      intro p hp
      rw [← derivativeFromPartials_eq]
      apply norm_derivativeFromPartials_le hM
      · rw [← heU hp, ← Real.norm_eq_abs]
        exact (hBU p hp.1).trans ((le_max_left _ _).trans (le_max_left _ _))
      · rw [← heV hp, ← Real.norm_eq_abs]
        exact (hBV p hp.1).trans ((le_max_right _ _).trans (le_max_left _ _))
    let C : NNReal := ⟨2 * M, by positivity⟩
    have huc : UniformContinuousOn f (T \ {o}) :=
      (hconvD.lipschitzOnWith_of_nnnorm_fderivWithin_le (C := C) (hf.differentiableOn (by simp))
        (fun p hp => by exact hb p hp)).uniformContinuousOn
    obtain ⟨g, heg, hcg⟩ := exists_continuousOn_fill_point hoD huc
    exact ⟨g, heg, contDiffOn_extension_of_partials hconv hcl hoI hUT hf heg hcg hU hV heU heV⟩

end CriticalCollapse.CextO
