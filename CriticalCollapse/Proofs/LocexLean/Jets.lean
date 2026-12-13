module

public import CriticalCollapse.Proofs.LocexLean.JetCalculus

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Filter Topology Finset Loc4 Loc4b

/-- Graph node LOCEX-JET: every interior point of
the closed centre triangle is off the centre. -/
theorem locexJet_interior_rho_pos {a δ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ interior (deltaJ a δ)) : 0 < p.1 := by
  have hn := mem_interior_iff_mem_nhds.mp hp
  have hr : Icc (0 : ℝ) (δ/2) ∈ 𝓝 p.1 :=
    Filter.mem_of_superset
      ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hn)
      (fun r hr => ⟨hr.1,hr.2.1⟩)
  exact (Icc_mem_nhds_iff.mp hr).1

/-- Graph node LOCEX-JET: a continuous polynomial
wave identity initially imposed off Γ holds on the whole closed triangle by continuity. -/
theorem locexJet_extend_equation {a δ : ℝ} (hδ : 0 < δ) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (deltaJ a δ)) (hg : ContinuousOn g (deltaJ a δ))
    (he : ∀ p ∈ deltaJ a δ, 0 < p.1 → f p = g p) : EqOn f g (deltaJ a δ) := by
  have hi : EqOn f g (interior (deltaJ a δ)) :=
    fun p hp => he p (interior_subset hp) (locexJet_interior_rho_pos hp)
  exact hi.of_subset_closure hf hg interior_subset (subset_closure_interior_deltaJ a hδ)

/-- Graph node LOCEX-JET, J-r (arXiv v1 L.911):
on the original closed centre triangle, the radius recursion holds for every l,
assuming exactly r in C^(l+2), W in C^l and the radius wave equation off Γ.
Both endpoint derivatives are within the closed centre interval. -/
theorem locexJet_radius {a δ Λ : ℝ} (hδ : 0 < δ) (l : ℕ) {r W : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (l+2 : ℕ) r (deltaJ a δ))
    (hW : ContDiffOn ℝ l W (deltaJ a δ))
    (heq : ∀ p ∈ deltaJ a δ, 0 < p.1 →
      partialU (deltaJ a δ) (partialU (deltaJ a δ) r) p -
      partialV (deltaJ a δ) (partialV (deltaJ a δ) r) p = 2 * |Λ| * W p * r p) :
    ∀ t ∈ Icc a (a+δ), centreJet (deltaJ a δ) r (l+2) t =
      derivWithin (derivWithin (centreJet (deltaJ a δ) r l) (Icc a (a+δ))) (Icc a (a+δ)) t +
      2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ) *
        (centreJet (deltaJ a δ) r i t * centreJet (deltaJ a δ) W (l-i) t) := by
  have hD := uniqueDiffOn_deltaJ a hδ
  have hrU : ContDiffOn ℝ (l+1 : ℕ) (partialU (deltaJ a δ) r) (deltaJ a δ) :=
    contDiffOn_dirD (e := (1,0)) hD hr
  have hrUU : ContDiffOn ℝ l (partialU (deltaJ a δ) (partialU (deltaJ a δ) r)) (deltaJ a δ) :=
    contDiffOn_dirD (e := (1,0)) hD hrU
  have hrV : ContDiffOn ℝ (l+1 : ℕ) (partialV (deltaJ a δ) r) (deltaJ a δ) :=
    contDiffOn_dirD (e := (0,1)) hD hr
  have hrVV : ContDiffOn ℝ l (partialV (deltaJ a δ) (partialV (deltaJ a δ) r)) (deltaJ a δ) :=
    contDiffOn_dirD (e := (0,1)) hD hrV
  have hr0 : ContDiffOn ℝ l r (deltaJ a δ) := hr.of_le (by exact_mod_cast (by omega : l ≤ l+2))
  have hright : ContDiffOn ℝ l (fun p =>
      partialV (deltaJ a δ) (partialV (deltaJ a δ) r) p + 2 * |Λ| * (r p * W p))
      (deltaJ a δ) := hrVV.add (contDiffOn_const.mul (hr0.mul hW))
  have he := locexJet_extend_equation hδ hrUU.continuousOn hright.continuousOn
    (fun p hp hρ => by linear_combination heq p hp hρ)
  exact locexJet_radius_recursion hD (subset_closure_interior_deltaJ a hδ)
    (uniqueDiffOn_Icc (by linarith))
    (fun t ht => ⟨le_rfl, by linarith, by simpa using ht.1, by simpa using ht.2⟩)
    l hr hW he

/-- Graph node LOCEX-JET: two derivatives of a
constant centre trace vanish, with no differentiability assumption outside the centre interval. -/
theorem locexJet_second_of_constant {I : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t ∈ I, f t = c) {t : ℝ} (ht : t ∈ I) :
    derivWithin (derivWithin f I) I t = 0 := by
  have hfirst : EqOn (derivWithin f I) (fun _ => 0) I := by
    intro s hs
    rw [derivWithin_congr hf (hf s hs)]
    simp
  rw [derivWithin_congr hfirst (hfirst ht)]
  simp

/-- Graph node LOCEX-JET (arXiv v1 L.910–911):
the radius data imply r₂=0 at every point of the closed centre interval. -/
theorem locexJet_radius_two {a δ Λ : ℝ} (hδ : 0 < δ) {r W : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (deltaJ a δ)) (hW : ContinuousOn W (deltaJ a δ))
    (heq : ∀ p ∈ deltaJ a δ, 0 < p.1 →
      partialU (deltaJ a δ) (partialU (deltaJ a δ) r) p -
      partialV (deltaJ a δ) (partialV (deltaJ a δ) r) p = 2 * |Λ| * W p * r p)
    (hz : ∀ t ∈ Icc a (a+δ), r (0,t) = 0) :
    ∀ t ∈ Icc a (a+δ), centreJet (deltaJ a δ) r 2 t = 0 := by
  intro t ht
  have he := locexJet_radius hδ 0 hr (contDiffOn_zero.mpr hW) heq t ht
  have hz' : ∀ t ∈ Icc a (a+δ), centreJet (deltaJ a δ) r 0 t = 0 := hz
  rw [locexJet_second_of_constant hz' ht] at he
  simpa [centreJet, hz t ht] using he

end CriticalCollapse.LocexLean
