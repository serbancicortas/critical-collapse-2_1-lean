module

public import CriticalCollapse.Proofs.LocexLean.JetLapseTrace
public import CriticalCollapse.Proofs.LocexLean.JetMultinomial

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset Loc4 Loc4b LocexLean

/-- Local domain geometry used in: a regular half-domain
with its centre interval. These are helper inputs, proved for local half strips below. -/
structure JetDomain (D : Set (ℝ × ℝ)) (I : Set ℝ) : Prop where
  unique_diff : UniqueDiffOn ℝ D
  dense_interior : D ⊆ closure (interior D)
  interior_positive : ∀ p ∈ interior D, 0 < p.1
  unique_interval : UniqueDiffOn ℝ I
  centre_mem : ∀ t ∈ I, ((0 : ℝ), t) ∈ D

/-- Graph node LOCEX-JET: a continuous identity
off the centre extends to every point of a regular local half-domain. -/
theorem locexJet_extend_domain {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hd : JetDomain D I) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (he : ∀ p ∈ D, 0 < p.1 → f p = g p) : EqOn f g D := by
  have hi : EqOn f g (interior D) :=
    fun p hp => he p (interior_subset hp) (hd.interior_positive p hp)
  exact hi.of_subset_closure hf hg interior_subset hd.dense_interior

/-- Graph node LOCEX-JET, J-r (arXiv v1 L.911):
on a regular local half-domain, the radius recursion holds for every l,
assuming exactly r in C^(l+2), W in C^l and the radius wave equation off Γ.
Temporal derivatives are within the centre interval. -/
theorem locexJet_radius_domain {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hd : JetDomain D I) {Λ : ℝ} (l : ℕ) {r W : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (l+2 : ℕ) r D)
    (hW : ContDiffOn ℝ l W D)
    (heq : ∀ p ∈ D, 0 < p.1 →
      partialU D (partialU D r) p -
      partialV D (partialV D r) p = 2 * |Λ| * W p * r p) :
    ∀ t ∈ I, centreJet D r (l+2) t =
      derivWithin (derivWithin (centreJet D r l) I) I t +
      2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ) *
        (centreJet D r i t * centreJet D W (l-i) t) := by
  have hD := hd.unique_diff
  have hrU : ContDiffOn ℝ (l+1 : ℕ) (partialU D r) D :=
    contDiffOn_dirD (e := (1,0)) hD hr
  have hrUU : ContDiffOn ℝ l (partialU D (partialU D r)) D :=
    contDiffOn_dirD (e := (1,0)) hD hrU
  have hrV : ContDiffOn ℝ (l+1 : ℕ) (partialV D r) D :=
    contDiffOn_dirD (e := (0,1)) hD hr
  have hrVV : ContDiffOn ℝ l (partialV D (partialV D r)) D :=
    contDiffOn_dirD (e := (0,1)) hD hrV
  have hr0 : ContDiffOn ℝ l r D := hr.of_le (by exact_mod_cast (by omega : l ≤ l+2))
  have hright : ContDiffOn ℝ l (fun p =>
      partialV D (partialV D r) p + 2 * |Λ| * (r p * W p))
      D := hrVV.add (contDiffOn_const.mul (hr0.mul hW))
  have he := locexJet_extend_domain hd hrUU.continuousOn hright.continuousOn
    (fun p hp hρ => by linear_combination heq p hp hρ)
  exact locexJet_radius_recursion hD hd.dense_interior hd.unique_interval hd.centre_mem
    l hr hW he

end CriticalCollapse.LocexJet2
