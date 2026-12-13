module

public import CriticalCollapse.Proofs.Loc4b.AvgR
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Finset Loc4 Loc4b

/-- Centre jet ξ_i(t)=(∂_ρ^i ξ)(0,t), arXiv v1 L.908.
The first coordinate is ρ, and all derivatives are within the indicated domain. -/
noncomputable def centreJet (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  (partialU D)^[i] f (0,t)

/-- Graph node LOCEX-JET: constant multiplication
commutes with any available finite number of radial derivatives. -/
theorem locexJet_iterU_const_mul {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (c : ℝ) :
    EqOn ((partialU D)^[n] (fun q => c * f q))
      (fun q => c * (partialU D)^[n] f q) D := by
  simpa only [sum_singleton, ← partialU_eq_dirD] using
    (iterate_dirD_sum (e := (1,0)) hD ({0} : Finset ℕ) (fun _ => c) n
      (u := fun _ => f) (fun _ _ => hf))

/-- Graph node LOCEX-JET: l radial derivatives
commute with one temporal derivative at the explicit regularity l+1. -/
theorem locexJet_iterU_partialV_comm {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {f : ℝ × ℝ → ℝ} :
    ∀ l : ℕ, ContDiffOn ℝ (l + 1 : ℕ) f D →
      EqOn ((partialU D)^[l] (partialV D f)) (partialV D ((partialU D)^[l] f)) D := by
  intro l
  induction l with
  | zero => intro _; simp [EqOn]
  | succ l ih =>
    intro hf p hp
    have hUl : ContDiffOn ℝ 2 ((partialU D)^[l] f) D :=
      contDiffOn_iterate_dirD (e := (1,0)) hD l 2
        (by convert hf using 1; congr 1; omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      partialU_congr (ih (hf.of_le (by exact_mod_cast Nat.le_succ _))) hp]
    exact DoubleNull.partialU_partialV_comm hUl hD hp (hcl hp)

/-- Graph node LOCEX-JET: l radial derivatives
commute with two temporal derivatives at the explicit regularity l+2. -/
theorem locexJet_iterU_partialVV_comm {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) (l : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (l + 2 : ℕ) f D) :
    EqOn ((partialU D)^[l] (partialV D (partialV D f)))
      (partialV D (partialV D ((partialU D)^[l] f))) D := by
  have hfV : ContDiffOn ℝ (l + 1 : ℕ) (partialV D f) D :=
    contDiffOn_dirD (e := (0,1)) hD hf
  intro p hp
  rw [locexJet_iterU_partialV_comm hD hcl l hfV hp]
  exact partialV_congr
    (locexJet_iterU_partialV_comm hD hcl l (hf.of_le (by exact_mod_cast (by omega : l+1 ≤ l+2)))) hp

/-- Graph node LOCEX-JET: differentiated radius
wave equation, with no global regularity assumptions and exactly r in C^(l+2), W in C^l.
This is J-r before identifying temporal partials with derivatives of the centre trace. -/
theorem locexJet_radius_field {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) (l : ℕ) {Λ : ℝ} {r W : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (l + 2 : ℕ) r D) (hW : ContDiffOn ℝ l W D)
    (heq : ∀ p ∈ D, partialU D (partialU D r) p =
      partialV D (partialV D r) p + 2 * |Λ| * (r p * W p)) :
    ∀ p ∈ D, (partialU D)^[l+2] r p =
      partialV D (partialV D ((partialU D)^[l] r)) p +
      2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ) *
        ((partialU D)^[i] r p * (partialU D)^[l-i] W p) := by
  have hr0 : ContDiffOn ℝ l r D := hr.of_le (by exact_mod_cast (by omega : l ≤ l+2))
  have hrV : ContDiffOn ℝ (l+1 : ℕ) (partialV D r) D := contDiffOn_dirD (e := (0,1)) hD hr
  have hrVV : ContDiffOn ℝ l (partialV D (partialV D r)) D :=
    contDiffOn_dirD (e := (0,1)) hD hrV
  have hprod := hr0.mul hW
  intro p hp
  have he := iterU_congr l heq hp
  have hscaled : ContDiffOn ℝ l (fun q => 2 * |Λ| * (r q*W q)) D := contDiffOn_const.mul hprod
  have ha := iterate_dirD_add (e := (1,0)) hD l hrVV hscaled hp
  have hc := locexJet_iterU_const_mul hD l hprod (2 * |Λ|) hp
  have hm := iterate_dirD_mul (e := (1,0)) hD l hr0 hW hp
  simp only [← partialU_eq_dirD] at ha hm
  change (partialU D)^[l] (partialU D (partialU D r)) p = _ at he
  dsimp only at hc
  rw [ha, hc, hm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  rw [locexJet_iterU_partialVV_comm hD hcl l hr hp] at he
  simpa only [show l+2 = l+(1+1) by omega, Function.iterate_add_apply,
    Function.iterate_succ_apply, Function.iterate_zero_apply] using he


/-- Graph node LOCEX-JET: temporal differentiation
of a centre trace equals the frozen temporal partial; all differentiability is within D and I. -/
theorem locexJet_trace_derivWithin {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hm : ∀ t ∈ I, ((0 : ℝ),t) ∈ D)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) {t : ℝ} (ht : t ∈ I) :
    derivWithin (fun s => f (0,s)) I t = partialV D f (0,t) := by
  have hl : HasDerivWithinAt (fun s : ℝ => ((0 : ℝ),s)) ((0 : ℝ),1) I t :=
    (hasDerivWithinAt_const t I 0).prodMk (hasDerivWithinAt_id t I)
  have hc := (hf _ (hm t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hl hm
  exact hc.derivWithin (hI t ht)

/-- Graph node LOCEX-JET: two temporal derivatives
of the trace agree with the ambient within-domain temporal second partial. -/
theorem locexJet_trace_second {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hm : ∀ t ∈ I, ((0 : ℝ),t) ∈ D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) {t : ℝ} (ht : t ∈ I) :
    derivWithin (derivWithin (fun s => f (0,s)) I) I t =
      partialV D (partialV D f) (0,t) := by
  have he : EqOn (derivWithin (fun s => f (0,s)) I) (fun s => partialV D f (0,s)) I :=
    fun s hs => locexJet_trace_derivWithin hI hm (hf.differentiableOn (by norm_num)) hs
  rw [derivWithin_congr he (he ht)]
  exact locexJet_trace_derivWithin hI hm
    ((contDiffOn_dirD (e := (0,1)) (n := 1) hD hf).differentiableOn (by norm_num)) ht

/-- Graph node LOCEX-JET, J-r (arXiv v1 L.911):
the exact radius-jet recursion at every finite order. The domain geometry and extension
of the wave equation to the centre are explicit helper inputs. -/
theorem locexJet_radius_recursion {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hI : UniqueDiffOn ℝ I) (hm : ∀ t ∈ I, ((0 : ℝ),t) ∈ D)
    (l : ℕ) {Λ : ℝ} {r W : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (l+2 : ℕ) r D) (hW : ContDiffOn ℝ l W D)
    (heq : ∀ p ∈ D, partialU D (partialU D r) p =
      partialV D (partialV D r) p + 2 * |Λ| * (r p*W p)) :
    ∀ t ∈ I, centreJet D r (l+2) t =
      derivWithin (derivWithin (centreJet D r l) I) I t +
      2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*
        (centreJet D r i t * centreJet D W (l-i) t) := by
  intro t ht
  have hrl : ContDiffOn ℝ 2 ((partialU D)^[l] r) D :=
    contDiffOn_iterate_dirD (e := (1,0)) hD l 2
      (by convert hr using 1; congr 1; omega)
  unfold centreJet
  rw [locexJet_trace_second hD hI hm hrl ht]
  exact locexJet_radius_field hD hcl l hr hW heq (0,t) (hm t ht)

end CriticalCollapse.LocexLean
