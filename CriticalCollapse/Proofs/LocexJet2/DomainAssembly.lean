module

public import CriticalCollapse.Proofs.LocexJet2.DomainScalar
public import CriticalCollapse.Proofs.LocexJet2.DomainLapse

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset Loc4 Loc4b LocexLean
open scoped ContDiff

/-- Minimal equation/data carrier for LOCEX-JET on a local half-domain,
. Regularity is supplied separately for each jet order. -/
structure CentreJetEquations (D : Set (ℝ × ℝ)) (I : Set ℝ) (Λ : ℝ) (r W φ : ℝ × ℝ → ℝ) (F : ℝ → ℝ) : Prop where
  lapse_positive : ∀ q ∈ D, 0 < W q
  radius_wave : ∀ p ∈ D, 0 < p.1 →
    partialU D (partialU D r) p -
    partialV D (partialV D r) p = 2 * |Λ| * W p * r p
  scalar_wave : ∀ p ∈ D, 0 < p.1 →
    r p*(partialU D (partialU D φ) p -
      partialV D (partialV D φ) p) +
    partialU D r p*partialU D φ p =
    partialV D r p*partialV D φ p
  lapse_wave : ∀ p ∈ D, 0 < p.1 →
    partialU D (partialU D (fun q => Real.log (W q))) p -
    partialV D (partialV D (fun q => Real.log (W q))) p =
    partialV D φ p^2-partialU D φ p^2+2 * |Λ| * W p
  centre_data : ∀ t ∈ I, r (0,t) = 0 ∧ partialU D r (0,t) = 1 ∧
    W (0,t) = 1 ∧ partialU D W (0,t) = 0 ∧ φ (0,t) = F t ∧
    partialU D φ (0,t) = 0

/-- Radius recurrence J-r, arXiv v1 L.911. -/
def RadiusJetRecursion (D : Set (ℝ × ℝ)) (I : Set ℝ) (Λ : ℝ) (r W : ℝ × ℝ → ℝ) (l : ℕ) : Prop :=
  ∀ t ∈ I, centreJet D r (l+2) t =
    derivWithin (derivWithin (centreJet D r l) I) I t +
    2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*(centreJet D r i t*centreJet D W (l-i) t)

/-- Paper scalar recurrence J-φ, arXiv v1 L.910,
with r₂ removed using J-r at zero. The source indicator is the empty range when l=0. -/
def ScalarJetRecursion (D : Set (ℝ × ℝ)) (I : Set ℝ) (r φ : ℝ × ℝ → ℝ) (l : ℕ) : Prop :=
  ∀ t ∈ I, (l+2 : ℝ)*centreJet D φ (l+2) t =
    (l+1 : ℝ)*derivWithin (derivWithin (centreJet D φ l) I) I t -
    ∑ i ∈ range l, ((l+1).choose i : ℝ)*
      (centreJet D r (l+1-i) t*(centreJet D φ (i+2) t -
        derivWithin (derivWithin (centreJet D φ i) I) I t) +
      centreJet D r (l+2-i) t*centreJet D φ (i+1) t -
      derivWithin (centreJet D r (l+1-i)) I t*derivWithin (centreJet D φ i) I t)

/-- Trace form of J-W, arXiv v1 L.912–914.
Every temporal derivative is an actual within-interval derivative of a centre trace.
The multinomial product sums use the exactly expanded iterated-binomial jetProduct. -/
def LapseJetTraceRecursion (D : Set (ℝ × ℝ)) (I : Set ℝ) (Λ : ℝ) (W φ : ℝ × ℝ → ℝ) (l : ℕ) : Prop :=
  ∀ t ∈ I, centreJet D W (l+2) t =
    -(∑ i ∈ range l, (l.choose i : ℝ)*(centreJet D W (l-i) t*centreJet D W (i+2) t)) +
    (∑ i ∈ range (l+1), (l.choose i : ℝ)*
      (centreJet D W (l-i) t*derivWithin (derivWithin (centreJet D W i) I) I t +
      centreJet D W (l-i+1) t*centreJet D W (i+1) t -
      derivWithin (centreJet D W (l-i)) I t*derivWithin (centreJet D W i) I t)) +
    jetProduct (jetProduct (fun i => centreJet D W i t) (fun i => centreJet D W i t))
      (jetProduct (fun i => derivWithin (centreJet D φ i) I t)
        (fun i => derivWithin (centreJet D φ i) I t)) l -
    jetProduct (jetProduct (fun i => centreJet D W i t) (fun i => centreJet D W i t))
      (jetProduct (fun i => centreJet D φ (i+1) t) (fun i => centreJet D φ (i+1) t)) l +
    2 * |Λ| * jetProduct (jetProduct (fun i => centreJet D W i t) (fun i => centreJet D W i t))
      (fun i => centreJet D W i t) l

/-- Graph node LOCEX-JET, J-W (arXiv v1 L.912–914): full lapse trace recursion at exactly W C^(l+2), φ C^(l+1),
with all off-centre extension and temporal trace identifications proved. -/
theorem locexJet_lapse_domain_of_equations {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hd : JetDomain D I) {Λ : ℝ}
    {W φ : ℝ × ℝ → ℝ}
    (hpos : ∀ p ∈ D, 0 < W p)
    (heq : ∀ p ∈ D, 0 < p.1 →
      partialU D (partialU D (fun q => Real.log (W q))) p -
        partialV D (partialV D (fun q => Real.log (W q))) p =
      partialV D φ p^2-partialU D φ p^2+2 * |Λ| * W p)
    (hc : ∀ t ∈ I, W (0,t) = 1)
    (l : ℕ) (hW : ContDiffOn ℝ (l+2 : ℕ) W D)
    (hφ : ContDiffOn ℝ (l+1 : ℕ) φ D) :
    LapseJetTraceRecursion D I Λ W φ l := by
  intro t ht
  have hD := hd.unique_diff
  have hI := hd.unique_interval
  have hm := hd.centre_mem
  have hpoly := locexJet_lapse_polynomial_domain hd
    (hW.of_le (by exact_mod_cast (by omega : 2 ≤ l+2)))
    (hφ.of_le (by exact_mod_cast (by omega : 1 ≤ l+1))) hpos heq
  have hf := locexJet_lapse_field hD hd.dense_interior l hW hφ hpoly
    (hm t ht) (hc t ht)
  have htime : ∀ i ≤ l, radialSequence D (partialV D φ) (0,t) i =
      derivWithin (centreJet D φ i) I t := by
    intro i hi
    unfold radialSequence
    rw [locexJet_iterU_partialV_comm hD hd.dense_interior i
      (hφ.of_le (by exact_mod_cast (by omega : i+1 ≤ l+1))) (hm t ht)]
    exact (locexJet_trace_first hD hI hm i
      (hφ.of_le (by exact_mod_cast (by omega : i+1 ≤ l+1))) ht).symm
  have hradial : ∀ i : ℕ, radialSequence D (partialU D φ) (0,t) i = centreJet D φ (i+1) t := by
    intro i
    unfold radialSequence centreJet
    rw [Function.iterate_succ_apply]
  have hquadT : jetProduct
      (jetProduct (radialSequence D W (0,t)) (radialSequence D W (0,t)))
      (jetProduct (radialSequence D (partialV D φ) (0,t)) (radialSequence D (partialV D φ) (0,t))) l =
      jetProduct (jetProduct (radialSequence D W (0,t)) (radialSequence D W (0,t)))
      (jetProduct (fun i => derivWithin (centreJet D φ i) I t)
        (fun i => derivWithin (centreJet D φ i) I t)) l := by
    apply locexJet_product_congr (fun _ _ => rfl)
    intro k hk
    exact locexJet_product_congr (fun i hi => htime i (hi.trans hk)) (fun i hi => htime i (hi.trans hk))
  have hquadR : jetProduct
      (jetProduct (radialSequence D W (0,t)) (radialSequence D W (0,t)))
      (jetProduct (radialSequence D (partialU D φ) (0,t)) (radialSequence D (partialU D φ) (0,t))) l =
      jetProduct (jetProduct (radialSequence D W (0,t)) (radialSequence D W (0,t)))
      (jetProduct (fun i => centreJet D φ (i+1) t) (fun i => centreJet D φ (i+1) t)) l := by
    apply locexJet_product_congr (fun _ _ => rfl)
    intro k hk
    exact locexJet_product_congr (fun i _ => hradial i) (fun i _ => hradial i)
  have hWt : ∀ i ≤ l, partialV D ((partialU D)^[i] W) (0,t) = derivWithin (centreJet D W i) I t := by
    intro i hi
    exact (locexJet_trace_first hD hI hm i
      (hW.of_le (by exact_mod_cast (by omega : i+1 ≤ l+2))) ht).symm
  have hWtt : ∀ i ≤ l, partialV D (partialV D ((partialU D)^[i] W)) (0,t) =
      derivWithin (derivWithin (centreJet D W i) I) I t := by
    intro i hi
    exact (locexJet_trace_second hD hI hm
      (contDiffOn_iterate_dirD (e := (1,0)) hD i 2
        (hW.of_le (by exact_mod_cast (by omega : 2+i ≤ l+2)))) ht).symm
  have hsum : (∑ i ∈ range (l+1), (l.choose i : ℝ)*
      ((partialU D)^[l-i] W (0,t)*partialV D (partialV D ((partialU D)^[i] W)) (0,t) +
      (partialU D)^[l-i+1] W (0,t)*(partialU D)^[i+1] W (0,t) -
      partialV D ((partialU D)^[l-i] W) (0,t)*partialV D ((partialU D)^[i] W) (0,t))) =
      ∑ i ∈ range (l+1), (l.choose i : ℝ)*
      (centreJet D W (l-i) t*derivWithin (derivWithin (centreJet D W i) I) I t +
      centreJet D W (l-i+1) t*centreJet D W (i+1) t -
      derivWithin (centreJet D W (l-i)) I t*derivWithin (centreJet D W i) I t) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [hWtt i (by omega),hWt (l-i) (by omega),hWt i (by omega)]
    rfl
  rw [hquadT,hquadR,hsum] at hf
  exact hf

/-- Graph node LOCEX-JET: the complete equation
carrier supplies the independently scoped finite-regularity lapse recursion. -/
theorem locexJet_lapse_domain {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hd : JetDomain D I) {Λ : ℝ}
    {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : CentreJetEquations D I Λ r W φ F)
    (l : ℕ) (hW : ContDiffOn ℝ (l+2 : ℕ) W D)
    (hφ : ContDiffOn ℝ (l+1 : ℕ) φ D) :
    LapseJetTraceRecursion D I Λ W φ l :=
  locexJet_lapse_domain_of_equations hd h.lapse_positive h.lapse_wave
    (fun t ht => (h.centre_data t ht).2.2.1) l hW hφ

/-- Graph node LOCEX-JET, J-r: radius
recursion on an arbitrary regular local half-domain, at the contract regularities. -/
theorem locexJet_radius_equations {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hd : JetDomain D I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations D I Λ r W φ F) (l : ℕ)
    (hr : ContDiffOn ℝ (l+2 : ℕ) r D) (hW : ContDiffOn ℝ l W D) :
    RadiusJetRecursion D I Λ r W l :=
  locexJet_radius_domain hd l hr hW h.radius_wave

/-- Graph node LOCEX-JET: r₂ vanishes on any
regular local half-domain, with exactly the J-r zero-order hypotheses. -/
theorem locexJet_radius_two_domain {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hd : JetDomain D I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations D I Λ r W φ F)
    (hr : ContDiffOn ℝ 2 r D) (hW : ContinuousOn W D) :
    ∀ t ∈ I, centreJet D r 2 t = 0 := by
  intro t ht
  have he := locexJet_radius_equations hd h 0 hr (contDiffOn_zero.mpr hW) t ht
  have hz : ∀ s ∈ I, centreJet D r 0 s = 0 := fun s hs => (h.centre_data s hs).1
  rw [locexJet_second_of_constant hz ht] at he
  simpa [centreJet, (h.centre_data t ht).1] using he

/-- Graph node LOCEX-JET, J-φ: the
paper scalar formula follows after proving r₂=0 using J-r at zero. -/
theorem locexJet_scalar_equations {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hd : JetDomain D I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations D I Λ r W φ F) (l : ℕ)
    (hr : ContDiffOn ℝ (l+2 : ℕ) r D) (hφ : ContDiffOn ℝ (l+3 : ℕ) φ D)
    (hW : ContinuousOn W D) : ScalarJetRecursion D I r φ l := by
  have he := locexJet_scalar_domain hd l hr hφ h.scalar_wave
    (fun t ht => ⟨(h.centre_data t ht).1,(h.centre_data t ht).2.1⟩)
  have htwo := locexJet_radius_two_domain hd h
    (hr.of_le (by exact_mod_cast (by omega : 2 ≤ l+2))) hW
  intro t ht
  have he' := he t ht
  rw [htwo t ht] at he'
  simpa only [mul_zero,zero_mul,sub_zero] using he'

/-- Graph node LOCEX-JET: every smooth solution
on a regular local half-domain satisfies all three trace recursions at every order. -/
theorem locexJet_smooth_domain {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hd : JetDomain D I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations D I Λ r W φ F)
    (hr : ContDiffOn ℝ ∞ r D) (hW : ContDiffOn ℝ ∞ W D)
    (hφ : ContDiffOn ℝ ∞ φ D) (l : ℕ) :
    RadiusJetRecursion D I Λ r W l ∧ LapseJetTraceRecursion D I Λ W φ l ∧
      ScalarJetRecursion D I r φ l := by
  exact ⟨locexJet_radius_equations hd h l (hr.of_le (by simp)) (hW.of_le (by simp)),
    locexJet_lapse_domain hd h l (hW.of_le (by simp)) (hφ.of_le (by simp)),
    locexJet_scalar_equations hd h l (hr.of_le (by simp)) (hφ.of_le (by simp)) hW.continuousOn⟩

end CriticalCollapse.LocexJet2
