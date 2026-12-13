module

public import CriticalCollapse.Proofs.LocexLean.JetAssembly

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Finset Loc4 Loc4b

/-- Graph node LOCEX-JET: a first temporal
centre-jet derivative agrees with its ambient within-domain temporal partial. -/
theorem locexJet_trace_first {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hm : ∀ t ∈ I, ((0 : ℝ),t) ∈ D) (i : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (i+1 : ℕ) f D) {t : ℝ} (ht : t ∈ I) :
    derivWithin (centreJet D f i) I t = partialV D ((partialU D)^[i] f) (0,t) := by
  exact locexJet_trace_derivWithin hI hm
    ((contDiffOn_iterate_dirD (e := (1,0)) hD i 1
      (by convert hf using 1; congr 1; omega)).differentiableOn (by norm_num)) ht

/-- Trace form of J-W, arXiv v1 L.912–914.
Every temporal derivative is an actual within-interval derivative of a centre trace.
The multinomial product sums use the exactly expanded iterated-binomial jetProduct. -/
def LapseJetTraceRecursion (a δ Λ : ℝ) (W φ : ℝ × ℝ → ℝ) (l : ℕ) : Prop :=
  let D := deltaJ a δ; let I := Icc a (a+δ)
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
theorem locexJet_lapse_trace {a δ Λ : ℝ} (hδ : 0 < δ)
    {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (h : CentreJetEquations a δ Λ r W φ F)
    (l : ℕ) (hW : ContDiffOn ℝ (l+2 : ℕ) W (deltaJ a δ))
    (hφ : ContDiffOn ℝ (l+1 : ℕ) φ (deltaJ a δ)) :
    LapseJetTraceRecursion a δ Λ W φ l := by
  intro t ht
  let D := deltaJ a δ
  let I := Icc a (a+δ)
  have hD := uniqueDiffOn_deltaJ a hδ
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hm : ∀ t ∈ I, ((0 : ℝ),t) ∈ D :=
    fun t ht => ⟨le_rfl,by linarith,by simpa using ht.1,by simpa using ht.2⟩
  have hf := locexJet_lapse_fromEquations hδ h l hW hφ t ht
  have htime : ∀ i ≤ l, radialSequence D (partialV D φ) (0,t) i =
      derivWithin (centreJet D φ i) I t := by
    intro i hi
    unfold radialSequence
    rw [locexJet_iterU_partialV_comm hD (subset_closure_interior_deltaJ a hδ) i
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
  dsimp only [D,I] at hquadT hquadR hsum
  rw [hquadT,hquadR,hsum] at hf
  exact hf

end CriticalCollapse.LocexLean
