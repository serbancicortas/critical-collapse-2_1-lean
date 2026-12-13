module

public import CriticalCollapse.Proofs.ExtOwnerD.RemainderIdentities

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-N: Taylor
subtraction and every required normal/mixed jet commute with restriction
to a compact characteristic rectangle. The ingoing coefficients are the
actual within-domain jets; they are not independent supplied fields. -/
theorem remainderJets_restrict {k : ℕ} {I A : Set ℝ} {S : ℝ}
    {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hS : 0 < S) (hAI : A ⊆ I) (hDI : D ⊆ I ×ˢ (univ : Set ℝ))
    (hQD : A ×ˢ Icc 0 S ⊆ D) (hQ : UniqueDiffOn ℝ (A ×ˢ Icc 0 S))
    (hD : UniqueDiffOn ℝ D) (hφ : ContDiffOn ℝ k φ D)
    (hc : ∀ i ≤ k, DifferentiableOn ℝ (fun u => ((partialV D)^[i] φ) (u,0)) I) :
    let Q := A ×ˢ Icc 0 S
    let cD := fun i u => ((partialV D)^[i] φ) (u,0)
    let cQ := fun i u => ((partialV Q)^[i] φ) (u,0)
    let ψD := fun p => φ p-Ren227.taylorVPart k cD 0 p
    let ψQ := fun p => φ p-Ren227.taylorVPart k cQ 0 p
    EqOn ψQ ψD Q ∧
    (∀ j ≤ k, EqOn ((partialV Q)^[j] ψQ) ((partialV D)^[j] ψD) Q) ∧
    (∀ j : ℕ, j+1 ≤ k → EqOn (partialU Q ((partialV Q)^[j] ψQ))
      (partialU D ((partialV D)^[j] ψD)) Q) := by
  let Q := A ×ˢ Icc 0 S
  let cD := fun i u => ((partialV D)^[i] φ) (u,0)
  let cQ := fun i u => ((partialV Q)^[i] φ) (u,0)
  let ψD := fun p => φ p-Ren227.taylorVPart k cD 0 p
  let ψQ := fun p => φ p-Ren227.taylorVPart k cQ 0 p
  have h0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hS.le⟩
  have hjet (j : ℕ) (hj : j ≤ k) : EqOn ((partialV Q)^[j] φ) ((partialV D)^[j] φ) Q :=
    Ren227.iterate_partialV_subset hQD hQ hD hφ hj
  have hcoef (i : ℕ) (hi : i ≤ k) : EqOn (cQ i) (cD i) A :=
    fun u hu => hjet i hi ⟨hu,h0⟩
  have hcQ : ∀ i ≤ k, DifferentiableOn ℝ (cQ i) A :=
    fun i hi => ((hc i hi).mono hAI).congr (hcoef i hi)
  have hTaylor (j : ℕ) : EqOn (Ren227.taylorVPart k cQ j) (Ren227.taylorVPart k cD j) Q := by
    intro p hp
    unfold Ren227.taylorVPart
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcoef i (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi) hp.1]
  have hnD (j : ℕ) (hj : j ≤ k) : EqOn ((partialV D)^[j] ψD)
      (fun p => ((partialV D)^[j] φ) p-Ren227.taylorVPart k cD j p) D :=
    Ren227.iterate_partialV_sub_taylor hDI hD hφ cD hc hj
  have hnQ (j : ℕ) (hj : j ≤ k) : EqOn ((partialV Q)^[j] ψQ)
      (fun p => ((partialV Q)^[j] φ) p-Ren227.taylorVPart k cQ j p) Q :=
    Ren227.iterate_partialV_sub_taylor (fun p hp => ⟨hp.1,mem_univ _⟩) hQ (hφ.mono hQD) cQ hcQ hj
  have heq (j : ℕ) (hj : j ≤ k) : EqOn ((partialV Q)^[j] ψQ) ((partialV D)^[j] ψD) Q := by
    intro p hp
    rw [hnQ j hj hp,hnD j hj (hQD hp)]
    dsimp only
    rw [hjet j hj hp,hTaylor j hp]
  change EqOn ψQ ψD Q ∧ _
  refine ⟨fun p hp => by dsimp [ψQ,ψD]; rw [hTaylor 0 hp],heq,?_⟩
  intro j hj p hp
  have hφj : ContDiffOn ℝ 1 ((partialV D)^[j] φ) D :=
    Calc.contDiffOn_iterate_partialV hD j 1 (hφ.of_le (by norm_cast; omega))
  have hdiff : DifferentiableOn ℝ ((partialV D)^[j] ψD) D :=
    (hφj.differentiableOn one_ne_zero |>.sub (Ren227.taylorVPart_differentiable hDI k cD hc j)).congr
      (hnD j (by omega))
  rw [Calc.partialU_congr (heq j (by omega)) hp,
    Model2.partialU_subset hQD hQ hp (hdiff p (hQD hp))]

end CriticalCollapse.ExtOwnerD
