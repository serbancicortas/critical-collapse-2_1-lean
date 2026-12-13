module

public import CriticalCollapse.Proofs.ExtOwnerD.NormalDomain

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P, source coefficient calculus: the actual B-jets of a relatively open development
are differentiable through top order, by the wave equation, with no
extra tangential regularity premise. -/
theorem domain_scalar_coefficients_differentiable {k : ℕ} {Λ a b T : ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hT : 0 < T)
    (hrel : ∃ O, IsOpen O ∧ D=O ∩ (Icc a b ×ˢ Icc 0 T))
    (hbottom : ∀ u ∈ Icc a b, (u,0) ∈ D)
    (hs : IsDoubleNullSolution k Λ D Ω r φ) (hr : ∀ p ∈ D, 0 < r p) :
    ∀ j ≤ k, DifferentiableOn ℝ (fun u => ((partialV D)^[j] φ) (u,0)) (Icc a b) := by
  obtain ⟨t,ht,_htT,hstrip⟩ := Ren227.exists_bottomStrip hT hrel hbottom
  let Q := Icc a b ×ˢ Icc 0 t
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc ht)
  have hsQ := Model2.isDoubleNullSolution_mono hs hstrip hQ
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc (0:ℝ) t).Nontrivial := ⟨0,⟨le_rfl,ht.le⟩,t,⟨ht.le,le_rfl⟩,ht.ne⟩
  intro j hj
  have hc := (boundary_jets_contDiffOn ordConnected_Icc ordConnected_Icc hIn hJn hsQ
    (fun q hq => hr q (hstrip hq)) (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.le⟩)).1 j hj
  apply (hc.differentiableOn one_ne_zero).congr
  intro u hu
  exact (Ren227.iterate_partialV_subset hstrip hQ hs.2.1 hs.2.2.2.2.1 hj
    (show (u,0) ∈ Q from ⟨hu,le_rfl,ht.le⟩)).symm

/-- Graph node P52P, source energy restriction: both actual energies commute with restriction to
an included nondegenerate characteristic past rectangle. -/
theorem remainder_energies_restrict {k : ℕ} {a a' b t : ℝ}
    {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (ht : 0 < t) (haa : a ≤ a')
    (hDI : D ⊆ Icc a b ×ˢ (univ : Set ℝ))
    (hQD : Icc a' b ×ˢ Icc 0 t ⊆ D)
    (hQ : UniqueDiffOn ℝ (Icc a' b ×ˢ Icc 0 t)) (hD : UniqueDiffOn ℝ D)
    (hφ : ContDiffOn ℝ k φ D)
    (hc : ∀ i ≤ k, DifferentiableOn ℝ (fun u => ((partialV D)^[i] φ) (u,0)) (Icc a b)) :
    let Q := Icc a' b ×ˢ Icc 0 t
    let ψ := fun p => φ p-Ren227.taylorVPart k (fun i u => ((partialV D)^[i] φ) (u,0)) 0 p
    let ψQ := fun p => φ p-Ren227.taylorVPart k (fun i u => ((partialV Q)^[i] φ) (u,0)) 0 p
    ∀ i, i+1 ≤ k → ∀ p ∈ Q,
      P5a288.exteriorFluxU Q ψQ b i p = P5a288.exteriorFluxU D ψ b i p ∧
      P5a288.exteriorEnergyV Q ψQ b i p = P5a288.exteriorEnergyV D ψ b i p := by
  let Q := Icc a' b ×ˢ Icc 0 t
  have hRes := remainderJets_restrict ht (Icc_subset_Icc haa le_rfl) hDI hQD hQ hD hφ hc
  dsimp only at hRes ⊢
  intro i hi p hp
  have hU (u : ℝ) (hu : u ∈ uIcc p.1 b) : (u,p.2) ∈ Q := by
    rw [uIcc_of_le hp.1.2] at hu
    exact ⟨⟨hp.1.1.trans hu.1,hu.2⟩,hp.2⟩
  have hV (u : ℝ) (hu : u ∈ uIcc p.1 b) (v : ℝ) (hv : v ∈ uIcc 0 p.2) : (u,v) ∈ Q := by
    rw [uIcc_of_le hp.1.2] at hu
    rw [uIcc_of_le hp.2.1] at hv
    exact ⟨⟨hp.1.1.trans hu.1,hu.2⟩,hv.1,hv.2.trans hp.2.2⟩
  constructor
  · unfold P5a288.exteriorFluxU
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [hRes.2.2 i hi (hU u hu)]
  · unfold P5a288.exteriorEnergyV
    congr 1
    · apply intervalIntegral.integral_congr
      intro v hv
      dsimp only
      rw [hRes.2.1 (i+1) hi (hV p.1 (by rw [uIcc_of_le hp.1.2]; exact ⟨le_rfl,hp.1.2⟩) v hv)]
    · apply intervalIntegral.integral_congr
      intro u hu
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp only
      rw [hRes.2.1 (i+1) hi (hV u hu v hv)]

/-- Graph node P52P, F1 and the bottom energy clause: all actual scalar remainder jets are continuous
and vanish on B, and both energies vanish there. No outgoing vanishing
datum is assumed. -/
theorem domain_remainder_regular {k : ℕ} {Λ a b T : ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hT : 0 < T)
    (hrel : ∃ O, IsOpen O ∧ D=O ∩ (Icc a b ×ˢ Icc 0 T))
    (hsub : D ⊆ Icc a b ×ˢ Icc 0 T)
    (hbottom : ∀ u ∈ Icc a b, (u,0) ∈ D)
    (hs : IsDoubleNullSolution k Λ D Ω r φ) (hr : ∀ p ∈ D, 0 < r p) :
    let c := fun j u => ((partialV D)^[j] φ) (u,0)
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    (∀ j ≤ k, ContinuousOn ((partialV D)^[j] ψ) D) ∧
    (∀ u ∈ Icc a b, ∀ j ≤ k, ((partialV D)^[j] ψ) (u,0)=0) ∧
    (∀ u ∈ Icc a b, ∀ i ≤ k-1,
      P5a288.exteriorFluxU D ψ b i (u,0)=0 ∧ P5a288.exteriorEnergyV D ψ b i (u,0)=0) := by
  let c := fun j u => ((partialV D)^[j] φ) (u,0)
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  have hDI : D ⊆ Icc a b ×ˢ (univ : Set ℝ) := fun p hp => ⟨(hsub hp).1,mem_univ _⟩
  have hc := domain_scalar_coefficients_differentiable hab hT hrel hbottom hs hr
  have he (j : ℕ) (hj : j ≤ k) : EqOn ((partialV D)^[j] ψ)
      (fun p => ((partialV D)^[j] φ) p-Ren227.taylorVPart k c j p) D :=
    Ren227.iterate_partialV_sub_taylor hDI hs.2.1 hs.2.2.2.2.1 c hc hj
  have hz (u : ℝ) (hu : u ∈ Icc a b) (j : ℕ) (hj : j ≤ k) :
      ((partialV D)^[j] ψ) (u,0)=0 := by
    rw [he j hj (hbottom u hu)]
    dsimp only
    rw [Ren227.taylorVPart_zero k c hj u]
    exact sub_self _
  refine ⟨?_,hz,?_⟩
  · intro j hj
    have hf : ContinuousOn ((partialV D)^[j] φ) D :=
      (Calc.contDiffOn_iterate_partialV hs.2.1 j 0
        (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 0+j ≤ k by omega)))).continuousOn
    exact (hf.sub (Ren227.taylorVPart_differentiable hDI k c hc j).continuousOn).congr (he j hj)
  · intro u hu i hi
    constructor
    · unfold P5a288.exteriorFluxU
      calc
        _ = ∫ _ in u..b, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs'
          rw [uIcc_of_le hu.2] at hs'
          have hsI : s ∈ Icc a b := ⟨hu.1.trans hs'.1,hs'.2⟩
          dsimp only
          rw [Bt233.partialU_zero_on_trace (uniqueDiffOn_Icc hab) hbottom
            (fun v hv => hz v hv i (by omega)) hsI]
          simp
        _ = 0 := by simp
    · simp [P5a288.exteriorEnergyV]

end CriticalCollapse.ExtOwnerD
