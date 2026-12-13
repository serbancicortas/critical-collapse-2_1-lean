module

public import CriticalCollapse.Proofs.BnChainB.LapseJets

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set

/-- Graph nodes BNCD-THM, BNC-D and BN-05f
(BNCD-CLOSE §3.5–3.8): every pure xi and mixed u-xi derivative
of the squared lapse through order three follows from the corresponding
log-lapse rows and the lapse size alone, including the centre and
one-sided endpoints. No differentiated squared-lapse row is supplied. -/
theorem bn05f_lapse_xi_closure (C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N) :
    ∃ K > 0, ∀ (D : Set (ℝ × ℝ)) (Ω : ℝ × ℝ → ℝ),
      UniqueDiffOn ℝ D → ContDiffOn ℝ 3 Ω D → (∀ p ∈ D, 0 < Ω p) →
      ∀ p ∈ D, |Ω p| ≤ C →
        (∀ i ≤ 1, ∀ j, i+j ≤ 3 →
          |((partialU D)^[i] ((partialV D)^[j] (fun q => Real.log (Ω q)))) p| ≤ N) →
        ∀ i ≤ 1, ∀ j, i+j ≤ 3 → |((partialU D)^[i] ((partialV D)^[j] Ω)) p| ≤ K := by
  obtain ⟨B,hB,pure⟩ := BnChainB.bncdTU_lapse_jet_bound C N hC hN
  let E := C*(N^2+N)
  let F := C*(N*(N^2+N)+2*N^2+N)
  let K := 1+C+B+C*N+E+F
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hCN : 0 ≤ C*N := mul_nonneg hC hN
  have hCK : C ≤ K := by dsimp [K]; linarith
  have hBK : B ≤ K := by dsimp [K]; linarith
  have hCNK : C*N ≤ K := by dsimp [K]; linarith
  have hEK : E ≤ K := by dsimp [K]; linarith
  have hFK : F ≤ K := by dsimp [K]; linarith
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro D Ω hD hf hpos p hp hΩ hw i hi j hij
  have hu := hw 1 (by omega) 0 (by omega)
  have hv := hw 0 (by omega) 1 (by omega)
  have hvv := hw 0 (by omega) 2 (by omega)
  have huv := hw 1 (by omega) 1 (by omega)
  have huvv := hw 1 (by omega) 2 (by omega)
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hu hv hvv huv huvv
  have h1 : |partialU D Ω p| ≤ C*N := by
    rw [(BnChainB.bncdALG_lapse_derivative hD (hf.of_le (by norm_num)) hp (hpos p hp)).2,abs_mul]
    exact mul_le_mul hΩ hu (abs_nonneg _) hC
  have h11 : |partialU D (partialV D Ω) p| ≤ E := by
    rw [(BnChainB.bncdALG_lapse_mixed hD hf hpos hp).1,abs_mul]
    calc
      _ ≤ |Ω p| *(|partialU D (fun q => Real.log (Ω q)) p| *|partialV D (fun q => Real.log (Ω q)) p|+
          |partialU D (partialV D (fun q => Real.log (Ω q))) p|) := by
        gcongr
        simpa only [abs_mul] using abs_add_le
          (partialU D (fun q => Real.log (Ω q)) p*partialV D (fun q => Real.log (Ω q)) p)
          (partialU D (partialV D (fun q => Real.log (Ω q))) p)
      _ ≤ C*(N*N+N) := by gcongr
      _ = E := by dsimp [E]; ring
  have alg (o a b c d e : ℝ) :
      |o*(a*(b^2+c)+2*b*d+e)| ≤
        |o| *(|a| *(|b|^2+|c|)+2*|b| *|d|+|e|) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg o)
    calc
      _ ≤ |a*(b^2+c)|+|2*b*d|+|e| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
        simp only [abs_mul,show |(2:ℝ)|=2 by norm_num]
        gcongr
        have he : |b^2+c| ≤ |b^2|+|c| := abs_add_le _ _
        simpa only [abs_pow] using he
  have h12 : |partialU D (partialV D (partialV D Ω)) p| ≤ F := by
    rw [(BnChainB.bncdALG_lapse_mixed hD hf hpos hp).2]
    calc
      _ ≤ |Ω p| *(|partialU D (fun q => Real.log (Ω q)) p| *
          (|partialV D (fun q => Real.log (Ω q)) p|^2+
            |partialV D (partialV D (fun q => Real.log (Ω q))) p|)+
          2*|partialV D (fun q => Real.log (Ω q)) p| *
            |partialU D (partialV D (fun q => Real.log (Ω q))) p|+
          |partialU D (partialV D (partialV D (fun q => Real.log (Ω q)))) p|) := alg _ _ _ _ _ _
      _ ≤ C*(N*(N^2+N)+2*N*N+N) := by gcongr
      _ = F := by dsimp [F]; ring
  interval_cases i
  · by_cases hz : j=0
    · subst j
      exact hΩ.trans hCK
    · exact (pure D Ω hD hf hpos p hp hΩ
        (fun k hk1 hk3 => hw 0 (by omega) k (by omega)) j (by omega) (by omega)).trans hBK
  · have hj : j ≤ 2 := by omega
    interval_cases j
    · exact h1.trans hCNK
    · exact h11.trans hEK
    · exact h12.trans hFK

end CriticalCollapse.BnChainC
