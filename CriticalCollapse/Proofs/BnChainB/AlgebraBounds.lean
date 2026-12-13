module

public import Mathlib
public import CriticalCollapse.Proofs.BnChainB.Algebra

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-ALG, uniform rational-polynomial bound
(BNCD-CLOSE §3.7). The eleven entries are r, Omega squared, the three
u derivatives, the three xi derivatives, and the three second xi
 derivatives. The constant is fixed before every value of these entries.
The only denominator is the positive radius. -/
theorem bncdALG_polynomial_bounds (Λ m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ x : Fin 11 → ℝ, (∀ i, |x i| ≤ M) → m ≤ x 0 →
      let G := -(x 2*x 6+x 5*x 3)/(2*x 0)
      |(Λ/2)*x 1*x 0| ≤ C ∧ |G| ≤ C ∧ |-x 3*x 6+(Λ/2)*x 1| ≤ C ∧
      |x 1*(x 4*x 7+(-x 3*x 6+(Λ/2)*x 1))| ≤ C ∧
      |(Λ/2)*x 1*(x 0*x 7+x 5)| ≤ C ∧
      |-((Λ/2)*x 1*x 0*x 6+x 2*x 9+x 8*x 3+x 5*G)/(2*x 0)+
        x 5*(x 2*x 6+x 5*x 3)/(2*(x 0)^2)| ≤ C ∧
      |-G*x 6-x 3*x 9+(Λ/2)*x 1*x 7| ≤ C ∧
      |x 1*(x 4*((x 7)^2+x 10)+2*x 7*(-x 3*x 6+(Λ/2)*x 1)+
        (-G*x 6-x 3*x 9+(Λ/2)*x 1*x 7))| ≤ C := by
  let G : (Fin 11 → ℝ) → ℝ := fun x => -(x 2*x 6+x 5*x 3)/(2*x 0)
  let F : (Fin 11 → ℝ) → Fin 8 → ℝ := fun x =>
    ![(Λ/2)*x 1*x 0,G x,-x 3*x 6+(Λ/2)*x 1,
      x 1*(x 4*x 7+(-x 3*x 6+(Λ/2)*x 1)),
      (Λ/2)*x 1*(x 0*x 7+x 5),
      -((Λ/2)*x 1*x 0*x 6+x 2*x 9+x 8*x 3+x 5*G x)/(2*x 0)+
        x 5*(x 2*x 6+x 5*x 3)/(2*(x 0)^2),
      -G x*x 6-x 3*x 9+(Λ/2)*x 1*x 7,
      x 1*(x 4*((x 7)^2+x 10)+2*x 7*(-x 3*x 6+(Λ/2)*x 1)+
        (-G x*x 6-x 3*x 9+(Λ/2)*x 1*x 7))]
  let K : Set (Fin 11 → ℝ) := Metric.closedBall 0 M ∩ {x | m ≤ x 0}
  have hK : IsCompact K := (isCompact_closedBall (0 : Fin 11 → ℝ) M).inter_right
    (isClosed_le continuous_const (continuous_apply 0))
  have hc : ContinuousOn F K := by
    intro x hx
    have hx0 : 0 < x 0 := hm.trans_le hx.2
    have hG : ContinuousAt G x := by
      dsimp [G]
      fun_prop (disch := positivity)
    apply ContinuousAt.continuousWithinAt
    have hi (i : Fin 11) : ContinuousAt (fun y : Fin 11 → ℝ => y i) x :=
      (continuous_apply i).continuousAt
    have hA := (((((hi 1).const_mul (Λ/2)).mul (hi 0)).mul (hi 6)).add
      ((hi 2).mul (hi 9))).add ((hi 8).mul (hi 3))
    have hAll := hA.add ((hi 5).mul hG)
    have hEll := ((hG.neg.mul (hi 6)).sub ((hi 3).mul (hi 9))).add
      ((((hi 1).const_mul (Λ/2)).mul (hi 7)))
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp only [F,Matrix.cons_val_zero',Matrix.cons_val_succ']
    · fun_prop
    · exact hG
    · fun_prop
    · fun_prop
    · fun_prop
    · exact (hAll.neg.div ((hi 0).const_mul 2) (by positivity)).add
        (((hi 5).mul (((hi 2).mul (hi 6)).add ((hi 5).mul (hi 3)))).div
          (((hi 0).pow 2).const_mul 2) (by positivity))
    · exact hEll
    · exact (hi 1).mul ((((hi 4).mul (((hi 7).pow 2).add (hi 10))).add
        (((hi 7).const_mul 2).mul (((hi 3).neg.mul (hi 6)).add ((hi 1).const_mul (Λ/2))))).add hEll)
  obtain ⟨C₀,hC₀⟩ := hK.bddAbove_image hc.norm
  let C := max 1 C₀
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro x hx hr
  have hxK : x ∈ K := by
    refine ⟨?_,hr⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hM]
    intro i
    simpa only [Real.norm_eq_abs] using hx i
  have hnorm : ‖F x‖ ≤ C := (hC₀ (mem_image_of_mem _ hxK)).trans (le_max_right _ _)
  have hi (i : Fin 8) : |F x i| ≤ C := by
    exact (show |F x i| ≤ ‖F x‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F x) i).trans hnorm
  exact ⟨by simpa only [F,Matrix.cons_val_zero] using hi 0,
    by simpa [F,G] using hi 1,by simpa [F] using hi 2,by simpa [F] using hi 3,
    by simpa [F] using hi 4,by simpa [F,G] using hi 5,
    by simpa [F,G] using hi 6,by simpa [F,G] using hi 7⟩

/-- Graph node BNCD-ALG, actual-field bounds from the source jets
(BNCD-CLOSE §3.7). The constant is chosen before the domain, fields and
point. The point set S is away from the centre; its source radius lower
bound is retained. This analytic closure still needs specialization of
the full compact-J predecessor exports to obtain the input jet bounds. -/
theorem bncdALG_from_jet_bounds (Λ m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ D Ω r φ → D ⊆ closure (interior D) → S ⊆ D →
      (∀ p ∈ S, m ≤ r p) →
      (∀ p ∈ S,
        |r p| ≤ M ∧ |Ω p| ≤ M ∧ |partialU D r p| ≤ M ∧
        |partialU D φ p| ≤ M ∧ |partialU D (fun q => Real.log (Ω q)) p| ≤ M ∧
        |partialV D r p| ≤ M ∧ |partialV D φ p| ≤ M ∧
        |partialV D (fun q => Real.log (Ω q)) p| ≤ M ∧
        |partialV D (partialV D r) p| ≤ M ∧ |partialV D (partialV D φ) p| ≤ M ∧
        |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ M) →
      ∀ p ∈ S, ∀ k : ℕ, k ≤ 2 →
        |partialU D (((partialV D)^[k]) r) p| ≤ C ∧
        |partialU D (((partialV D)^[k]) φ) p| ≤ C ∧
        |partialU D (((partialV D)^[k]) (fun q => Real.log (Ω q))) p| ≤ C ∧
        |partialU D (((partialV D)^[k]) Ω) p| ≤ C := by
  obtain ⟨N,hN,hNum⟩ := bncdALG_polynomial_bounds Λ m M hm hM
  let C := max N (max M (M^2))
  have hNC : N ≤ C := le_max_left _ _
  have hMC : M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hM2C : M^2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hN.trans_le hNC,?_⟩
  intro D S Ω r φ hsol hcl hSD hrlo hJets p hp k hk
  have hpD := hSD hp
  have hrne : r p ≠ 0 := (hm.trans_le (hrlo p hp)).ne'
  obtain ⟨hr,hO,hUR,hUP,hUL,hVR,hVP,hVL,hVVR,hVVP,hVVL⟩ := hJets p hp
  let x : Fin 11 → ℝ := ![r p,Ω p,partialU D r p,partialU D φ p,
    partialU D (fun q => Real.log (Ω q)) p,partialV D r p,partialV D φ p,
    partialV D (fun q => Real.log (Ω q)) p,partialV D (partialV D r) p,
    partialV D (partialV D φ) p,partialV D (partialV D (fun q => Real.log (Ω q))) p]
  have hx : ∀ i, |x i| ≤ M := by
    intro i
    fin_cases i <;> simp only [x] <;> assumption
  have hxlo : m ≤ x 0 := by simpa only [x,Matrix.cons_val_zero] using hrlo p hp
  obtain ⟨hr1,hp1,hl1,hO1,hr2,hp2,hl2,hO2⟩ := hNum x hx hxlo
  simp only [x] at hr1 hp1 hl1 hO1 hr2 hp2 hl2 hO2
  have heq := bncdALG_first_identities hsol hpD hrne
  have hΩ1 : ContDiffOn ℝ 1 Ω D := hsol.2.2.1.of_le (by norm_num)
  have hpos := hsol.2.2.2.2.2.1
  interval_cases k
  · simp only [Function.iterate_zero_apply]
    refine ⟨hUR.trans hMC,hUP.trans hMC,hUL.trans hMC,?_⟩
    rw [(bncdALG_lapse_derivative hsol.2.1 hΩ1 hpD (hpos p hpD)).2,abs_mul]
    exact (mul_le_mul hO hUL (abs_nonneg _) hM).trans (by simpa only [pow_two] using hM2C)
  · simp only [Function.iterate_one]
    refine ⟨?_,?_,?_,?_⟩
    · rw [heq.1]
      exact hr1.trans hNC
    · rw [heq.2.1]
      exact hp1.trans hNC
    · rw [heq.2.2]
      exact hl1.trans hNC
    · rw [(bncdALG_lapse_mixed hsol.2.1 hsol.2.2.1 hpos hpD).1,heq.2.2]
      exact hO1.trans hNC
  · simp only [show 2=1+1 from rfl,Function.iterate_succ_apply',Function.iterate_zero_apply]
    refine ⟨?_,?_,?_,?_⟩
    · rw [bncdALG_radius_second hsol hcl hpD]
      exact hr2.trans hNC
    · rw [bncdALG_scalar_second hsol hcl hpD hrne]
      exact hp2.trans hNC
    · rw [bncdALG_log_lapse_second hsol hcl hpD hrne]
      exact hl2.trans hNC
    · rw [(bncdALG_lapse_mixed hsol.2.1 hsol.2.2.1 hpos hpD).2,
        heq.2.2,bncdALG_log_lapse_second hsol hcl hpD hrne]
      exact hO2.trans hNC

end CriticalCollapse.BnChainB
