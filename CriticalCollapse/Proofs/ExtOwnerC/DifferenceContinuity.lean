module

public import CriticalCollapse.Proofs.ExtOwnerC.MixedQuotientActual
public import CriticalCollapse.Proofs.ExtOwnerC.QuotientTools
public import CriticalCollapse.Proofs.ExtOwnerC.OutgoingQuotient
public import CriticalCollapse.Proofs.ExtOwnerC.FiniteContinuity

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P5IMP-DCONT, complete analytic continuity assembly
: actual solution jets, their zero bottom
values, a qualitative linear top bound and the source improvement on
rectangles imply all four global half bounds. Every normalized quotient
and the finite moving maximum are constructed inside the proof. This is
an analytic helper: instantiating the top bound and improvement from the
complete PSI/DA predecessor conclusions is a separate step. -/
theorem difference_bootstrap_of_improvement_and_top_bound
    {k : ℕ} {a ε T Λ χ w η₁ η₂ η₃ η₄ M : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (ha : a < -ε) (hT : 0 < T) (hM : 0 ≤ M)
    (hδ : IsDoubleNullSolution k Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hεsol : IsDoubleNullSolution k Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a (-ε) ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a (-ε) ×ˢ Icc 0 T, 0 < rε p) :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let Φ := fun p => φδ p-φε p
    let R := fun p => rδ p-rε p
    let ℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    (∀ u ∈ Icc a (-ε),
      (∀ j ≤ k, ((partialV D)^[j] Φ) (u,0) = 0) ∧
      (∀ j ≤ k+1, ((partialV D)^[j] R) (u,0) = 0) ∧
      (∀ j ≤ k, ((partialV D)^[j] ℓ) (u,0) = 0)) →
    (∀ p ∈ D, |((partialV D)^[k] Φ) p| ≤ M*p.2) →
    (∀ c ∈ Icc a (-ε), ∀ t ∈ Icc 0 T,
      (∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
      ∀ u ∈ Icc c (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ (1/2)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ (1/2)*ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ (1/2)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ (1/2)*ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) := by
  classical
  dsimp only
  intro hzero hTop himprove
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let Φ := fun p => φδ p-φε p
  let R := fun p => rδ p-rε p
  let ℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
  have hk : 0 < k := by have := hδ.1; omega
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hΦ : ContDiffOn ℝ k Φ D := hδ.2.2.2.2.1.sub hεsol.2.2.2.2.1
  have hR : ContDiffOn ℝ (k+1:ℕ) R D := hδ.2.2.2.1.sub hεsol.2.2.2.1
  have hℓ : ContDiffOn ℝ k ℓ D :=
    (hδ.2.2.1.log (fun p hp => (hδ.2.2.2.2.2.1 p hp).ne')).sub
      (hεsol.2.2.1.log (fun p hp => (hεsol.2.2.2.2.2.1 p hp).ne'))
  have hjets (f : ℝ × ℝ → ℝ) (N j : ℕ) (hj : j+1 ≤ N) (hf : ContDiffOn ℝ N f D) :
      ContDiffOn ℝ 1 ((partialV D)^[j] f) D :=
    Calc.contDiffOn_iterate_partialV hδ.2.1 j 1 (hf.of_le (by exact_mod_cast (show 1+j ≤ N by omega)))
  let q := fun (j : Fin 4 × Fin k) (p : ℝ × ℝ) =>
    if j.1.val = 0 then |((partialV D)^[j.2.val+1] R) p/p.2|/(ε^χ*|p.1|^(((j.2.val:ℝ)+1)*w+1+η₁))
    else if j.1.val = 1 then |((partialV D)^[j.2.val] ℓ) p/p.2|/(ε^χ*|p.1|^((j.2.val:ℝ)*w+η₂))
    else if j.1.val = 2 then (incomingDifferenceEnergy D Φ a ε j.2.val p.1 p.2/p.2^2)/
      (ε^(2*χ)*|p.1|^(2*(j.2.val:ℝ)*w+2*η₃))
    else (outgoingDifferenceEnergy D Φ ε j.2.val p.1 p.2/p.2^2)/
      (ε^(2*χ)*|p.1|^(2*(j.2.val:ℝ)*w+2*η₄))
  have hqc : ∀ j, ContinuousOn (q j) D := by
    intro j
    have hi : j.2.val+1 ≤ k := by have := j.2.isLt; omega
    have h1 := normal_vanishing_quotient_continuous ha hT (hjets R (k+1) (j.2.val+1) (by omega) hR)
      (fun u hu => (hzero u hu).2.1 (j.2.val+1) (by omega))
      (by
        intro u hu
        change partialV D ((partialV D)^[j.2.val+1] R) (u,0) = 0
        rw [← Function.iterate_succ_apply' (partialV D) (j.2.val+1) R]
        exact (hzero u hu).2.1 (j.2.val+2) (by omega))
    have h2 := normal_vanishing_quotient_continuous ha hT (hjets ℓ k j.2.val hi hℓ)
      (fun u hu => (hzero u hu).2.2 j.2.val (by omega))
      (by
        intro u hu
        change partialV D ((partialV D)^[j.2.val] ℓ) (u,0) = 0
        rw [← Function.iterate_succ_apply' (partialV D) j.2.val ℓ]
        exact (hzero u hu).2.2 (j.2.val+1) hi)
    have hmix := difference_mixed_quotient_continuous ha hT hδ hεsol hrδ hrε
      (fun u hu m hm => (hzero u hu).1 m hm) hi
    have h3 := incoming_energy_quotient_continuous ha hT hmix
    have h3' : ContinuousOn (fun p => incomingDifferenceEnergy D Φ a ε j.2.val p.1 p.2/p.2^2) D := by
      apply h3.congr
      intro p hp
      unfold incomingDifferenceEnergy
      dsimp only
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hp.1.2] at hs
      dsimp only
      rw [Cm232.mixedV_eq_partialU (p := (s,p.2)) (uniqueDiffOn_Icc ha) hδ.2.1
        (hΦ.of_le (by exact_mod_cast hi)) ⟨⟨hp.1.1.trans hs.1,hs.2⟩,hp.2⟩]
    have hnorm : ContinuousOn ((partialV D)^[j.2.val+1] Φ) D :=
      (Calc.contDiffOn_iterate_partialV hδ.2.1 (j.2.val+1) 0
        (hΦ.of_le (by exact_mod_cast (show 0+(j.2.val+1) ≤ k by omega)))).continuousOn
    have hlin : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ D, |((partialV D)^[j.2.val+1] Φ) p| ≤ C*p.2 := by
      by_cases he : j.2.val+1 = k
      · exact ⟨M,hM,by simpa only [he] using hTop⟩
      · exact vanishing_normal_linear_bound ha hT (hjets Φ k (j.2.val+1) (by omega) hΦ)
          (fun u hu => (hzero u hu).1 (j.2.val+1) hi)
          (by
            intro u hu
            change partialV D ((partialV D)^[j.2.val+1] Φ) (u,0) = 0
            rw [← Function.iterate_succ_apply' (partialV D) (j.2.val+1) Φ]
            exact (hzero u hu).1 (j.2.val+2) (by omega))
    obtain ⟨C,hC,hlin⟩ := hlin
    have h4 := outgoing_energy_quotient_continuous ha (neg_neg_of_pos hε) hT hC hnorm hlin
    dsimp only [q]
    split_ifs
    · exact quotient_weight_continuous (neg_neg_of_pos hε) hε h1.abs
    · exact quotient_weight_continuous (neg_neg_of_pos hε) hε h2.abs
    · exact quotient_weight_continuous (neg_neg_of_pos hε) hε h3'
    · exact quotient_weight_continuous (neg_neg_of_pos hε) hε h4
  have hq0 : ∀ j, q j (-ε,0) = 0 := by
    intro j
    simp [q]
  have hnormalize {v d z θ : ℝ} (hv : 0 < v) (hd : 0 < d) : z/v/d ≤ θ ↔ z ≤ θ*v*d := by
    rw [div_le_iff₀ hd,div_le_iff₀ hv]
    have he : θ*d*v = θ*v*d := by ring
    rw [he]
  have hiff (θ : ℝ) (hθ : 0 ≤ θ) (p : ℝ × ℝ) (hp : p ∈ D) :
      (∀ j, q j p ≤ θ) ↔ (∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) p| ≤ θ*ε^χ*p.2*|p.1|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) p| ≤ θ*ε^χ*p.2*|p.1|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i p.1 p.2 ≤ θ*ε^(2*χ)*p.2^2*|p.1|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i p.1 p.2 ≤ θ*ε^(2*χ)*p.2^2*|p.1|^(2*(i:ℝ)*w+2*η₄)) := by
    by_cases hp0 : p.2 = 0
    · have hE0 (i : ℕ) (hi : i+1 ≤ k) : incomingDifferenceEnergy D Φ a ε i p.1 p.2 = 0 := by
        unfold incomingDifferenceEnergy
        apply (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
        intro s hs
        rw [uIcc_of_le hp.1.2] at hs
        dsimp only
        rw [hp0,Cm232.mixedV_eq_partialU (p := (s,0)) (uniqueDiffOn_Icc ha) hδ.2.1
          (hΦ.of_le (by exact_mod_cast hi)) ⟨⟨hp.1.1.trans hs.1,hs.2⟩,le_rfl,hT.le⟩,
          Bt233.partialU_zero_on_trace (uniqueDiffOn_Icc ha)
            (fun s hs => show (s,0) ∈ D from ⟨hs,le_rfl,hT.le⟩)
            (fun s hs => (hzero s hs).1 i (by omega)) ⟨hp.1.1.trans hs.1,hs.2⟩]
        simp
      have hz1 (i : ℕ) (hi : i+1 ≤ k) : ((partialV D)^[i+1] R) p = 0 := by
        have he : p = (p.1,0) := Prod.ext rfl hp0
        rw [he]
        exact (hzero p.1 hp.1).2.1 (i+1) (by omega)
      have hz2 (i : ℕ) (hi : i+1 ≤ k) : ((partialV D)^[i] ℓ) p = 0 := by
        have he : p = (p.1,0) := Prod.ext rfl hp0
        rw [he]
        exact (hzero p.1 hp.1).2.2 i (by omega)
      apply iff_of_true
      · intro j
        simpa [q,hp0] using hθ
      · intro i hi
        rw [hz1 i hi,hz2 i hi,hE0 i hi]
        simp [outgoingDifferenceEnergy,hp0]
    · have hpv : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm hp0)
      have hx : 0 < |p.1| := abs_pos.mpr (ne_of_lt (hp.1.2.trans_lt (neg_neg_of_pos hε)))
      constructor
      · intro h i hi
        have h1 := h (⟨0,by decide⟩,⟨i,by omega⟩)
        have h2 := h (⟨1,by decide⟩,⟨i,by omega⟩)
        have h3 := h (⟨2,by decide⟩,⟨i,by omega⟩)
        have h4 := h (⟨3,by decide⟩,⟨i,by omega⟩)
        change |((partialV D)^[i+1] R) p/p.2|/(ε^χ*|p.1|^(((i:ℝ)+1)*w+1+η₁)) ≤ θ at h1
        change |((partialV D)^[i] ℓ) p/p.2|/(ε^χ*|p.1|^((i:ℝ)*w+η₂)) ≤ θ at h2
        change (incomingDifferenceEnergy D Φ a ε i p.1 p.2/p.2^2)/(ε^(2*χ)*|p.1|^(2*(i:ℝ)*w+2*η₃)) ≤ θ at h3
        change (outgoingDifferenceEnergy D Φ ε i p.1 p.2/p.2^2)/(ε^(2*χ)*|p.1|^(2*(i:ℝ)*w+2*η₄)) ≤ θ at h4
        rw [abs_div,abs_of_pos hpv,hnormalize hpv (by positivity)] at h1 h2
        rw [hnormalize (sq_pos_of_pos hpv) (by positivity)] at h3 h4
        exact ⟨by simpa only [mul_assoc,mul_comm,mul_left_comm] using h1,
          by simpa only [mul_assoc,mul_comm,mul_left_comm] using h2,
          by simpa only [mul_assoc,mul_comm,mul_left_comm] using h3,
          by simpa only [mul_assoc,mul_comm,mul_left_comm] using h4⟩
      · intro h j
        obtain ⟨h1,h2,h3,h4⟩ := h j.2.val (by have := j.2.isLt; omega)
        dsimp only [q]
        split_ifs
        · rw [abs_div,abs_of_pos hpv,hnormalize hpv (by positivity)]
          simpa only [mul_assoc,mul_comm,mul_left_comm] using h1
        · rw [abs_div,abs_of_pos hpv,hnormalize hpv (by positivity)]
          simpa only [mul_assoc,mul_comm,mul_left_comm] using h2
        · rw [hnormalize (sq_pos_of_pos hpv) (by positivity)]
          simpa only [mul_assoc,mul_comm,mul_left_comm] using h3
        · rw [hnormalize (sq_pos_of_pos hpv) (by positivity)]
          simpa only [mul_assoc,mul_comm,mul_left_comm] using h4
  have hclosed := p5impDcont_finite_rectangles ha hT q hqc hq0 (by
    intro c hc t ht hunit
    have hsub : Icc c (-ε) ×ˢ Icc 0 t ⊆ D := fun p hp =>
      ⟨⟨hc.1.trans hp.1.1,hp.1.2⟩,hp.2.1,hp.2.2.trans ht.2⟩
    have hboot := fun u hu V hV => (hiff 1 (by norm_num) (u,V) (hsub ⟨hu,hV⟩)).1 (hunit (u,V) ⟨hu,hV⟩)
    have hhalf := himprove c hc t ht (by simpa only [one_mul] using hboot)
    intro p hp
    exact (hiff (1/2) (by norm_num) p (hsub hp)).2 (hhalf p.1 hp.1 p.2 hp.2))
  intro u hu V hV i hi
  exact (hiff (1/2) (by norm_num) (u,V) ⟨hu,hV⟩).1 (hclosed (u,V) ⟨hu,hV⟩) i hi

end CriticalCollapse.ExtOwnerC
