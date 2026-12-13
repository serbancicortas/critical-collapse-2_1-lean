module

public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceDu
public import CriticalCollapse.Proofs.ExtOwnerA.LogRadius
public import CriticalCollapse.Proofs.P51x289.Family
public import CriticalCollapse.Proofs.P51x289.Restriction
public import CriticalCollapse.Proofs.Cm232.Residual

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-du
(main-2026-12-04.tex L2267–2275): the complete auxiliary and difference
bootstrap conclusions imply the printed mixed difference bound. The
auxiliary conclusion retains the original A1–A4, all preliminary rows,
forcing, low and mixed increments, top scalar residual and bound, lapse
integral and final bound, and top radius bound. The logarithmic coefficient
estimates are derived internally. All constants precede domain and fields. -/
theorem mainPropositionExteriorRegion_differencePointwiseDu_of_inputs
    (n k : ℕ) (Λ κ C_H C_A C_PRE δ₁ δ₂ η₁ η₂ η₃ η₄ : ℝ)
    (hCH : 1 ≤ C_H) (hCA : 1 ≤ C_A) (hPRE : 0 ≤ C_PRE)
    (hη : η₄ ≤ Elem.b0c n^2+1+η₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ a σ ε T χ : ℝ,
    0 < σ → σ < ε → 0 < ε → a < -ε → |a| ≤ 1 → 0 < T → T ≤ 1 →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ,
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let Φ := fun p => φδ p-φε p
    let R := fun p => rδ p-rε p
    let L := fun p => Ωδ p-Ωε p
    let Λℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    let ψ := Ren227.renormalizedScalarField k B.domain B.scalar φδ
    let ℓ := fun p => Real.log (Ωδ p)
    IsDoubleNullSolution k Λ D Ωε rε φε → (∀ p ∈ D, 0 < rε p) →
    (∀ u ∈ Icc a (-ε), ∀ j ≤ k, ((partialV D)^[j] Φ) (u,0) = 0) →
    (hAuxiliaryExteriorRegion : let DA := Icc a (-σ) ×ˢ Icc 0 T
      IsDoubleNullSolution k Λ DA Ωδ rδ φδ ∧
      (∀ p ∈ DA, 0 < rδ p) ∧ ∀ p ∈ DA,
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i+1] rδ) p-((partialV B.domain)^[i+1] B.radius) (p.1,0)| ≤
          p.2*|p.1|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV DA)^[i] ℓ) p-((partialV B.domain)^[i] (fun q => Real.log (B.lapse q))) (p.1,0)| ≤
          p.2*|p.1|^((i:ℝ)*w+δ₂) ∧
        incomingDifferenceEnergy DA ψ a σ i p.1 p.2 ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*w) ∧
        outgoingDifferenceEnergy DA ψ σ i p.1 p.2 ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*w)) ∧
      |partialV DA rδ p-(κ/2)*|p.1|^(w+1)| ≤ C_A*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      |rδ p+p.1/2| ≤ C_A*|p.1|^(w+1) ∧
      |p.1|/4 ≤ rδ p ∧ rδ p ≤ |p.1| ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i+1] rδ) p| ≤ C_A*|p.1|^(((i:ℝ)+1)*w+1) ∧
        |((partialV DA)^[i] rδ) p-((partialV B.domain)^[i] B.radius) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w+1)) ∧
      (C_A⁻¹*|p.1|^(w-1) ≤ Ωδ p ∧ Ωδ p ≤ C_A*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j+1 ≤ k → |((partialV DA)^[j] ℓ) p| ≤ C_A*|p.1|^((j:ℝ)*w)) ∧
      |partialU DA rδ p+1/2| ≤ C_A*|p.1|^w ∧
      (∀ i : ℕ, i+1 ≤ k →
        |partialU DA ((partialV DA)^[i] rδ) p-partialU B.domain ((partialV B.domain)^[i] B.radius) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w)) ∧
      (∀ i : ℕ, i+1 ≤ k → |Cm232.renormalizedForcing (Icc a (-σ)) DA rδ ψ i p| ≤
        C_A*p.2*|p.1|^(((i:ℝ)+1)*w+δ₁-1)) ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i] φδ) p-((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤ C_A*p.2*|p.1|^(((i:ℝ)+1)*w)) ∧
      (∀ i : ℕ, i+1 ≤ k →
        |partialU DA ((partialV DA)^[i] φδ) p-partialU B.domain ((partialV B.domain)^[i] B.scalar) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w-1)) ∧
      (|2*Cm232.mixedV (Icc a (-σ)) DA k φδ p+partialU DA rδ p/rδ p*((partialV DA)^[k] φδ) p| ≤
        C_A*|p.1|^((k:ℝ)*w-1) ∧ |((partialV DA)^[k] φδ) p| ≤ C_A*|p.1|^((k:ℝ)*w)) ∧
      (|((partialV DA)^[k] ℓ) p| ≤ C_A*(|((partialV DA)^[k] ℓ) (-σ,p.2)|+
        ∫ s in p.1..(-σ), |((partialV DA)^[k-1] Ωδ) (s,p.2)|+
          ∑ j ∈ Finset.range k, |Cm232.mixedV (Icc a (-σ)) DA j φδ (s,p.2)*((partialV DA)^[k-j] φδ) (s,p.2)|) ∧
        |((partialV DA)^[k] ℓ) p| ≤ C_A*(σ^((k:ℝ)*w)+|p.1|^((k:ℝ)*w)) ∧
        C_A*(σ^((k:ℝ)*w)+|p.1|^((k:ℝ)*w)) ≤ (2*C_A)*|p.1|^((k:ℝ)*w) ∧
        |((partialV DA)^[k] ℓ) p| ≤ (2*C_A)*|p.1|^((k:ℝ)*w)) ∧
      |((partialV DA)^[k+1] rδ) p| ≤ C_A*|p.1|^(((k:ℝ)+1)*w+1) ∧
      (∀ i : ℕ, i+1 ≤ k →
        |((partialV DA)^[i+1] rδ) p-((partialV B.domain)^[i+1] B.radius) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+2)*w+1) ∧
        |((partialV DA)^[i] ℓ) p-((partialV B.domain)^[i] (fun q => Real.log (B.lapse q))) (p.1,0)| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+1)*w) ∧
        incomingDifferenceEnergy DA ψ a σ i p.1 p.2 ≤ C_A*p.2^2*|p.1|^(2*((i:ℝ)+1)*w) ∧
        outgoingDifferenceEnergy DA ψ σ i p.1 p.2 ≤ C_A*p.2^2*|p.1|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing (Icc a (-σ)) DA rδ ψ i p| ≤
          C_A*p.2*|p.1|^(((i:ℝ)+2)*w-1))) →
    (hDifferenceBootstrap : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) (u,V)| ≤
        C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |partialU D ((partialV D)^[i] Φ) (u,V)| ≤ C*ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄-1) := by
  let R := C_H+C_A+1
  have hR : 1 ≤ R := by dsimp [R]; linarith
  obtain ⟨L,hL,hlog⟩ := ExtOwnerA.radius_log_coefficients_of_bounds k R hR
  obtain ⟨C,hC,hbound⟩ := difference_mixed_pointwise_of_coefficients k (Elem.b0c n^2+1) η₁ η₄ L C_PRE
    (by positivity) hη hL.le hPRE
  refine ⟨C,hC,?_⟩
  intro a σ ε T χ hσ hσε hε ha ha1 hT hT1 B Ωδ rδ φδ Ωε rε φε
  dsimp only
  intro hsε hrε hzero hAux hBoot
  obtain ⟨hsA,hrA,hEst⟩ := hAux
  let DA := Icc a (-σ) ×ˢ Icc 0 T
  have haσ : a < -σ := by linarith
  let w := Elem.b0c n^2+1
  have hCA0 : 0 ≤ C_A := by linarith
  have hAR : C_A ≤ R := by dsimp [R]; linarith
  have hHR : C_A+C_H ≤ R := by dsimp [R]; linarith
  have hx (u : ℝ) (hu : u ∈ Icc a (-σ)) : 0 < |u| ∧ |u| ≤ 1 := by
    have hu0 : u < 0 := hu.2.trans_lt (neg_neg_of_pos hσ)
    refine ⟨abs_pos.mpr hu0.ne,?_⟩
    rw [abs_of_neg hu0,abs_of_neg (haσ.trans (neg_neg_of_pos hσ))] at *
    linarith [hu.1]
  have hrange : ∀ u ∈ Icc a (-σ), ∀ V ∈ Icc 0 T, |u|/4 ≤ rδ (u,V) ∧ rδ (u,V) ≤ |u| := by
    intro u hu V hV
    obtain ⟨_hboot,_h7,_h5,hl,hr,_⟩ := hEst (u,V) ⟨hu,hV⟩
    exact ⟨hl,hr⟩
  have hn : ∀ u ∈ Icc a (-σ), ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV DA)^[j] rδ) (u,V)| ≤ R*|u|^((j:ℝ)*w+1) := by
    intro u hu V hV j hj hjk
    obtain ⟨_hb,_h7,_h5,_hl,_hr,h2,_⟩ := hEst (u,V) ⟨hu,hV⟩
    have hh := (h2 (j-1) (by omega)).1
    have he : j-1+1 = j := by omega
    have he' : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast he
    rw [he,he'] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hAR (by positivity))
  have hm : ∀ u ∈ Icc a (-σ), ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |partialU DA ((partialV DA)^[j] rδ) (u,V)| ≤ R*|u|^((j:ℝ)*w) := by
    intro u hu V hV j hj
    obtain ⟨_hb,_h7,_h5,_hl,_hr,_h2,_h3,_hlog,_h6,h4,_⟩ := hEst (u,V) ⟨hu,hV⟩
    have hh := h4 j (by have := hsA.1; omega)
    have hpu : u ∈ Ico a 0 := ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hσ)⟩
    have hb := B.h9 u hpu j (by omega)
    rw [mixedV_eq_partialU_on_trace B.solution.2.1
      (Calc.uniqueDiffOn_of_ordConnected ordConnected_Ico
        ⟨a,⟨le_rfl,haσ.trans (neg_neg_of_pos hσ)⟩,a/2,⟨by linarith,by linarith⟩,by linarith⟩)
      j (B.solution.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ k+1 by omega))) hpu B.cone] at hb
    have hp : |u|^(((j:ℝ)+1)*w) ≤ |u|^((j:ℝ)*w) :=
      Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2 (by dsimp [w]; nlinarith [sq_nonneg (Elem.b0c n)])
    have hinc : C_A*V*|u|^(((j:ℝ)+1)*w) ≤ C_A*|u|^((j:ℝ)*w) := by
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left (hV.2.trans hT1) hCA0) hp
        (by positivity) (by simpa using hCA0)
      simpa only [mul_one] using hh
    have ht := abs_add_le
      (partialU DA ((partialV DA)^[j] rδ) (u,V)-partialU B.domain ((partialV B.domain)^[j] B.radius) (u,0))
      (partialU B.domain ((partialV B.domain)^[j] B.radius) (u,0))
    rw [sub_add_cancel] at ht
    exact (ht.trans (add_le_add (hh.trans hinc) hb)).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hHR (Real.rpow_nonneg (abs_nonneg u) ((j:ℝ)*w))])
  have hc := hlog a (-σ) T w rδ haσ (neg_neg_of_pos hσ) hT hsA.2.2.2.1 hrange hn hm
  let D := Icc a (-ε) ×ˢ Icc 0 T
  have hsub : D ⊆ DA := fun p hp => ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩
  have hDU : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hT)
  have hsδ := Model2.isDoubleNullSolution_mono hsA hsub hDU
  have hrδ : ∀ p ∈ D, 0 < rδ p := fun p hp => hrA p (hsub hp)
  have hlogReg : ContDiffOn ℝ k (fun p => Real.log (rδ p)) DA :=
    (hsA.2.2.2.1.of_le (by exact_mod_cast Nat.le_succ k)).log (fun p hp => (hrA p hp).ne')
  have hcD : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] (fun p => Real.log (rδ p))) (u,V)| ≤
        L*|u|^((j:ℝ)*w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun p => Real.log (rδ p))) (u,V)| ≤
        L*|u|^((j:ℝ)*w)) := by
    intro u hu V hV
    have hp : (u,V) ∈ D := ⟨hu,hV⟩
    constructor
    · intro j hj
      rw [mixed_subset hsub hDU hsA.2.1 j
        (hlogReg.of_le (by exact_mod_cast (show j+1 ≤ k by have := hsA.1; omega))) hp]
      exact (hc u (hsub hp).1 V hV).2 j hj
    · intro j hj hjk
      rw [normal_subset hsub hDU hsA.2.1 j (hlogReg.of_le (by exact_mod_cast hjk)) hp]
      exact (hc u (hsub hp).1 V hV).1 j hj hjk
  exact hbound a ε T Λ χ Ωδ rδ φδ Ωε rε φε hε ha ha1 hT hT1 hsδ hsε hrδ hrε hzero
    hcD
    (fun u hu V hV i hi => (hBoot u hu V hV i hi).2.2.2.1)
    (fun u hu V hV i hi => (hBoot u hu V hV i hi).2.2.2.2.2.2.2)

end CriticalCollapse.ExtOwnerC
