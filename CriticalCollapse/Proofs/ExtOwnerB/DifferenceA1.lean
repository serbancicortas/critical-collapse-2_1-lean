module

public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceRadiusRectangles
public import CriticalCollapse.Proofs.ExtOwnerB.Edges
public import CriticalCollapse.Proofs.Cm232.Difference

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph nodes P5IMP-DA1 and
P:main-proposition-exterior-region#difference-improve-a1
(source L2247–2256; P51-P52-IMPROVE L216–226): the actual radius
difference obeys the printed zeroth-order estimate, all higher-order
estimates and the half-bootstrap bound under SM51. Full PA, low-scalar,
difference-system and D-PRE predecessor conclusions are retained.
The original domain is fixed; every closed bootstrap subrectangle,
including zero width or height, is allowed. -/
theorem p5impDa1_and_differenceImproveA1_of_inputs
    (n k : ℕ) (κ C_H C_PA Clow C_D : ℝ)
    (hCH : 0 ≤ C_H) (hPA : 0 ≤ C_PA) (hlow : 0 ≤ Clow) (hCD : 0 ≤ C_D) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (a₀ a ε T t Λ χ η₁ η₂ η₃ η₄ : ℝ) (B : Set (ℝ × ℝ))
      (rb φb Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ),
    0 < ε → a₀ < -ε → |a₀| ≤ 1 → 0 < T → T ≤ 1 →
    a ∈ Icc a₀ (-ε) → t ∈ Icc 0 T →
    0 < χ → 0 < η₁ → η₁ < η₂ → η₂ < η₄ → 0 < η₃ → η₃ < η₄ →
    η₄ < Elem.b0c n^2+1-χ →
    let D := Icc a₀ (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let Φ := fun p => φδ p-φε p
    let Δr := fun p => rδ p-rε p
    let ΔΩ := fun p => Ωδ p-Ωε p
    let Δℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    let F := Cm232.differenceForcing D rδ rε φε
    IsDoubleNullSolution k Λ D Ωδ rδ φδ →
    IsDoubleNullSolution k Λ D Ωε rε φε →
    (∀ u ∈ Icc a₀ (-ε), ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV B)^[j] φb) (u,0)| ≤ C_H*|u|^((j:ℝ)*w)) →
    (hP52GPAδ : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T,
      |partialV D rδ (u,V)-(κ/2)*|u|^(w+1)| ≤ C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
      |rδ (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
      |u|/4 ≤ rδ (u,V) ∧ rδ (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV D)^[i+1] rδ) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] rδ) (u,V)-((partialV B)^[i] rb) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
      (C_PA⁻¹*|u|^(w-1) ≤ Ωδ (u,V) ∧ Ωδ (u,V) ≤ C_PA*|u|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV D)^[j] (fun p => Real.log (Ωδ p))) (u,V)| ≤ C_PA*|u|^((j:ℝ)*w)) ∧
      |partialU D rδ (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU D ((partialV D)^[i] rδ) (u,V)-partialU B ((partialV B)^[i] rb) (u,0)| ≤
          C_PA*V*|u|^(((i:ℝ)+1)*w))) →
    (hP52GPAε : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T,
      |partialV D rε (u,V)-(κ/2)*|u|^(w+1)| ≤ C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
      |rε (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
      |u|/4 ≤ rε (u,V) ∧ rε (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV D)^[i+1] rε) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV D)^[i] rε) (u,V)-((partialV B)^[i] rb) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
      (C_PA⁻¹*|u|^(w-1) ≤ Ωε (u,V) ∧ Ωε (u,V) ≤ C_PA*|u|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV D)^[j] (fun p => Real.log (Ωε p))) (u,V)| ≤ C_PA*|u|^((j:ℝ)*w)) ∧
      |partialU D rε (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU D ((partialV D)^[i] rε) (u,V)-partialU B ((partialV B)^[i] rb) (u,0)| ≤
          C_PA*V*|u|^(((i:ℝ)+1)*w))) →
    (hPointwiseDvPhiLowδ : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] φδ) (u,V)-((partialV B)^[i] φb) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)) →
    (hPointwiseDvPhiLowε : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] φε) (u,V)-((partialV B)^[i] φb) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)) →
    (hDifferenceSystem :
    (∀ p, Φ p = φδ p - φε p ∧ Δr p = rδ p - rε p ∧ ΔΩ p = Ωδ p - Ωε p) ∧
    (∀ u ∈ Icc a₀ (-ε),
      (∀ j ≤ k, ((partialV D)^[j] Φ) (u,0) = 0) ∧
      (∀ j ≤ k+1, ((partialV D)^[j] Δr) (u,0) = 0) ∧
      (∀ j ≤ k, ((partialV D)^[j] ΔΩ) (u,0) = 0)) ∧
    (∀ V ∈ Icc 0 T, Φ (-ε,V) = Ren227.renormalizedScalarField k B φb φδ (-ε,V)) ∧
    (∀ i : ℕ, i+1 ≤ k → ∀ p ∈ D,
      2 * Cm232.mixedV (Icc a₀ (-ε)) D (i+1) Φ p +
        partialU D rδ p / rδ p * ((partialV D)^[i+1] Φ) p +
        partialV D rδ p / rδ p * Cm232.mixedV (Icc a₀ (-ε)) D i Φ p =
        ((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) p -
          Cm232.waveCommutator (Icc a₀ (-ε)) D rδ Φ i p)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Δℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      P51x289.incomingDifferenceEnergy D Φ a₀ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    (hP53GDPRE : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i] Δr) (u,V)| ≤ C_D*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] ΔΩ) (u,V)| ≤ C_D*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a₀ (-ε)) D i Δr (u,V)| ≤ C_D*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] F) (u,V)| ≤ C_D*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
      |partialV D Δr (u,V)| ≤ K*ε^χ*V^(3/2:ℝ)*|u|^(w+1)*(|u|^η₄+|u|^w)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ K*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₂)) ∧
    (K*(|a₀|^(2*(w-χ-η₄))+|a₀|^(η₄-η₃)+|a₀|^(w-χ-η₂)+
      |a₀|^(η₄-η₂)+|a₀|^(η₂-η₁)+|a₀|^w) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ (1/2:ℝ)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁)) := by
  let P := C_H+Clow
  obtain ⟨K,hK,hcore⟩ := difference_radius_on_subrectangles k (C_PA+1) C_PA P C_D
    (by positivity) hPA (by dsimp [P]; positivity) hCD
  refine ⟨K,hK,?_⟩
  intro a₀ a ε T t Λ χ η₁ η₂ η₃ η₄ B rb φb Ωδ rδ φδ Ωε rε φε
    hε ha ha1 hT hT1 haQ htQ hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄
  dsimp only
  intro hsδ hsε h3 hpaδ hpaε hlowδ hlowε hsys hboot hpre
  let D := Icc a₀ (-ε) ×ˢ Icc 0 T
  let w := Elem.b0c n^2+1
  have hk := hsδ.1
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hrad (r : ℝ × ℝ → ℝ)
      (hp : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T,
        |u|/4 ≤ r (u,V) ∧ r (u,V) ≤ |u| ∧
        ∀ j ≤ k-1, |((partialV D)^[j+1] r) (u,V)| ≤ C_PA*|u|^(((j:ℝ)+1)*w+1))
      (u : ℝ) (hu : u ∈ Icc a (-ε)) (V : ℝ) (hV : V ∈ Icc 0 t) (j : ℕ) (hj : j ≤ k-1) :
      |((partialV D)^[j] r) (u,V)| ≤ (C_PA+1)*|u|^((j:ℝ)*w+1) := by
    have huB : u ∈ Icc a₀ (-ε) := ⟨haQ.1.trans hu.1,hu.2⟩
    have hVT : V ∈ Icc 0 T := ⟨hV.1,hV.2.trans htQ.2⟩
    have hh := hp u huB V hVT
    by_cases hj0 : j=0
    · subst j
      simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
      rw [abs_of_pos ((div_pos (abs_pos.mpr (by linarith [hu.2] : u ≠ 0)) (by norm_num)).trans_le hh.1)]
      exact hh.2.1.trans (by nlinarith [abs_nonneg u])
    · have h := hh.2.2 (j-1) (by omega)
      have he : ((j-1:ℕ):ℝ)+1=(j:ℝ) := by rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
      rw [show j-1+1=j by omega,he] at h
      exact h.trans (by gcongr; linarith)
  have hscalar (φ : ℝ × ℝ → ℝ)
      (hl : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV D)^[i] φ) (u,V)-((partialV B)^[i] φb) (u,0)| ≤ Clow*V*|u|^(((i:ℝ)+1)*w))
      (u : ℝ) (hu : u ∈ Icc a (-ε)) (V : ℝ) (hV : V ∈ Icc 0 t)
      (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k-1) :
      |((partialV D)^[j] φ) (u,V)| ≤ P*|u|^((j:ℝ)*w) := by
    have huB : u ∈ Icc a₀ (-ε) := ⟨haQ.1.trans hu.1,hu.2⟩
    have hVT : V ∈ Icc 0 T := ⟨hV.1,hV.2.trans htQ.2⟩
    have hu0 : u < 0 := by linarith [hu.2]
    have ha0 : a₀ < 0 := by linarith
    have hu1 : |u| ≤ 1 := by rw [abs_of_neg hu0,abs_of_neg ha0] at *; linarith [huB.1]
    exact scalar_weight (abs_pos.mpr hu0.ne) hu1 ⟨hV.1,hVT.2.trans hT1⟩ hw hlow
      (h3 u huB j hj (by omega)) (hl u huB V hVT j hjk)
  have hresult := hcore a₀ a ε T t Λ w χ η₁ η₂ η₃ η₄ Ωδ rδ φδ Ωε rε φε
    hε ha ha1 hT hT1 haQ htQ hw (by linarith) hη₂₄.le (by linarith) (by linarith) hη₁₂.le
    hsδ hsε
    (fun u hu V hV j hj => ⟨
      hrad rδ (fun u hu V hV => ⟨(hpaδ u hu V hV).2.2.1,(hpaδ u hu V hV).2.2.2.1,
        fun j hj => ((hpaδ u hu V hV).2.2.2.2.1 j hj).1⟩) u hu V hV j hj,
      hrad rε (fun u hu V hV => ⟨(hpaε u hu V hV).2.2.1,(hpaε u hu V hV).2.2.2.1,
        fun j hj => ((hpaε u hu V hV).2.2.2.2.1 j hj).1⟩) u hu V hV j hj⟩)
    (fun u hu V hV j hj hjk => ⟨
      (hpaδ u ⟨haQ.1.trans hu.1,hu.2⟩ V ⟨hV.1,hV.2.trans htQ.2⟩).2.2.2.2.2.2.1 j hj hjk,
      (hpaε u ⟨haQ.1.trans hu.1,hu.2⟩ V ⟨hV.1,hV.2.trans htQ.2⟩).2.2.2.2.2.2.1 j hj hjk⟩)
    (fun u hu V hV j hj hjk => ⟨hscalar φδ hlowδ u hu V hV j hj hjk,hscalar φε hlowε u hu V hV j hj hjk⟩)
    (fun u hu j hj => (hsys.2.1 u hu).1 j hj) hboot hpre
  refine ⟨hresult.1,hresult.2.1,?_⟩
  intro hsmall
  apply hresult.2.2
  apply le_trans _ hsmall
  apply mul_le_mul_of_nonneg_left _ hK.le
  have h1 := Real.rpow_nonneg (abs_nonneg a₀) (2*(w-χ-η₄))
  have h2 := Real.rpow_nonneg (abs_nonneg a₀) (η₄-η₃)
  have h3 := Real.rpow_nonneg (abs_nonneg a₀) (w-χ-η₂)
  have h4 := Real.rpow_nonneg (abs_nonneg a₀) (η₄-η₂)
  have h6 := Real.rpow_nonneg (abs_nonneg a₀) w
  linarith

end CriticalCollapse.ExtOwnerB
