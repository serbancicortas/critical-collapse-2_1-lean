module

public import CriticalCollapse.Proofs.ExtOwnerB.LapseBulk
public import CriticalCollapse.Proofs.ExtOwnerB.Edges
public import CriticalCollapse.Proofs.ExtOwnerB.LapseAbsorption

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph nodes P5IMP-DA2 and
P:main-proposition-exterior-region#difference-improve-a2
(source L2239–2245; P51-P52-IMPROVE section 4.3): derive the full
printed three-term estimate and the SM51 half bound from the actual
lapse equation. Named predecessor hypotheses retain every conclusion
clause. Both W instances, not an assumed edge estimate, supply the
outgoing term and the matching bottom jets. -/
theorem p5impDa2_and_differenceImproveA2_of_inputs
    (n k : ℕ) (Λ κ C_H C_PA Clow Cdu Ctop C_D Cw Mw η₄ : ℝ)
    (hCH : 0 ≤ C_H) (hlow : 0 ≤ Clow) (hdu : 0 ≤ Cdu)
    (htop : 0 ≤ Ctop) (hCD : 0 ≤ C_D) (hCw : 0 ≤ Cw) (hη₄ : 0 < η₄) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (a₀ a ε T t χ η₁ η₂ η₃ : ℝ) (B : Set (ℝ × ℝ))
      (Ωb rb φb Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ),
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
    (∀ u ∈ Icc a₀ (-ε), ∀ j ≤ k-1,
      |partialU B ((partialV B)^[j] φb) (u,0)| ≤ C_H*|u|^((j:ℝ)*w-1)) →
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
    (hPointwiseDvPhiLowε : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] φε) (u,V)-((partialV B)^[i] φb) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)) →
    (hPointwiseDuPhiδ : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU D ((partialV D)^[i] φδ) (u,V)-partialU B ((partialV B)^[i] φb) (u,0)| ≤
        Cdu*V*|u|^(((i:ℝ)+1)*w-1)) →
    (hPointwiseDvkPhiε : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV (Icc a₀ (-ε)) D k φε (u,V)+
        partialU D rε (u,V)/rε (u,V)*((partialV D)^[k] φε) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w-1) ∧
      |((partialV D)^[k] φε) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w)) →
    (hP5IMPWδ : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ωδ p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (Ωb p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
      |((partialV D)^[i+1] rδ) (u,V)-((partialV B)^[i+1] rb) (u,0)| ≤
        Mw*V*|u|^(((i:ℝ)+2)*w+1)) →
    (hP5IMPWε : ∀ u ∈ Icc a₀ (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ωε p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (Ωb p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
      |((partialV D)^[i+1] rε) (u,V)-((partialV B)^[i+1] rb) (u,0)| ≤
        Mw*V*|u|^(((i:ℝ)+2)*w+1)) →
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
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i] Δℓ) (u,V)| ≤
        K*(V*ε^(((i:ℝ)+1)*w)+ε^χ*V^2*|u|^(((i:ℝ)+1)*w)+
          ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄))) ∧
    (K*(|a₀|^(2*(w-χ-η₄))+|a₀|^(η₄-η₃)+|a₀|^(w-χ-η₂)+
      |a₀|^(η₄-η₂)+|a₀|^(η₂-η₁)+|a₀|^w) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i] Δℓ) (u,V)| ≤ (1/2:ℝ)*ε^χ*V*|u|^((i:ℝ)*w+η₂)) := by
  let P := C_H+Clow+Ctop
  let Q := C_H+Cdu
  let N := (2:ℝ)^k*(Q/η₄+P)+|Λ|/2*C_D
  let M := 2*Cw+N+1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨2*M,by positivity,?_⟩
  intro a₀ a ε T t χ η₁ η₂ η₃ B Ωb rb φb Ωδ rδ φδ Ωε rε φε
    hε ha₀ ha₀1 hT hT1 ha ht hχ hη₁ hη₁₂ hη₂₄ hη₃ hη₃₄ hη₄w
  dsimp only
  intro hsδ hsε h3 h4 hpaδ hpaε hlowε hduδ htopε hWδ hWε hboot hpre
  let D := Icc a₀ (-ε) ×ˢ Icc 0 T
  let w := Elem.b0c n^2+1
  let Φ := fun p => φδ p-φε p
  let Δℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
  have hk := hsδ.1
  have hD := hsδ.2.1
  have hw : 1 ≤ w := by dsimp [w]; nlinarith [sq_nonneg (Elem.b0c n)]
  have huQ (u : ℝ) (hu : u ∈ Icc a (-ε)) : u ∈ Icc a₀ (-ε) := ⟨ha.1.trans hu.1,hu.2⟩
  have hVQ (V : ℝ) (hV : V ∈ Icc 0 t) : V ∈ Icc 0 T := ⟨hV.1,hV.2.trans ht.2⟩
  have hx (u : ℝ) (hu : u ∈ Icc a₀ (-ε)) : 0 < |u| ∧ |u| ≤ 1 ∧ |u| ≤ |a₀| := by
    have hu0 : u < 0 := hu.2.trans_lt (neg_neg_of_pos hε)
    have ha00 : a₀ < 0 := ha₀.trans (neg_neg_of_pos hε)
    refine ⟨abs_pos.mpr hu0.ne,?_,?_⟩ <;>
      rw [abs_of_neg hu0,abs_of_neg ha00] at * <;> linarith [hu.1]
  have hlogδ := hsδ.2.2.1.log (fun p hp => (hsδ.2.2.2.2.2.1 p hp).ne')
  have hlogε := hsε.2.2.1.log (fun p hp => (hsε.2.2.2.2.2.1 p hp).ne')
  have hrδ : ∀ p ∈ D, 0 < rδ p := fun p hp =>
    (div_pos (hx p.1 hp.1).1 (by norm_num)).trans_le (hpaδ p.1 hp.1 p.2 hp.2).2.2.1
  have hrε : ∀ p ∈ D, 0 < rε p := fun p hp =>
    (div_pos (hx p.1 hp.1).1 (by norm_num)).trans_le (hpaε p.1 hp.1 p.2 hp.2).2.2.1
  have hscalar : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV D)^[j] φε) (u,V)| ≤ P*|u|^((j:ℝ)*w) := by
    intro u hu V hV j hj hjk
    have huB := huQ u hu
    have hvB := hVQ V hV
    by_cases hje : j = k
    · subst j
      exact (htopε u huB V hvB).2.trans (by gcongr; dsimp [P]; linarith)
    · have hh := scalar_weight (hx u huB).1 (hx u huB).2.1 ⟨hV.1,hvB.2.trans hT1⟩
        (by linarith : 0 ≤ w) hlow (h3 u huB j hj hjk) (hlowε u huB V hvB j (by omega))
      exact hh.trans (by gcongr; dsimp [P]; linarith)
  have hmixed : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ j ≤ k-1,
      |partialU D ((partialV D)^[j] φδ) (u,V)| ≤ Q*|u|^((j:ℝ)*w-1) := by
    intro u hu V hV j hj
    exact scalar_mixed_weight (hx u (huQ u hu)).1 (hx u (huQ u hu)).2.1
      ⟨hV.1,(hVQ V hV).2.trans hT1⟩ (by linarith : 0 ≤ w) hdu
      (h4 u (huQ u hu) j hj) (hduδ u (huQ u hu) V (hVQ V hV) j hj)
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hbottom (i : ℕ) (hi : i ≤ k-1) (u : ℝ) (hu : u ∈ Icc a₀ (-ε)) :
      ((partialV D)^[i] (fun p => Real.log (Ωδ p))) (u,0) =
        ((partialV D)^[i] (fun p => Real.log (Ωε p))) (u,0) := by
    have hd := (hWδ u hu 0 hz i hi).1
    have he := (hWε u hu 0 hz i hi).1
    simp only [mul_zero,zero_mul] at hd he
    exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hd (abs_nonneg _)))).trans
      (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))).symm
  have hraw : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i] Δℓ) (u,V)| ≤
        M*(V*ε^(((i:ℝ)+1)*w)+ε^χ*V^2*|u|^(((i:ℝ)+1)*w)+
          ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄)) := by
    intro u hu V hV i hi
    have hV0 := hV.1
    have hEdge : |((partialV D)^[i] Δℓ) (-ε,V)| ≤ 2*Cw*V*ε^(((i:ℝ)+1)*w) := by
      rw [Cm232.normal_sub hD i (hlogδ.of_le (by exact_mod_cast (show i ≤ k by omega)))
        (hlogε.of_le (by exact_mod_cast (show i ≤ k by omega))) ⟨⟨ha₀.le,le_rfl⟩,hVQ V hV⟩]
      have hd := (hWδ (-ε) ⟨ha₀.le,le_rfl⟩ V (hVQ V hV) i hi).1
      have he := (hWε (-ε) ⟨ha₀.le,le_rfl⟩ V (hVQ V hV) i hi).1
      simp only [abs_neg,abs_of_pos hε] at hd he
      have hh := abs_sub
        (((partialV D)^[i] (fun p => Real.log (Ωδ p))) (-ε,V)-
          ((partialV B)^[i] (fun p => Real.log (Ωb p))) (-ε,0))
        (((partialV D)^[i] (fun p => Real.log (Ωε p))) (-ε,V)-
          ((partialV B)^[i] (fun p => Real.log (Ωb p))) (-ε,0))
      dsimp only
      rw [sub_sub_sub_cancel_right] at hh
      nlinarith
    have hbulk := difference_lapse_bulk_bound hε ha₀ ha₀1 hT ha ht hu hV hw
      (by linarith : 0 ≤ η₂) hη₃.le hη₄ hP hQ hCD hi hsδ hsε hrδ hrε
      hmixed hscalar
      (fun v hv j hj => (hboot u hu v hv j hj).2.2.1)
      (fun s hs j hj => (hboot s hs V hV j hj).2.2.2)
      (fun s hs v hv => (hpre s hs v hv i hi).2.1)
    have heq := lapse_difference_rectangle_increment ha₀ hT hsδ hsε hrδ hrε hi
      (hbottom i hi) (huQ u hu) (hVQ V hV)
    have hsXδ := (Bnc04b.auxiliarySources hsδ hrδ).2.1
    have hsXε := (Bnc04b.auxiliarySources hsε hrε).2.1
    have hiEq :
        (∫ s in u..(-ε), ∫ v in 0..V, ((partialV D)^[i]
          (fun p => Ode4.bn08LogSource Λ D Ωδ φδ p-Ode4.bn08LogSource Λ D Ωε φε p)) (s,v)) =
        ∫ s in u..(-ε), ∫ v in 0..V,
          ((partialV D)^[i] (Ode4.bn08LogSource Λ D Ωδ φδ)) (s,v)-
            ((partialV D)^[i] (Ode4.bn08LogSource Λ D Ωε φε)) (s,v) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hu.2] at hs
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hV.1] at hv
      dsimp only
      exact Cm232.normal_sub hD i (hsXδ.of_le (by exact_mod_cast hi))
        (hsXε.of_le (by exact_mod_cast hi))
        ⟨⟨ha.1.trans (hu.1.trans hs.1),hs.2⟩,hv.1,hv.2.trans ((hVQ V hV).2)⟩
    dsimp only at heq
    rw [hiEq] at heq
    rw [heq]
    have hcoef : (2:ℝ)^i*(Q/η₄+P)+|Λ|/2*C_D ≤ N := by
      dsimp only [N]
      have hpow : (2:ℝ)^i ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) (by omega)
      exact add_le_add (mul_le_mul_of_nonneg_right hpow
        (show 0 ≤ Q/η₄+P by positivity)) le_rfl
    have hN_M : N ≤ M := by dsimp [M]; linarith
    have hEdge_M : 2*Cw ≤ M := by dsimp [M]; linarith
    have hh := (abs_sub _ _).trans (add_le_add hEdge hbulk)
    apply hh.trans
    have hb : ε^χ*(V^2*|u|^(((i:ℝ)+1)*w)+V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄)) ≥ 0 := by positivity
    have he : V*ε^(((i:ℝ)+1)*w) ≥ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_right (hcoef.trans hN_M) hb
    have hme := mul_le_mul_of_nonneg_right hEdge_M he
    nlinarith
  constructor
  · intro u hu V hV i hi
    exact (hraw u hu V hV i hi).trans (mul_le_mul_of_nonneg_right
      (by linarith : M ≤ 2*M) (by have hV0 := hV.1; positivity))
  · intro hsmall u hu V hV i hi
    have hεu : ε ≤ |u| := by rw [abs_of_neg (by linarith [hu.2] : u < 0)]; linarith [hu.2]
    exact difference_lapse_sm51 hM.le hε hεu (hx u (huQ u hu)).1
      (hx u (huQ u hu)).2.2 ha₀1 ⟨hV.1,(hVQ V hV).2.trans hT1⟩
      (by linarith : 0 ≤ w) hχ.le (by linarith : 0 ≤ η₂) (by linarith) hη₂₄.le
      hsmall (hraw u hu V hV i hi)

end CriticalCollapse.ExtOwnerB
