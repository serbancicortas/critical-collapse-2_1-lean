module

public import CriticalCollapse.Proofs.C3Fwd.ClosedBootstrap
public import CriticalCollapse.Proofs.C3Fwd.UniformFamilyTop
public import CriticalCollapse.Proofs.ExtOwnerC.HigherPureComplete

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set P51x289 ExtOwnerC

/-- Graph node P53G-DTOP (P52-GAPS L219–225): the actual top scalar
difference estimate. Strong PSI discharges the outgoing edge without an
extra exponent hypothesis. The coefficient precedes all five difference
exponents, both parameters and every common rectangle. -/
theorem p53gDtop
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C : ℝ, 0 < C ∧ ∀ χ η₁ η₂ η₃ η₄ : ℝ,
    0 < χ → 0 < η₃ → η₃ < η₁ → η₁ < η₂ → η₂ < η₄ → η₄ < Elem.b0c n^2+1-χ →
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a δ ε T : ℝ, 0 < δ → δ < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    ∀ p ∈ D,
      |((partialV D)^[k] (fun q => F.scalar δ q-F.scalar ε q)) p| ≤
        C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁) := by
  obtain ⟨Cpre,hpre,hpack⟩ := p53g_closed_bootstrap_uniform n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨C,Ut,Vt,hC,hUt,hUt1,hVt,hVt1,htop⟩ :=
    p53g_family_top_uniform n k hn hk Λ κ C_H Cpre hΛ hκ hCH (by linarith)
  refine ⟨C,hC,?_⟩
  intro χ η₁ η₂ η₃ η₄ hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨Ub,Vb,hUb,hUb1,hVb,hVb1,hboot⟩ := hpack χ η₁ η₂ η₃ η₄ hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨min Ub Ut,min Vb Vt,lt_min hUb hUt,(min_le_left _ _).trans hUb1,
    lt_min hVb hVt,(min_le_left _ _).trans hVb1,?_⟩
  intro a δ ε T hδ hδε hεin haU hT hTV B F
  dsimp only
  have hb := hboot a δ ε T hδ hδε hεin (haU.trans (min_le_left _ _)) hT
    (hTV.trans (min_le_left _ _)) B F
  have ht := htop η₁ η₂ η₃ η₄ (by linarith) (by linarith) (by linarith)
    a δ ε T χ hδ hδε hεin (haU.trans (min_le_right _ _)) hT
    (hTV.trans (min_le_right _ _)) (by linarith) B F hb.2.1
  exact fun p hp => (ht p hp).2.2

/-- Graph node P53G-DHO (P52-GAPS L227–243): both top log-lapse/radius
difference estimates and the entire source binomial integrand estimate.
All predecessors are supplied on the same actual family and rectangle.
The top lapse edge is V-free. The coefficient precedes every difference
exponent, domain and family parameter. -/
theorem p53gDho
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C : ℝ, 0 < C ∧ ∀ χ η₁ η₂ η₃ η₄ : ℝ,
    0 < χ → 0 < η₃ → η₃ < η₁ → η₁ < η₂ → η₂ < η₄ → η₄ < Elem.b0c n^2+1-χ →
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a δ ε T : ℝ, 0 < δ → δ < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    let I := Icc a (-ε)
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let L := fun p => F.lapse δ p-F.lapse ε p
    let ℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    ∀ p ∈ D,
      |((partialV D)^[k] ℓ) p| ≤ C*ε^χ*|p.1|^((k:ℝ)*w-χ) ∧
      |((partialV D)^[k+1] (fun q => F.radius δ q-F.radius ε q)) p| ≤
        C*ε^χ*|p.1|^(((k:ℝ)+1)*w+1-χ) ∧
      |(∑ j ∈ Finset.range k, (Nat.choose (k-1) j:ℝ)*
        (Cm232.mixedV I D j (F.scalar δ) p*((partialV D)^[k-j] Φ) p+
         Cm232.mixedV I D j Φ p*((partialV D)^[k-j] (F.scalar ε)) p))-
        (Λ/2)*((partialV D)^[k-1] L) p| ≤ C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁-1) := by
  obtain ⟨C_PRE,hPRE,hpack⟩ := p53g_closed_bootstrap_uniform n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Cdu,Ud,Vd,hCdu,hUd,hUd1,hVd,hVd1,hdu⟩ :=
    p53g_family_du_uniform n k hn hk Λ κ C_H C_PRE hΛ hκ hCH (by linarith)
  obtain ⟨Cdv,Ut,Vt,hCdv,hUt,hUt1,hVt,hVt1,htop⟩ :=
    p53g_family_top_uniform n k hn hk Λ κ C_H C_PRE hΛ hκ hCH (by linarith)
  obtain ⟨M,Uh,Vh,hM,hUh,_hUh1,hVh,_hVh1,hhigh⟩ :=
    exteriorAuxiliaryFamily_highBounds n k hn hk Λ κ C_H hΛ hκ hCH
  let B₀ := 1+2*M+C_PRE+Cdu+Cdv
  have hB₀ : 1 ≤ B₀ := by dsimp [B₀]; linarith only [hM,hPRE,hCdu,hCdv]
  have hMB : M ≤ B₀ := by dsimp [B₀]; linarith only [hM,hPRE,hCdu,hCdv]
  have h2MB : 2*M ≤ B₀ := by dsimp [B₀]; linarith only [hM,hPRE,hCdu,hCdv]
  have hPB : C_PRE ≤ B₀ := by dsimp [B₀]; linarith only [hM,hPRE,hCdu,hCdv]
  have hduB : Cdu ≤ B₀ := by dsimp [B₀]; linarith only [hM,hPRE,hCdu,hCdv]
  have hdvB : Cdv ≤ B₀ := by dsimp [B₀]; linarith only [hM,hPRE,hCdu,hCdv]
  let S₀ := (2:ℝ)^k*B₀^2+|Λ| *B₀/2
  let L₀ := S₀+B₀
  have hS₀ : 0 ≤ S₀ := by dsimp [S₀]; positivity
  have hL₀ : 0 ≤ L₀ := add_nonneg hS₀ (zero_le_one.trans hB₀)
  let B₁ := 1+B₀+L₀
  have hB₁ : 1 ≤ B₁ := (le_add_of_nonneg_right (zero_le_one.trans hB₀)).trans (le_add_of_nonneg_right hL₀)
  have hB₀₁ : B₀ ≤ B₁ := (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)).trans (le_add_of_nonneg_right hL₀)
  have hL₀₁ : L₀ ≤ B₁ := le_add_of_nonneg_left (add_nonneg zero_le_one (zero_le_one.trans hB₀))
  let R₀ := (2:ℝ)^k*(B₁^2+B₁*((2:ℝ)^k*B₁^2))
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  let C := 1+L₀+R₀
  have hC : 0 < C := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one hL₀) hR₀
  have hLC : L₀ ≤ C := (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num)).trans (le_add_of_nonneg_right hR₀)
  have hSC : S₀ ≤ C := (le_add_of_nonneg_right (zero_le_one.trans hB₀)).trans hLC
  have hRC : R₀ ≤ C := le_add_of_nonneg_left (add_nonneg zero_le_one hL₀)
  refine ⟨C,hC,?_⟩
  intro χ η₁ η₂ η₃ η₄ hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨Ub,Vb,hUb,hUb1,hVb,hVb1,hboot⟩ := hpack χ η₁ η₂ η₃ η₄ hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  let Uq := min Ud Ut
  let Vq := min Vd Vt
  let U := min Ub (min Uq Uh)
  let Vstar := min Vb (min Vq Vh)
  refine ⟨U,Vstar,lt_min hUb (lt_min (lt_min hUd hUt) hUh),(min_le_left _ _).trans hUb1,
    lt_min hVb (lt_min (lt_min hVd hVt) hVh),(min_le_left _ _).trans hVb1,?_⟩
  intro a δ ε T hδ hδε hεin haU hT hTV B F
  dsimp only
  have haUb : |a| ≤ Ub := haU.trans (min_le_left _ _)
  have haUq : |a| ≤ Uq := haU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haUh : |a| ≤ Uh := haU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTVb : T ≤ Vb := hTV.trans (min_le_left _ _)
  have hTVq : T ≤ Vq := hTV.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTVh : T ≤ Vh := hTV.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha1 : |a| ≤ 1 := (haUb.trans hUb1).trans (by norm_num : (1/2:ℝ) ≤ 1)
  have hT1 : T ≤ 1 := hTVb.trans hVb1
  have hb := hboot a δ ε T hδ hδε hεin haUb hT hTVb B F
  have hd := hdu η₁ η₂ η₃ η₄ (by linarith) a δ ε T χ hδ hδε hεin
    (haUq.trans (min_le_left _ _)) hT (hTVq.trans (min_le_left _ _)) B F hb.2.1
  have ht := htop η₁ η₂ η₃ η₄ (by linarith) (by linarith) (by linarith)
    a δ ε T χ hδ hδε hεin (haUq.trans (min_le_right _ _)) hT
    (hTVq.trans (min_le_right _ _)) (by linarith) B F hb.2.1
  exact higherPure_of_family_estimates n k hk Λ κ C_H a δ ε T χ η₁ η₂ η₃ η₄
    hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄ hδ hδε hεin ha1 hT hT1 B F
    C_PRE Cdu Cdv M hPRE hCdu hCdv hM
    hb ⟨hb.2.2,hd,ht⟩
    (hhigh a δ ε T hδ hδε.le hεin haUh hT hTVh B F)
    (hhigh a ε ε T (hδ.trans hδε) le_rfl hεin haUh hT hTVh B F)

end CriticalCollapse.C3Fwd
