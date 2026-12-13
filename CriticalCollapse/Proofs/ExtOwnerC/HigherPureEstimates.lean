module

public import CriticalCollapse.Proofs.ExtOwnerC.PointwiseComplete
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyHighBounds
public import CriticalCollapse.Proofs.C3Fwd.DhoLapseSource
public import CriticalCollapse.Proofs.C3Fwd.DhoRadiusSource
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceLapseSource

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Analytic assembly of the three highest normal rates from the complete
bootstrap, pointwise and absolute coefficient estimates on one rectangle. -/
theorem higherPure_of_family_estimates
    (n k : ℕ) (hk : 2 ≤ k) (Λ κ C_H a δ ε T χ η₁ η₂ η₃ η₄ : ℝ)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ)
    (hδ : 0 < δ) (hδε : δ < ε) (hεin : ε < -a) (ha1 : |a| ≤ 1)
    (hT : 0 < T) (hT1 : T ≤ 1)
    (B : ExteriorBackground k n Λ κ C_H a) (F : ExteriorAuxiliaryFamily B T)
    (C_PRE Cdu Cdv M : ℝ) (hPRE : 1 ≤ C_PRE) (hCdu : 0 < Cdu)
    (hCdv : 0 < Cdv) (hM : 1 ≤ M) :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let I := Icc a (-ε)
    let w := Elem.b0c n^2+1
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    let R := fun p => F.radius δ p-F.radius ε p
    let ℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
    let L := fun p => F.lapse δ p-F.lapse ε p
    let FF := Cm232.differenceForcing D (F.radius δ) (F.radius ε) (F.scalar ε)
    (hboot :
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i+1] R) (u,V)| ≤ (1/2)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] ℓ) (u,V)| ≤ (1/2)*ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
        incomingDifferenceEnergy D Φ a ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
        outgoingDifferenceEnergy D Φ ε i u V ≤ (1/2)*ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] ℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] FF) (u,V)| ≤ C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) (u,V)| ≤ ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄))) →
    (hpw :
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) (u,V)| ≤ ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |partialU D ((partialV D)^[i] Φ) (u,V)| ≤ Cdu*ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄-1)) ∧
    (∀ p ∈ D,
      |2*Cm232.mixedV (Icc a (-ε)) D k Φ p+
        partialU D (fun q => Real.log ((F.radius δ) q)) p*((partialV D)^[k] Φ) p| ≤
          Cdv*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁-1) ∧
      |((partialV D)^[k] Φ) p| ≤
        2*|((partialV (Icc a (-δ) ×ˢ Icc 0 T))^[k] (F.scalar δ)) (-ε,p.2)-
          ((partialV B.domain)^[k] B.scalar) (-ε,0)|+Cdv*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁) ∧
      |((partialV D)^[k] Φ) p| ≤ Cdv*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁))) →
    (hd :
    ∀ p ∈ D,
      |p.1|/4 ≤ F.radius δ p ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun q => Real.log (F.lapse δ q))) p| ≤ M*|p.1|^((j:ℝ)*w)) ∧
      (∀ j ≤ k, |((partialV D)^[j] (F.radius δ)) p| ≤ M*|p.1|^((j:ℝ)*w+1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (F.scalar δ)) p| ≤ M*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, j+1 ≤ k → |partialU D ((partialV D)^[j] (F.scalar δ)) p| ≤ M*|p.1|^((j:ℝ)*w-1))) →
    (he :
    ∀ p ∈ D,
      |p.1|/4 ≤ F.radius ε p ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV D)^[j] (fun q => Real.log (F.lapse ε q))) p| ≤ M*|p.1|^((j:ℝ)*w)) ∧
      (∀ j ≤ k, |((partialV D)^[j] (F.radius ε)) p| ≤ M*|p.1|^((j:ℝ)*w+1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (F.scalar ε)) p| ≤ M*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, j+1 ≤ k → |partialU D ((partialV D)^[j] (F.scalar ε)) p| ≤ M*|p.1|^((j:ℝ)*w-1))) →
    let B₀ := 1+2*M+C_PRE+Cdu+Cdv
    let S₀ := (2:ℝ)^k*B₀^2+|Λ| *B₀/2
    let L₀ := S₀+B₀
    let B₁ := 1+B₀+L₀
    let R₀ := (2:ℝ)^k*(B₁^2+B₁*((2:ℝ)^k*B₁^2))
    let C := 1+L₀+R₀
    ∀ p ∈ D,
      |((partialV D)^[k] ℓ) p| ≤ C*ε^χ*|p.1|^((k:ℝ)*w-χ) ∧
      |((partialV D)^[k+1] (fun q => F.radius δ q-F.radius ε q)) p| ≤
        C*ε^χ*|p.1|^(((k:ℝ)+1)*w+1-χ) ∧
      |(∑ j ∈ Finset.range k, (Nat.choose (k-1) j:ℝ)*
        (Cm232.mixedV I D j (F.scalar δ) p*((partialV D)^[k-j] Φ) p+
         Cm232.mixedV I D j Φ p*((partialV D)^[k-j] (F.scalar ε)) p))-
        (Λ/2)*((partialV D)^[k-1] L) p| ≤ C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁-1) := by
  dsimp only
  intro hboot hpw hd he
  have hη₁ : 0 < η₁ := hη₃.trans hη₃₁
  have hη₁₄ : η₁ ≤ η₄ := (hη₁₂.trans hη₂₄).le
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
  have hε : 0 < ε := hδ.trans hδε
  have ha : a < -ε := by linarith only [hεin]
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let I := Icc a (-ε)
  let w := Elem.b0c n^2+1
  let Φ := fun p => F.scalar δ p-F.scalar ε p
  let L := fun p => F.lapse δ p-F.lapse ε p
  let ℓ := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
  have hw : 1 ≤ w := by dsimp [w]; linarith only [sq_nonneg (Elem.b0c n)]
  have hb := hboot.2.1
  have hsε := F.solution ε hε hεin
  have hsorig := F.solution δ hδ (hδε.trans hεin)
  have hsub : D ⊆ exteriorAux a δ T := prod_mono (Icc_subset_Icc le_rfl (by linarith only [hδε])) Subset.rfl
  have hsδ := Model2.isDoubleNullSolution_mono hsorig hsub hsε.2.1
  have hrδ := fun p hp => F.radius_pos δ hδ (hδε.trans hεin) p (hsub hp)
  have hrε := F.radius_pos ε hε hεin
  have hlogδ := hsδ.2.2.1.log (fun p hp => (hsδ.2.2.2.2.2.1 p hp).ne')
  have hlogε := hsε.2.2.1.log (fun p hp => (hsε.2.2.2.2.2.1 p hp).ne')
  have hregΦ := hsδ.2.2.2.2.1.sub hsε.2.2.2.2.1
  have hn (N j : ℕ) (f g : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ N f D) (hg : ContDiffOn ℝ N g D)
      (hj : j ≤ N) (p : ℝ × ℝ) (hp : p ∈ D) :
      ((partialV D)^[j] (fun q => f q-g q)) p =
        ((partialV D)^[j] f) p-((partialV D)^[j] g) p :=
    Cm232.normal_sub hsε.2.1 j (hf.of_le (by exact_mod_cast hj)) (hg.of_le (by exact_mod_cast hj)) hp
  have hm (j : ℕ) (hj : j+1 ≤ k) (p : ℝ × ℝ) (hp : p ∈ D) :
      partialU D ((partialV D)^[j] Φ) p =
        partialU D ((partialV D)^[j] (F.scalar δ)) p-partialU D ((partialV D)^[j] (F.scalar ε)) p := by
    rw [Calc.partialU_congr (fun q hq => hn k j _ _ hsδ.2.2.2.2.1 hsε.2.2.2.2.1 (by omega) q hq) hp]
    exact DoubleNull.partialU_sub (hsε.2.1 p hp)
      ((Calc.contDiffOn_iterate_partialV hsε.2.1 j 1 (hsδ.2.2.2.2.1.of_le (by exact_mod_cast (by omega : 1+j ≤ k)))).differentiableOn one_ne_zero p hp)
      ((Calc.contDiffOn_iterate_partialV hsε.2.1 j 1 (hsε.2.2.2.2.1.of_le (by exact_mod_cast (by omega : 1+j ≤ k)))).differentiableOn one_ne_zero p hp)
  have hks : k-1+1 = k := by omega
  have hks2 : k-1+2 = k+1 := by omega
  have hkc : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast hks
  have hkc2 : ((k-1:ℕ):ℝ)+2 = (k:ℝ)+1 := by linarith only [hkc]
  have hδ' : IsDoubleNullSolution (k-1+1) Λ D (F.lapse δ) (F.radius δ) (F.scalar δ) := by simpa only [hks] using hsδ
  have hε' : IsDoubleNullSolution (k-1+1) Λ D (F.lapse ε) (F.radius ε) (F.scalar ε) := by simpa only [hks,D,exteriorAux] using hsε
  have grow {z c d v : ℝ} (hz : |z| ≤ c*v) (hc : c ≤ d) (hv : 0 ≤ v) : |z| ≤ d*v :=
    hz.trans (mul_le_mul_of_nonneg_right hc hv)
  have hmixδ (p : ℝ × ℝ) (hp : p ∈ D) (j : ℕ) (hj : j ≤ k-1) :
      |partialU D ((partialV D)^[j] (F.scalar δ)) p| ≤ B₀*|p.1|^((j:ℝ)*w-1) :=
    grow ((hd p hp).2.2.2.2 j (by omega)) hMB (by positivity)
  have hmixε (p : ℝ × ℝ) (hp : p ∈ D) (j : ℕ) (hj : j ≤ k-1) :
      |partialU D ((partialV D)^[j] (F.scalar ε)) p| ≤ B₀*|p.1|^((j:ℝ)*w-1) :=
    grow ((he p hp).2.2.2.2 j (by omega)) hMB (by positivity)
  have hpureδ (p : ℝ × ℝ) (hp : p ∈ D) (j : ℕ) (hj : j ≤ k-1) :
      |((partialV D)^[j+1] (F.scalar δ)) p| ≤ B₀*|p.1|^(((j:ℝ)+1)*w) := by
    simpa only [Nat.cast_add,Nat.cast_one] using grow ((hd p hp).2.2.2.1 (j+1) (by omega) (by omega)) hMB (by positivity)
  have hpureε (p : ℝ × ℝ) (hp : p ∈ D) (j : ℕ) (hj : j ≤ k-1) :
      |((partialV D)^[j+1] (F.scalar ε)) p| ≤ B₀*|p.1|^(((j:ℝ)+1)*w) := by
    simpa only [Nat.cast_add,Nat.cast_one] using grow ((he p hp).2.2.2.1 (j+1) (by omega) (by omega)) hMB (by positivity)
  have hdu (p : ℝ × ℝ) (hp : p ∈ D) (j : ℕ) (hj : j ≤ k-1) :
      |partialU D ((partialV D)^[j] (F.scalar δ)) p-partialU D ((partialV D)^[j] (F.scalar ε)) p| ≤
        B₀*ε^χ*p.2^(3/2:ℝ)*|p.1|^((j:ℝ)*w+η₄-1) := by
    rw [← hm j (by omega) p hp]
    have hh := hpw.2.1 p.1 hp.1 p.2 hp.2 j (by omega)
    have hV0 : 0 ≤ p.2 := hp.2.1
    exact hh.trans (by gcongr)
  have hdv (p : ℝ × ℝ) (hp : p ∈ D) (j : ℕ) (hj : j+1 < k) :
      |((partialV D)^[j+1] (F.scalar δ)) p-((partialV D)^[j+1] (F.scalar ε)) p| ≤
        B₀*ε^χ*p.2^(3/2:ℝ)*|p.1|^(((j:ℝ)+1)*w+η₄) := by
    rw [← hn k (j+1) _ _ hsδ.2.2.2.2.1 hsε.2.2.2.2.1 (by omega) p hp]
    have hh := hpw.1 p.1 hp.1 p.2 hp.2 (j+1) (by omega)
    simp only [Nat.cast_add,Nat.cast_one] at hh
    have hV0 : 0 ≤ p.2 := hp.2.1
    have hcoeff := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₀ (Real.rpow_nonneg hε.le χ))
        (Real.rpow_nonneg hV0 (3/2:ℝ))) (Real.rpow_nonneg (abs_nonneg p.1) (((j:ℝ)+1)*w+η₄))
    exact hh.trans (by simpa only [one_mul] using hcoeff)
  have htop (p : ℝ × ℝ) (hp : p ∈ D) :
      |((partialV D)^[k] (F.scalar δ)) p-((partialV D)^[k] (F.scalar ε)) p| ≤ B₀*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁) := by
    rw [← hn k k _ _ hsδ.2.2.2.2.1 hsε.2.2.2.2.1 le_rfl p hp]
    have hV0 : 0 ≤ p.2 := hp.2.1
    exact (hpw.2.2 p hp).2.2.trans (by gcongr)
  have hΩ (p : ℝ × ℝ) (hp : p ∈ D) :
      |((partialV D)^[k-1] (F.lapse δ)) p-((partialV D)^[k-1] (F.lapse ε)) p| ≤
        B₀*ε^χ*p.2*|p.1|^(((k-1:ℕ):ℝ)*w+(w-1)+η₂) := by
    rw [← hn k (k-1) _ _ hsδ.2.2.1 hsε.2.2.1 (by omega) p hp]
    have hV0 : 0 ≤ p.2 := hp.2.1
    exact ((hb p.1 hp.1 p.2 hp.2 (k-1) (by omega)).2.2.2.2.2.1).trans (by gcongr)
  have hedge (V : ℝ) (hV : V ∈ Icc 0 T) : |((partialV D)^[k] ℓ) (-ε,V)| ≤ B₀*ε^((k:ℝ)*w) := by
    have hp : (-ε,V) ∈ D := ⟨⟨ha.le,le_rfl⟩,hV⟩
    rw [hn k k _ _ hlogδ hlogε le_rfl (-ε,V) hp]
    have hd' := (hd (-ε,V) hp).2.1 k (by omega) le_rfl
    have he' := (he (-ε,V) hp).2.1 k (by omega) le_rfl
    simp only [abs_neg,abs_of_pos hε] at hd' he'
    exact (abs_sub _ _).trans ((add_le_add hd' he').trans (by
      have hh := mul_le_mul_of_nonneg_right h2MB (show 0 ≤ ε^((k:ℝ)*w) by positivity)
      linarith only [hh]))
  have hLapse (p : ℝ × ℝ) (hp : p ∈ D) :
      |((partialV D)^[k] ℓ) p| ≤ L₀*ε^χ*|p.1|^((k:ℝ)*w-χ) ∧
      |((partialV D)^[k-1] (Ode4.bn08LogSource Λ D (F.lapse δ) (F.scalar δ))) p-
        ((partialV D)^[k-1] (Ode4.bn08LogSource Λ D (F.lapse ε) (F.scalar ε))) p| ≤
          S₀*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁-1) := by
    have hh := C3Fwd.p53gDho_lapse_from_source_rates hε hεin ha1 hT hT1 hp.1 hp.2
      (by linarith only [hB₀] : 0 ≤ B₀) hw hχ.le (by dsimp [w]; linarith only [hη₄,hη₂₄,hη₁₂,hη₁] : χ ≤ w) hη₁.le hη₁₂.le hη₁₄ hδ' hε' hrδ hrε
      (fun s hs => hmixδ (s,p.2) ⟨hs,hp.2⟩) (fun s hs => hmixε (s,p.2) ⟨hs,hp.2⟩)
      (fun s hs => hpureδ (s,p.2) ⟨hs,hp.2⟩) (fun s hs => hpureε (s,p.2) ⟨hs,hp.2⟩)
      (fun s hs => hdu (s,p.2) ⟨hs,hp.2⟩)
      (fun s hs j _hj hjtop => hdv (s,p.2) ⟨hs,hp.2⟩ j (by omega))
      (by simpa only [hks,hkc,D] using fun s hs => htop (s,p.2) ⟨hs,hp.2⟩)
      (fun s hs => hΩ (s,p.2) ⟨hs,hp.2⟩)
      (by simpa only [hks,hkc,D,ℓ] using hedge p.2 hp.2)
    simpa only [hks,hkc,S₀,L₀,D,ℓ] using hh
  intro p hp
  have hV0 : 0 ≤ p.2 := hp.2.1
  have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hε)).ne
  have hx1 : |p.1| ≤ 1 := by
    have hneg := hp.1.2.trans_lt (neg_neg_of_pos hε)
    rw [abs_of_neg hneg]
    have haa := ha1
    rw [abs_of_neg (ha.trans (neg_neg_of_pos hε))] at haa
    linarith only [hp.1.1,haa]
  have hR := C3Fwd.p53gDho_radius_from_source_rates (n := k-1) hT hp.2 (hp.2.2.trans hT1) hδ' hε'
    (fun v hv => ⟨hp.1,hv⟩) hB₁ hx hx1 hε
    (add_nonneg hη₁.le hχ.le) (add_nonneg (hη₁.le.trans hη₁₂.le) hχ.le) (add_nonneg (hη₁.le.trans hη₁₄) hχ.le) (zero_le_one.trans hw)
    (fun (j : ℕ) hj => by
      have hg := grow ((hd p hp).2.1 (j+1) (by omega) (by omega)) (hMB.trans hB₀₁) (by positivity)
      simpa only [Nat.cast_add,Nat.cast_one] using hg)
    (fun (j : ℕ) hj => by
      have hg := grow ((he p hp).2.1 (j+1) (by omega) (by omega)) (hMB.trans hB₀₁) (by positivity)
      simpa only [Nat.cast_add,Nat.cast_one] using hg)
    (fun j hj => grow ((hd p hp).2.2.1 j (by omega)) (hMB.trans hB₀₁) (by positivity))
    (fun j hj => grow ((he p hp).2.2.1 j (by omega)) (hMB.trans hB₀₁) (by positivity))
    (fun j hj => (hpureδ p hp j hj).trans (by gcongr))
    (fun j hj => (hpureε p hp j hj).trans (by gcongr))
    (by
      intro j hj
      rw [← hn k j _ _ hlogδ hlogε (by omega) p hp]
      exact (hb p.1 hp.1 p.2 hp.2 j (by omega)).2.1)
    (by
      rw [hks,← hn k k _ _ hlogδ hlogε le_rfl p hp]
      simpa only [hkc] using (hLapse p hp).1.trans (by gcongr))
    (by
      intro j hj
      rw [← hn (k+1) j _ _ hsδ.2.2.2.1 hsε.2.2.2.1 (by omega) p hp]
      exact (hb p.1 hp.1 p.2 hp.2 j (by omega)).2.2.2.2.1.trans (by gcongr; exact hPB.trans hB₀₁))
    (by
      rw [hks,← hn (k+1) k _ _ hsδ.2.2.2.1 hsε.2.2.2.1 (by omega) p hp]
      have hh := (hb p.1 hp.1 p.2 hp.2 (k-1) (by omega)).1
      simpa only [hks,hkc] using hh)
    (by
      intro j hj
      rw [← hn k j _ _ hsδ.2.2.2.2.1 hsε.2.2.2.2.1 (by omega) p hp]
      have hcoeff := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₁ (Real.rpow_nonneg hε.le χ))
          (Real.rpow_nonneg hV0 (3/2:ℝ))) (Real.rpow_nonneg (abs_nonneg p.1) ((j:ℝ)*w+η₄))
      exact (hpw.1 p.1 hp.1 p.2 hp.2 j (by omega)).trans (by simpa only [one_mul] using hcoeff))
    (by simpa only [hks,hkc] using (htop p hp).trans (by gcongr))
  have hR' : |((partialV D)^[k+1] (fun q => F.radius δ q-F.radius ε q)) p| ≤
      R₀*ε^χ*|p.1|^(((k:ℝ)+1)*w+1-χ) := by
    simpa only [hks,hks2,hkc,hkc2,R₀] using hR
  refine ⟨(hLapse p hp).1.trans (by gcongr),hR'.trans (by gcongr),?_⟩
  have heq := ExtOwnerB.difference_lapse_source_convolution (i := k-1) ha hT hsδ hsε le_rfl hp
  dsimp only at heq
  rw [hks] at heq
  have hsum : (∑ j ∈ Finset.range k, ((k-1).choose j:ℝ)*
      (partialU D ((partialV D)^[j] (F.scalar δ)) p*((partialV D)^[k-1-j+1] Φ) p+
        partialU D ((partialV D)^[j] Φ) p*((partialV D)^[k-1-j+1] (F.scalar ε)) p)) =
    ∑ j ∈ Finset.range k, ((k-1).choose j:ℝ)*
      (Cm232.mixedV I D j (F.scalar δ) p*((partialV D)^[k-j] Φ) p+
        Cm232.mixedV I D j Φ p*((partialV D)^[k-j] (F.scalar ε)) p) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j+1 ≤ k := by have := Finset.mem_range.mp hj; omega
    dsimp only [I,D]
    rw [show k-1-j+1 = k-j by omega,
      Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hsε.2.1 (hsδ.2.2.2.2.1.of_le (by exact_mod_cast hjk)) hp,
      Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hsε.2.1 (hregΦ.of_le (by exact_mod_cast hjk)) hp]
  dsimp only [D,I,Φ] at hsum
  rw [hsum] at heq
  have habs := congrArg abs heq
  rw [show -(∑ j ∈ Finset.range k, ((k-1).choose j:ℝ)*
      (Cm232.mixedV I D j (F.scalar δ) p*((partialV D)^[k-j] Φ) p+
        Cm232.mixedV I D j Φ p*((partialV D)^[k-j] (F.scalar ε)) p))+
      (Λ/2)*((partialV D)^[k-1] L) p = -((∑ j ∈ Finset.range k, ((k-1).choose j:ℝ)*
      (Cm232.mixedV I D j (F.scalar δ) p*((partialV D)^[k-j] Φ) p+
        Cm232.mixedV I D j Φ p*((partialV D)^[k-j] (F.scalar ε)) p))-
      (Λ/2)*((partialV D)^[k-1] L) p) by ring,abs_neg] at habs
  rw [← habs]
  exact (hLapse p hp).2.trans (by gcongr)

end CriticalCollapse.ExtOwnerC
