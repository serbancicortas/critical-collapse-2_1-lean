module

public import CriticalCollapse.Proofs.SealP52.CharacteristicTransport
public import CriticalCollapse.Proofs.SealP52.BackgroundMonotonicity
public import CriticalCollapse.Proofs.SealP52.EstimateTransport
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section4.ConeC0Minus

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.SealP52
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1985–1988):
the source auxiliary solution, with all quantitative clauses and constants
chosen before the background and epsilon. -/
theorem mainPropositionAuxiliaryExteriorRegion_proof (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (κ : ℝ) (hκ : 0 < κ) (C_H : ℝ) (hCH : 0 < C_H)
    (δ₁ δ₂ : ℝ) (hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂) :
    let c := Real.sqrt ((2 * (n : ℝ) - 1) / (2 * n))
    let α := alphaC c
    δ₂ < c ^ 2 + 1 →
    ∃ U > 0, ∃ Vstar > 0, ∃ C > 0,
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V0 ∈ Set.Ioc 0 Vstar,
      ∀ (Sminus : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        let lΩ : ℝ × ℝ → ℝ := fun q => Real.log (Ω2 q)
        (Sminus ⊆ {q : ℝ × ℝ | q.2 ≤ 0}) →
        coneC0Minus uIn ⊆ Sminus →
        (∀ u₁ ∈ Set.Ico uIn 0, ∃ δ > 0, Set.Icc uIn u₁ ×ˢ Set.Icc (-δ) 0 ⊆ Sminus) →
        IsDoubleNullSolution k Λ Sminus Ω2 r φ →
        (∀ u ∈ Set.Ico uIn 0,
          -- `phi on C0-` (L.1839)
          C_H⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ C_H * |Real.log (-u)| ∧
          C_H⁻¹ * |u|⁻¹ ≤ |partialU Sminus φ (u, 0)| ∧
          |partialU Sminus φ (u, 0)| ≤ C_H * |u|⁻¹ ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j] φ) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j - 1] (partialU Sminus (partialV Sminus φ))) (u, 0)| ≤
              C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
          -- `r on C0-` (L.1840)
          |r (u, 0) - -u / 2| ≤ C_H * |u| ^ (c ^ 2 + 2) ∧
          |partialU Sminus r (u, 0) + 1 / 2| ≤ C_H * |u| ^ (c ^ 2 + 1) ∧
          |partialV Sminus r (u, 0) - κ / 2 * |u| ^ (c ^ 2 + 2)| ≤
            C_H * (|κ / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
          -- `der r on C0-` (L.1841)
          (∀ i : ℕ, i ≤ k + 1 →
            |((partialV Sminus)^[i] r) (u, 0)| ≤ C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
          |partialU Sminus r (u, 0)| ≤ C_H ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
            |((partialV Sminus)^[i - 1] (partialU Sminus (partialV Sminus r))) (u, 0)| ≤
              C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
          -- `Omega on C0-` (L.1842)
          C_H⁻¹ * |u| ^ (c ^ 2) ≤ Ω2 (u, 0) ∧ Ω2 (u, 0) ≤ C_H * |u| ^ (c ^ 2) ∧
          |partialU Sminus Ω2 (u, 0)| ≤ C_H * |u| ^ (c ^ 2 - 1) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j] lΩ) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ k →
            |((partialV Sminus)^[j - 1] (partialU Sminus (partialV Sminus lΩ))) (u, 0)| ≤
              C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) →
        ∀ ε ∈ Set.Ioo 0 (-uIn),
        ∃ Ω2a ra φa : ℝ × ℝ → ℝ,
          let RExtEps := Set.Icc uIn (-ε) ×ˢ Set.Icc 0 V0
          let lΩa : ℝ × ℝ → ℝ := fun q => Real.log (Ω2a q)
          let lra : ℝ × ℝ → ℝ := fun q => Real.log (ra q)
          let ψa : ℝ × ℝ → ℝ := fun q =>
            φa q - ∑ j ∈ Finset.range (k + 1),
              q.2 ^ j / (Nat.factorial j : ℝ) * ((partialV Sminus)^[j] φ) (q.1, 0)
          let mixedPsi : ℕ → ℝ × ℝ → ℝ := fun m q =>
            derivWithin (fun u' => ((partialV RExtEps)^[m] ψa) (u', q.2))
              (Set.Icc uIn (-ε)) q.1
          let Fa : ℕ → ℝ × ℝ → ℝ := fun i q =>
            2 * mixedPsi (i + 1) q +
              (partialU RExtEps ra q / ra q) * ((partialV RExtEps)^[i + 1] ψa) q +
              (partialV RExtEps ra q / ra q) * mixedPsi i q +
              ∑ j ∈ Finset.Icc 1 i, (Nat.choose i j : ℝ) *
                (partialU RExtEps ((partialV RExtEps)^[j] lra) q *
                    ((partialV RExtEps)^[i - j + 1] ψa) q +
                  ((partialV RExtEps)^[j + 1] lra) q * mixedPsi (i - j) q)
          -- Existence and C^k regularity on R_{Ext,ε} (L.1987, L.2126)
          IsDoubleNullSolution k Λ RExtEps Ω2a ra φa ∧
          (∀ p ∈ RExtEps, 0 < ra p) ∧
          ContDiffOn ℝ (k - 1 : ℕ) (partialU RExtEps (partialV RExtEps φa)) RExtEps ∧
          ContDiffOn ℝ (k - 1 : ℕ) (partialU RExtEps (partialV RExtEps lΩa)) RExtEps ∧
          ContDiffOn ℝ k (partialU RExtEps (partialV RExtEps ra)) RExtEps ∧
          -- Definition 5.1 characteristic data on I_ε and N_ε (L.1950–1964)
          (∀ u ∈ Set.Icc uIn (-ε),
            ra (u, 0) = r (u, 0) ∧ Ω2a (u, 0) = Ω2 (u, 0) ∧ φa (u, 0) = φ (u, 0)) ∧
          (∀ V ∈ Set.Icc 0 V0,
            φa (-ε, V) = ∑ j ∈ Finset.range (k + 1),
              V ^ j / (Nat.factorial j : ℝ) * ((partialV Sminus)^[j] φ) (-ε, 0) ∧
            lΩa (-ε, V) = ∑ j ∈ Finset.range (k + 1),
              V ^ j / (Nat.factorial j : ℝ) * ((partialV Sminus)^[j] lΩ) (-ε, 0) ∧
            partialV RExtEps (partialV RExtEps ra) (-ε, V) =
              partialV RExtEps lΩa (-ε, V) * partialV RExtEps ra (-ε, V) -
                ra (-ε, V) * partialV RExtEps φa (-ε, V) ^ 2) ∧
          ra (-ε, 0) = r (-ε, 0) ∧
          partialV RExtEps ra (-ε, 0) = partialV Sminus r (-ε, 0) ∧
          -- Quantitative estimates in §§5.1.2–5.1.3 uniform in ε (L.1987–1988)
          ∀ p ∈ RExtEps,
            -- (A1 exterior)–(A4 exterior) (L.2048–2051), 0 ≤ i ≤ k - 1
            (∀ i : ℕ, i ≤ k - 1 →
              |((partialV RExtEps)^[i + 1] ra) p - ((partialV Sminus)^[i + 1] r) (p.1, 0)| ≤
                p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1) + 1 + δ₁) ∧
              |((partialV RExtEps)^[i] lΩa) p - ((partialV Sminus)^[i] lΩ) (p.1, 0)| ≤
                p.2 * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1) + δ₂) ∧
              (∫ u' in p.1..(-ε),
                  |u'| * partialU RExtEps ((partialV RExtEps)^[i] ψa) (u', p.2) ^ 2) ≤
                p.2 ^ 2 * |p.1| ^ (2 * ((i : ℝ) + 1) * (c ^ 2 + 1)) ∧
              (∫ V' in (0 : ℝ)..p.2, ((partialV RExtEps)^[i + 1] ψa) (p.1, V') ^ 2) +
                (∫ u' in p.1..(-ε), ∫ V' in (0 : ℝ)..p.2,
                  |u'|⁻¹ * ((partialV RExtEps)^[i + 1] ψa) (u', V') ^ 2) ≤
                p.2 ^ 2 * |p.1| ^ (2 * ((i : ℝ) + 1) * (c ^ 2 + 1))) ∧
            -- (preliminary aux 1) (L.2064)
            |partialV RExtEps ra p - κ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
              C * (|κ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
            |ra p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            -- (preliminary aux 2) (L.2065)
            (∀ i : ℕ, i ≤ k - 1 →
              |((partialV RExtEps)^[i + 1] ra) p| ≤
                C * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1) + 1) ∧
              |((partialV RExtEps)^[i] ra) p - ((partialV Sminus)^[i] r) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1) + 1))) ∧
            -- (preliminary aux 3) (L.2066)
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2a p ∧ Ω2a p ≤ C * |p.1| ^ (c ^ 2) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
              |((partialV RExtEps)^[j] lΩa) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            -- (preliminary aux 4) (L.2067)
            |partialU RExtEps ra p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            (∀ i : ℕ, i ≤ k - 1 →
              |partialU RExtEps ((partialV RExtEps)^[i] ra) p -
                  partialU Sminus ((partialV Sminus)^[i] r) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1)))) ∧
            -- (bound for F aux epsilon) (L.2071)
            (∀ i : ℕ, i ≤ k - 1 →
              |Fa i p| ≤ C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1) + δ₁ - 1))) ∧
            -- δ₁ = δ₂ = c² + 1 bounds asserted at L.2126
            (∀ i : ℕ, i ≤ k - 1 →
              |((partialV RExtEps)^[i + 1] ra) p - ((partialV Sminus)^[i + 1] r) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 2) * (c ^ 2 + 1) + 1)) ∧
              |((partialV RExtEps)^[i] lΩa) p - ((partialV Sminus)^[i] lΩ) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1))) ∧
              |Fa i p| ≤ C * (p.2 * |p.1| ^ (((i : ℝ) + 2) * (c ^ 2 + 1) - 1))) ∧
            -- (pointwise dV phi low exterior) (L.2133)
            (∀ i : ℕ, i ≤ k - 1 →
              |((partialV RExtEps)^[i] φa) p - ((partialV Sminus)^[i] φ) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1)))) ∧
            -- (pointwise du phi exterior) (L.2143)
            (∀ i : ℕ, i ≤ k - 1 →
              |partialU RExtEps ((partialV RExtEps)^[i] φa) p -
                  partialU Sminus ((partialV Sminus)^[i] φ) (p.1, 0)| ≤
                C * (p.2 * |p.1| ^ (((i : ℝ) + 1) * (c ^ 2 + 1) - 1))) ∧
            -- (pointwise dVk phi exterior) (L.2149)
            |((partialV RExtEps)^[k] φa) p| ≤ C * |p.1| ^ ((k : ℝ) * (c ^ 2 + 1)) ∧
            -- (pointwise dVk lapse exterior) (L.2154)
            |((partialV RExtEps)^[k] lΩa) p| ≤ C * |p.1| ^ ((k : ℝ) * (c ^ 2 + 1)) ∧
            -- (pointwise dVk r exterior) (L.2159)
            |((partialV RExtEps)^[k + 1] ra) p| ≤
              C * |p.1| ^ (((k : ℝ) + 1) * (c ^ 2 + 1) + 1) := by
  dsimp only
  intro hδ₂
  let w : ℝ := Elem.b0c n^2+1
  let H₀ : ℝ := max C_H 1
  let H : ℝ := H₀ * max (κ/2) 1
  have hH₀ : 0 < H₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hH : 0 < H := mul_pos hH₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hHle : H₀ ≤ H := by dsimp [H]; nlinarith [le_max_right (κ/2) 1]
  have hHκ : H₀*(κ/2) ≤ H := mul_le_mul_of_nonneg_left (le_max_left _ _) hH₀.le
  obtain ⟨Cw,Clow,Cdu,Ctop,Clapse,Cr,C_PA,U₀,Vstar,
    hCw,hlow,hdu,htop,hlapse,hr,hPA,hU₀,hU₀1,hV,hV1,howner⟩ :=
    auxiliaryExteriorRegion_positiveCoefficient n k hn hk Λ κ H δ₁ δ₂
      hΛ hκ hH hδ₁ hδ₁₂ hδ₂
  let U := min U₀ ((4*C_H)^(-(1/w)))
  let C := 1+C_PA+C_PA*(2/κ)+Cw+Clow+Cdu+Ctop+2*Clapse+Cr
  have hκterm : 0 < C_PA*(2/κ) := by positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCPA : C_PA ≤ C := by dsimp [C]; linarith
  have hCwC : Cw ≤ C := by dsimp [C]; linarith
  have hClowC : Clow ≤ C := by dsimp [C]; linarith
  have hCduC : Cdu ≤ C := by dsimp [C]; linarith
  have hCtopC : Ctop ≤ C := by dsimp [C]; linarith
  have hClapseC : 2*Clapse ≤ C := by dsimp [C]; linarith
  have hCrC : Cr ≤ C := by dsimp [C]; linarith
  have hCκ : C_PA ≤ C*(κ/2) := by
    have hc : C_PA*(2/κ) ≤ C := by dsimp [C]; linarith
    have he : (C_PA*(2/κ))*(κ/2) = C_PA := by field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine ⟨U,lt_min hU₀ (by positivity),Vstar,hV,C,hC,?_⟩
  intro uIn huIn V0 hV0 Sminus Ω2 r φ hpast hcone hcollar hs hbg ε hε
  have huIn0 : uIn < 0 := huIn.2
  have hab : uIn < -ε := by linarith [hε.2]
  have hε0 := hε.1
  have huU : |uIn| ≤ U := by rw [abs_of_neg huIn0]; linarith [huIn.1]
  have huU₀ : |uIn| ≤ U₀ := huU.trans (min_le_left _ _)
  have hin (u : ℝ) (hu : u ∈ Icc uIn (-ε)) : u ∈ Ico uIn 0 :=
    ⟨hu.1,by linarith [hu.2]⟩
  have hradpos (u : ℝ) (hu : u ∈ Icc uIn (-ε)) : 0 < r (u,0) := by
    have hu0 : u < 0 := (hin u hu).2
    have hule : |u| ≤ |uIn| := by rw [abs_of_neg hu0,abs_of_neg huIn0]; linarith [hu.1]
    have hsmall := P51x289.p51e3Rpos_cutoff hCH (by dsimp [w]; positivity : 0 < w)
      (abs_nonneg u) (hule.trans (huU.trans (min_le_right _ _)))
    have h5 := (hbg u (hin u hu)).2.2.2.2.2.2.1
    have h6 := (hbg u (hin u hu)).2.2.2.2.2.2.2.1
    have hw1 : Elem.b0c n^2+2 = w+1 := by dsimp [w]; ring
    simp only [neg_div,sub_neg_eq_add] at h5
    change |r (u,0)+u/2| ≤ C_H*|u|^(Elem.b0c n^2+2) at h5
    rw [hw1] at h5
    have hlo := (P51x289.p51e3Rpos_pointwise hu0 h5 h6 hsmall).1
    exact lt_of_lt_of_le (div_pos (abs_pos.mpr hu0.ne) (by norm_num)) hlo
  obtain ⟨S₀,hS₀,hsub₀⟩ := hcollar (-ε) ⟨hab.le,by linarith⟩
  obtain ⟨S,hS,hsub,hposB⟩ := positive_collar hab hS₀ hsub₀ hs.2.2.2.1.continuousOn hradpos
  have hbg' (u : ℝ) (hu : u ∈ Icc uIn (-ε)) :=
    backgroundBounds_max_one k C_H u (Elem.b0c n) (Elem.b0alpha n) κ hCH
      Sminus Ω2 r φ (hbg u (hin u hu))
  obtain ⟨⟨Ωb,rb,φb,hsolb,hsj,hsm,hrv,hruB,hrV,hrj,hrm,hlv,hlj⟩,hbΩ,hbr,hbφ⟩ := characteristicData_of_background hH₀ hκ hHle hHκ
    hε0 hε.2 hS hsub hposB hs hbg'
  dsimp only at hbΩ hbr hbφ
  subst Ωb rb φb
  let b : ExteriorCharacteristicData n k Λ κ H uIn ε S :=
    ⟨Ω2,r,φ,hsolb,hsj,hsm,hrv,hruB,hrV,hrj,hrm,hlv,hlj⟩
  obtain ⟨y,m,hy,hy0,hy1,hRm,hsol,hφ,hl,hrreg,hboot,hpre,hplow,hpdu,hptop,hplapse,hprad⟩ :=
    howner uIn ε V0 S hε0 hε.2 huU₀ hV0.1 hV0.2 hS b
  let Q := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let R := Icc uIn (-ε) ×ˢ Icc 0 V0
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (by linarith))
  have hD : m.domain = R := subset_antisymm m.sub hRm
  rw [hD] at hboot hpre hplow hpdu hptop hplapse hprad
  have hpos : ∀ p ∈ R, 0 < m.radius p := fun p hp => m.positive p (hRm hp) (by simp)
  obtain ⟨hφsrc,hlsrc,hrsrc,heφ,hel,her⟩ := Bnc04b.auxiliarySources hsol hpos
  have hlog : ContDiffOn ℝ k (fun p => Real.log (Ω2 p)) Sminus :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hj (N j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ N f Sminus)
      (hj : j ≤ N) (u : ℝ) (hu : u ∈ Icc uIn (-ε)) :
      ((partialV Q)^[j] f) (u,0) = ((partialV Sminus)^[j] f) (u,0) :=
    P51x289.normal_subset hsub hQ hs.2.1 j (hf.of_le (by exact_mod_cast hj))
      ⟨hu,by constructor <;> linarith⟩
  have hjr (j : ℕ) (hj' : j ≤ k+1) (u : ℝ) (hu : u ∈ Icc uIn (-ε)) := hj (k+1) j r hs.2.2.2.1 hj' u hu
  have hjφ (j : ℕ) (hj' : j ≤ k) (u : ℝ) (hu : u ∈ Icc uIn (-ε)) := hj k j φ hs.2.2.2.2.1 hj' u hu
  have hjl (j : ℕ) (hj' : j ≤ k) (u : ℝ) (hu : u ∈ Icc uIn (-ε)) := hj k j _ hlog hj' u hu
  have hjmix (N j : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ N f Sminus)
      (hj' : j+1 ≤ N) (u : ℝ) (hu : u ∈ Icc uIn (-ε)) :
      partialU Q ((partialV Q)^[j] f) (u,0) = partialU Sminus ((partialV Sminus)^[j] f) (u,0) :=
    P51x289.mixed_subset hsub hQ hs.2.1 j (hf.of_le (by exact_mod_cast hj'))
      ⟨hu,by constructor <;> linarith⟩
  let ψ := Ren227.renormalizedScalarField k Q b.scalar m.scalar
  let ψa : ℝ × ℝ → ℝ := fun p => m.scalar p - ∑ j ∈ Finset.range (k+1),
    p.2^j/(Nat.factorial j:ℝ)*((partialV Sminus)^[j] φ) (p.1,0)
  have hψ : EqOn ψ ψa R := by
    intro p hp
    dsimp [ψ,ψa,Ren227.renormalizedScalarField,Ode.taylorPoly]
    congr 1
    apply Finset.sum_congr rfl
    intro j hjmem
    rw [hjφ j (by have := Finset.mem_range.mp hjmem; omega) p.1 hp.1]
    ring
  have hf (i : ℕ) : EqOn (Cm232.renormalizedForcing (Icc uIn (-ε)) R m.radius ψ i)
      (Cm232.renormalizedForcing (Icc uIn (-ε)) R m.radius ψa i) R := forcing_congr hψ i
  have hTpoly (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ k f Sminus) (V : ℝ) :
      Ode.taylorPoly k (Data223.backgroundJet S ε f) V =
        ∑ j ∈ Finset.range (k+1), V^j/(Nat.factorial j:ℝ)*((partialV Sminus)^[j] f) (-ε,0) := by
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j hjmem
    have hjk : j ≤ k := by have := Finset.mem_range.mp hjmem; omega
    rw [Data223.backgroundJet_eq_partialV hab hS hQ (hf.mono hsub) hjk,
      hj k j f hf hjk (-ε) ⟨hab.le,le_rfl⟩]
    ring
  obtain ⟨htin,htout⟩ := Data223.auxiliaryDatum_traces (k := k) (S := S) (Ω2 := b.lapse) (φ := b.scalar) hy0
  have hinData : ∀ u ∈ Icc uIn (-ε),
      m.radius (u,0) = r (u,0) ∧ m.lapse (u,0) = Ω2 (u,0) ∧ m.scalar (u,0) = φ (u,0) := by
    intro u hu
    have hd : (u,0) ∈ Geom.dataR uIn (-ε) 0 V0 := Or.inr ⟨hu,by simp⟩
    have hl' := m.data.1 hd
    have hr' := m.data.2.1 hd
    have hφ' := m.data.2.2 hd
    dsimp only at hl' hr' hφ'
    rw [htin u] at hl' hr' hφ'
    dsimp [Data223.backgroundTrace] at hl' hr' hφ'
    rw [Real.exp_log (b.solution.2.2.2.2.2.1 (u,0) ⟨hu,by constructor <;> linarith⟩)] at hl'
    exact ⟨by exact hr',by exact hl',by exact hφ'⟩
  have houtData : ∀ V ∈ Icc 0 V0,
      m.scalar (-ε,V) = ∑ j ∈ Finset.range (k+1), V^j/(Nat.factorial j:ℝ)*((partialV Sminus)^[j] φ) (-ε,0) ∧
      Real.log (m.lapse (-ε,V)) = ∑ j ∈ Finset.range (k+1), V^j/(Nat.factorial j:ℝ)*((partialV Sminus)^[j] (fun p => Real.log (Ω2 p))) (-ε,0) ∧
      partialV R (partialV R m.radius) (-ε,V) =
        partialV R (fun p => Real.log (m.lapse p)) (-ε,V)*partialV R m.radius (-ε,V) -
          m.radius (-ε,V)*partialV R m.scalar (-ε,V)^2 := by
    intro V hV'
    have hd : (-ε,V) ∈ Geom.dataR uIn (-ε) 0 V0 := Or.inl ⟨by simp,hV'⟩
    have hl' := m.data.1 hd
    have hφ' := m.data.2.2 hd
    dsimp only at hl' hφ'
    rw [htout V] at hl' hφ'
    dsimp [Data223.outgoingTrace] at hl' hφ'
    rw [hTpoly φ hs.2.2.2.2.1] at hφ'
    have hl'' := congrArg Real.log hl'
    rw [Real.log_exp,hTpoly _ hlog] at hl''
    exact ⟨hφ',hl'',Bnc04b.auxiliaryRadius_constraint hsol (show (-ε,V) ∈ R from ⟨⟨hab.le,le_rfl⟩,hV'⟩)⟩
  have hcorner : partialV R m.radius (-ε,0) = partialV Sminus r (-ε,0) := by
    have ht := GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hV0.1) hsol.2.1
      (show -ε ∈ Icc uIn (-ε) from ⟨hab.le,le_rfl⟩) 1
      (hsol.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega))) 0 ⟨le_rfl,hV0.1.le⟩
    simp only [Function.iterate_one,iteratedDerivWithin_one] at ht
    have hytrace : EqOn (fun V => m.radius (-ε,V)) y (Icc 0 V0) := by
      intro V hV'
      have hh := m.data.2.1 (show (-ε,V) ∈ Geom.dataR uIn (-ε) 0 V0 from Or.inl ⟨by simp,hV'⟩)
      dsimp only at hh
      rw [htout V] at hh
      exact hh
    rw [ht,derivWithin_congr hytrace (hytrace ⟨le_rfl,hV0.1.le⟩),hy1,
      Data223.backgroundJet_eq_partialV hab hS hQ (hs.2.2.2.1.mono hsub) (by omega : 1 ≤ k+1)]
    simpa only [Function.iterate_one] using hjr 1 (by omega) (-ε) ⟨hab.le,le_rfl⟩
  refine ⟨m.lapse,m.radius,m.scalar,hsol,hpos,hφsrc.congr heφ,hlsrc.congr hel,
    hrsrc.congr her,hinData,houtData,(hinData (-ε) ⟨hab.le,le_rfl⟩).1,hcorner,?_⟩
  intro p hp
  have hu := hp.1
  have hV' := hp.2
  have hp2 : 0 ≤ p.2 := hV'.1
  obtain ⟨hpV,hpr,hrlo,hrhi,hpjet,hlap,hlogjet,hru,hmix,hF⟩ := hpre p.1 hu p.2 hV'
  have hw1 : Elem.b0c n^2+1+1 = Elem.b0c n^2+2 := by ring
  have hw0 : Elem.b0c n^2+1-1 = Elem.b0c n^2 := by ring
  simp only [hw1,hw0] at hpV hpr hlap
  have hslice : {v | (v,p.2) ∈ R} = Icc uIn (-ε) := by
    ext v
    simp only [R,mem_ofPred_eq,mem_prod,and_iff_left hV']
  have hup : ∀ {X Y A : ℝ}, A ≤ C → 0 ≤ X → Y ≤ A*X → Y ≤ C*X :=
    fun hAC hX hh => hh.trans (mul_le_mul_of_nonneg_right hAC hX)
  have hup2 : ∀ {X Z Y A : ℝ}, A ≤ C → 0 ≤ X → 0 ≤ Z → Y ≤ A*X*Z → Y ≤ C*(X*Z) := by
    intro X Z Y A hAC hX hZ hh
    simpa only [mul_assoc] using hh.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hX) hZ)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h1,h2,h3,h4⟩ := hboot.2.1 p.1 hu p.2 hV' i hi
    rw [hjr (i+1) (by omega) p.1 hu] at h1
    rw [hjl i (by omega) p.1 hu] at h2
    rw [(energies_congr hψ i hp).1] at h3
    rw [(energies_congr hψ i hp).2] at h4
    exact ⟨h1,h2,h3,h4⟩
  · have hh := hpV.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCκ (by positivity)) (by positivity))
    have hnon : 0 ≤ κ/2*|p.1|^(Elem.b0c n^2+2) := by positivity
    change |partialV R m.radius p-κ/2*|p.1|^(Elem.b0c n^2+2)| ≤
      C*(|κ/2*|p.1|^(Elem.b0c n^2+2)| * |p.1|^(2-Elem.b0alpha n))
    simpa only [abs_of_nonneg hnon,mul_assoc] using hh
  · change |m.radius p - -p.1/2| ≤ C*|p.1|^(Elem.b0c n^2+2)
    rw [neg_div,sub_neg_eq_add]
    exact hup hCPA (by positivity) hpr
  · intro i hi
    obtain ⟨h1,h2⟩ := hpjet i hi
    rw [hjr i (by omega) p.1 hu] at h2
    exact ⟨hup hCPA (by positivity) h1,by exact hup2 hCPA (by positivity) (by positivity) h2⟩
  · exact (mul_le_mul_of_nonneg_right
      (inv_le_inv₀ hC hPA |>.mpr hCPA) (by positivity)).trans hlap.1
  · exact hup hCPA (by positivity) hlap.2
  · intro j hj hjk
    exact hup hCPA (by positivity) (hlogjet j hj hjk)
  · exact hup hCPA (by positivity) hru
  · intro i hi
    have hh := hmix i hi
    rw [hjmix (k+1) i r hs.2.2.2.1 (by omega) p.1 hu] at hh
    exact hup2 hCPA (by positivity) (by positivity) hh
  · intro i hi
    have hh := hF i hi
    rw [hslice,hf i hp,forcing_formula] at hh
    exact hup2 hCPA (by positivity) (by positivity) hh
  · intro i hi
    obtain ⟨h1,h2,_,_,h5⟩ := hboot.2.2 p.1 hu p.2 hV' i hi
    rw [hjr (i+1) (by omega) p.1 hu] at h1
    rw [hjl i (by omega) p.1 hu] at h2
    rw [hslice,hf i hp,forcing_formula] at h5
    exact ⟨by exact hup2 hCwC (by positivity) (by positivity) h1,
      by exact hup2 hCwC (by positivity) (by positivity) h2,
      by exact hup2 hCwC (by positivity) (by positivity) h5⟩
  · intro i hi
    have hh := hplow p.1 hu p.2 hV' i hi
    rw [hjφ i (by omega) p.1 hu] at hh
    exact hup2 hClowC (by positivity) (by positivity) hh
  · intro i hi
    have hh := hpdu p.1 hu p.2 hV' i hi
    rw [hjmix k i φ hs.2.2.2.2.1 (by omega) p.1 hu] at hh
    exact hup2 hCduC (by positivity) (by positivity) hh
  · exact hup hCtopC (by positivity) (hptop p.1 hu p.2 hV').2
  · exact hup hClapseC (by positivity) (hplapse p.1 hu p.2 hV')
  · exact hup hCrC (by positivity) (hprad p.1 hu p.2 hV')

end CriticalCollapse.SealP52
