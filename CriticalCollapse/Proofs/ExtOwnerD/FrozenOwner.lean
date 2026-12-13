module

public import CriticalCollapse.Proofs.ExtOwnerD.SourceBackground
public import CriticalCollapse.Proofs.SealP52.BackgroundMonotonicity
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section4.ConeC0Minus

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Graph node P:main-proposition-exterior-region: exact approved frozen
statement of Prop. 5.1 (main-2026-12-04
L1836–1850, signed Dec 8). The complete raw background hypotheses imply
E1–E4, including R-MIX regularity, classical mixed words, relative H7
and every matching normal jet. The informal full-spacetime assertion
retains its separate interior-assembly obligation in the graph. -/
theorem mainPropositionExteriorRegion_frozen_proof (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (κ : ℝ) (hκ : 0 < κ) (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ U > 0, ∃ Vstar > 0, ∃ C > 0,
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V0 ∈ Set.Ioc 0 Vstar,
      ∀ (Sminus : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        let c := Real.sqrt ((2 * (n : ℝ) - 1) / (2 * n))
        let α := alphaC c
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
        ∃ Ω2E rE φE : ℝ × ℝ → ℝ,
          let RExt := Set.Ico uIn 0 ×ˢ Set.Icc 0 V0
          let lΩE : ℝ × ℝ → ℝ := fun q => Real.log (Ω2E q)
          -- (E1) C^k extension on R_Ext (L.1845–1848)
          IsDoubleNullSolution k Λ RExt Ω2E rE φE ∧
          ContDiffOn ℝ (k - 1 : ℕ) (partialU RExt (partialV RExt φE)) RExt ∧
          ContDiffOn ℝ (k - 1 : ℕ) (partialU RExt (partialV RExt lΩE)) RExt ∧
          ContDiffOn ℝ k (partialU RExt (partialV RExt rE)) RExt ∧
          -- (E2) agrees on C_0^- and matches transverse V-jets (L.1845; `#jet-matching-on-c0`)
          (∀ u ∈ Set.Ico uIn 0,
            Ω2E (u, 0) = Ω2 (u, 0) ∧ rE (u, 0) = r (u, 0) ∧ φE (u, 0) = φ (u, 0) ∧
            (∀ j : ℕ, j ≤ k →
              ((partialV RExt)^[j] φE) (u, 0) = ((partialV Sminus)^[j] φ) (u, 0)) ∧
            (∀ j : ℕ, j ≤ k →
              ((partialV RExt)^[j] lΩE) (u, 0) = ((partialV Sminus)^[j] lΩ) (u, 0)) ∧
            (∀ i : ℕ, i ≤ k + 1 →
              ((partialV RExt)^[i] rE) (u, 0) = ((partialV Sminus)^[i] r) (u, 0))) ∧
          -- (E3) quantitative estimates `(phi on C0-)`–`(Omega on C0-)` on R_Ext (L.1849)
          (∀ p ∈ RExt,
            C⁻¹ * |Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C * |Real.log (-p.1)| ∧
            C⁻¹ * |p.1|⁻¹ ≤ |partialU RExt φE p| ∧ |partialU RExt φE p| ≤ C * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ k →
              |((partialV RExt)^[j] φE) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ k →
              |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt φE))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
            |rE p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU RExt rE p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV RExt rE p - κ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
              C * (|κ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
            (∀ i : ℕ, i ≤ k + 1 →
              |((partialV RExt)^[i] rE) p| ≤ C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
            |partialU RExt rE p| ≤ C ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
              |((partialV RExt)^[i - 1] (partialU RExt (partialV RExt rE))) p| ≤
                C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2E p ∧ Ω2E p ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialU RExt Ω2E p| ≤ C * |p.1| ^ (c ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ k →
              |((partialV RExt)^[j] lΩE) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ k →
              |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt lΩE))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) ∧
          -- (E4) no trapped surfaces in R_Ext (L.1849–1850, L.2288)
          (∀ p ∈ RExt, 0 < partialV RExt rE p) ∧
          ¬ HasTrappedCircle RExt rE  := by
  let H : ℝ := max C_H 1
  have hH : 1 ≤ H := le_max_right _ _
  have hHp : 0 < H := by linarith
  obtain ⟨U₀,Vstar,C₀,hU₀,hV,hC₀,howner⟩ :=
    mainPropositionExteriorRegion_analytic n k hn hk Λ κ H hΛ hκ hH
  let w : ℝ := Elem.b0c n^2+1
  let U := min U₀ (min ((4*H)^(-(1/w))) ((4*C₀)^(-(1/w))))
  have hU : 0 < U := lt_min hU₀ (lt_min (by positivity) (by positivity))
  let C := 1+C₀+C₀*(2/κ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₀C : C₀ ≤ C := by
    have hh : 0 < C₀*(2/κ) := by positivity
    dsimp [C]
    linarith
  have hCκ : C₀ ≤ C*(κ/2) := by
    have hh : C₀*(2/κ) ≤ C := by dsimp [C]; linarith
    have he : (C₀*(2/κ))*(κ/2) = C₀ := by field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  refine ⟨U,hU,Vstar,hV,C,hC,?_⟩
  intro uIn huIn V0 hV0 Sminus Ω2 r φ
  dsimp only
  intro hpast hcone hcollar hs hbg
  have ha : uIn < 0 := huIn.2
  have haU : |uIn| ≤ U := by rw [abs_of_neg ha]; linarith [huIn.1]
  have haU₀ : |uIn| ≤ U₀ := haU.trans (min_le_left _ _)
  have hsmall : H*|uIn|^w ≤ 1/4 := p51e3Rpos_cutoff hHp (by dsimp [w]; positivity)
    (abs_nonneg uIn) (haU.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbg' (u : ℝ) (hu : u ∈ Ico uIn 0) :=
    SealP52.backgroundBounds_max_one k C_H u (Elem.b0c n) (Elem.b0alpha n) κ hCH
      Sminus Ω2 r φ (hbg u hu)
  obtain ⟨B,hBD,hBΩ,hBr,hBφ⟩ := exteriorBackground_of_source ha hHp hκ hsmall hpast
    (fun u hu => hcone ⟨hu.1,hu.2,rfl⟩) hcollar hs hbg'
  obtain ⟨ΩE,rE,φE,hsE,hjets,hrows,_htop,hvpos,hnt⟩ :=
    howner uIn V0 haU₀ ha hV0.1 hV0.2 B
  let D := exterior uIn V0
  have hpos : ∀ p ∈ D, 0 < rE p := by
    intro p hp
    have hule : |p.1| ≤ |uIn| := by rw [abs_of_neg hp.1.2,abs_of_neg ha]; linarith [hp.1.1]
    have hcut := p51e3Rpos_cutoff hC₀ (by dsimp [w]; positivity : 0 < w) (abs_nonneg p.1)
      (hule.trans (haU.trans ((min_le_right _ _).trans (min_le_right _ _))))
    obtain ⟨_h1,_h2,_h3,_h4,h5,h6,_⟩ := hrows p hp
    have hlo := (p51e3Rpos_pointwise hp.1.2 h5 h6 hcut).1
    exact lt_of_lt_of_le (div_pos (abs_pos.mpr hp.1.2.ne) (by norm_num)) hlo
  obtain ⟨hφreg,hlreg,hrreg,heφ,hel,her⟩ := Bnc04b.auxiliarySources hsE hpos
  have hIn : (Ico uIn 0).Nontrivial := ⟨uIn,⟨le_rfl,ha⟩,uIn/2,⟨by linarith,by linarith⟩,by linarith⟩
  have hJn : (Icc 0 V0).Nontrivial := ⟨0,⟨le_rfl,hV0.1.le⟩,V0,⟨hV0.1.le,le_rfl⟩,hV0.1.ne⟩
  have hI := uniqueDiffOn_Ico uIn 0
  have hmix := p51e3Mix ordConnected_Ico ordConnected_Icc hIn hJn hsE hpos
  have eφ (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (p : ℝ × ℝ) (hp : p ∈ D) :
      Cm232.mixedV (Ico uIn 0) D j φE p =
        ((partialV D)^[j-1] (partialU D (partialV D φE))) p := by
    have hh := (hmix.1 j hj hjk p hp).1.derivWithin (hI p.1 hp.1)
    exact hh.trans (Calc.iterate_partialV_congr (j-1) heφ.symm hp)
  have el (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (p : ℝ × ℝ) (hp : p ∈ D) :
      Cm232.mixedV (Ico uIn 0) D j (fun q => Real.log (ΩE q)) p =
        ((partialV D)^[j-1] (partialU D (partialV D (fun q => Real.log (ΩE q))))) p := by
    have hh := (hmix.1 j hj hjk p hp).2.derivWithin (hI p.1 hp.1)
    exact hh.trans (Calc.iterate_partialV_congr (j-1) hel.symm hp)
  have er (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k+1) (p : ℝ × ℝ) (hp : p ∈ D) :
      Cm232.mixedV (Ico uIn 0) D i rE p =
        ((partialV D)^[i-1] (partialU D (partialV D rE))) p := by
    have hh := (hmix.2.1 i hi hik p hp).derivWithin (hI p.1 hp.1)
    exact hh.trans (Calc.iterate_partialV_congr (i-1) her.symm hp)
  have hupper {X Y : ℝ} (hX : 0 ≤ X) (h : Y ≤ C₀*X) : Y ≤ C*X :=
    h.trans (mul_le_mul_of_nonneg_right hC₀C hX)
  have hlower {X Y : ℝ} (hX : 0 ≤ X) (h : C₀⁻¹*X ≤ Y) : C⁻¹*X ≤ Y :=
    (mul_le_mul_of_nonneg_right ((inv_le_inv₀ hC hC₀).mpr hC₀C) hX).trans h
  dsimp only [D,exterior] at eφ el er
  refine ⟨ΩE,rE,φE,hsE,hφreg.congr heφ,hlreg.congr hel,hrreg.congr her,?_,?_,hvpos,hnt⟩
  · simpa only [hBD,hBΩ,hBr,hBφ,exterior] using hjets
  · intro p hp
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hrows p hp
    have hw0 : (Elem.b0c n^2+1)-1 = Elem.b0c n^2 := by ring
    have hw1 : (Elem.b0c n^2+1)+1 = Elem.b0c n^2+2 := by ring
    have hw2 : (Elem.b0c n^2+1)-2 = Elem.b0c n^2-1 := by ring
    simp only [hw0,hw1,hw2] at h5 h7 h10 h11
    refine ⟨hlower (abs_nonneg _) h1.1,hupper (abs_nonneg _) h1.2,
      hlower (by positivity) h2.1,hupper (by positivity) h2.2,?_,?_,?_,
      hupper (by positivity) h6,?_,?_,?_,?_,hlower (by positivity) h10.1,
      hupper (by positivity) h10.2,hupper (by positivity) h11,?_,?_⟩
    · intro j hj hjk
      exact hupper (by positivity) (h3 j hj hjk)
    · intro j hj hjk
      rw [← eφ j hj hjk p hp]
      exact hupper (by positivity) (h4 j hj hjk)
    · simpa only [neg_div,sub_neg_eq_add,Elem.b0c] using hupper (by positivity) h5
    · have hkap : 0 ≤ κ/2*|p.1|^(Elem.b0c n^2+2) := by positivity
      simp only [Elem.b0c] at hkap
      rw [abs_of_nonneg hkap]
      calc
        _ ≤ C₀*|p.1|^(Elem.b0c n^2+2)*|p.1|^(2-Elem.b0alpha n) := h7
        _ ≤ (C*(κ/2))*|p.1|^(Elem.b0c n^2+2)*|p.1|^(2-Elem.b0alpha n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCκ (by positivity)) (by positivity)
        _ = _ := by dsimp only [Elem.b0c,Elem.b0alpha,alphaC]; ring
    · intro i hi
      exact hupper (by positivity) (h8 i hi)
    · have he0 := Cm232.mixedV_eq_partialU hI hsE.2.1
        (hsE.2.2.2.1.of_le (by exact_mod_cast (show 0+1 ≤ k+1 by omega))) hp
      have hh := h9 0 (by omega)
      dsimp only [exterior] at he0 hh
      rw [he0] at hh
      simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,Real.rpow_zero,mul_one] at hh
      exact hh.trans hC₀C
    · intro i hi hik
      rw [← er i hi hik p hp]
      exact hupper (by positivity) (h9 i hik)
    · intro j hj hjk
      exact hupper (by positivity) (h12 j hj hjk)
    · intro j hj hjk
      rw [← el j hj hjk p hp]
      exact hupper (by positivity) (h13 j hj hjk)

end CriticalCollapse.ExtOwnerD
