module

public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.ExtOwnerD.FrozenOwner
public import CriticalCollapse.Proofs.Glim313.Main
public import CriticalCollapse.Proofs.BnChainA.PhysicalGammaExterior

@[expose] public section
namespace CriticalCollapse.FrontierMG
open Set B0 Elem B0x287 DoubleNull
open scoped ContDiff

/-- Graph node P:future-non-collapsing-proposition#gamma-background-exterior
(main-2026-12-04.tex L2358–2359). Both relative error bounds hold simultaneously
after pulling every maximal development of the actual B0 datum back to the
paper chart. The source supplies a maximal development of those data and one
coefficient for every initial and exterior label. -/
theorem gammaBackgroundExterior_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar CΓ : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CΓ ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar,
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0,
          r (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
          φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      let rIn := gaugeF uIn r V₀ / 2
      let datum := B0ChainB.initialScalar n uIn V₀ r φ
      let D₀ := gaugeD rIn (gaugeF uIn r 0)
      IsMaximalDevelopment 3 Λ rIn datum D₀
        (gaugeLapse n uIn V₀ Ω r) (gaugeRadius n uIn V₀ r) (gaugeScalar n uIn V₀ r φ) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ωm rm φm : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn datum D Ωm rm φm →
      let Ψ := gaugePsi n uIn r
      let Ωp := fun p : ℝ × ℝ =>
        (derivWithin (gaugef n uIn r) (Ico uIn 0) p.1 *
          derivWithin (gaugeF uIn r) (Icc (b0VGamma n uIn) V₀) p.2) * Ωm (Ψ p)
      let rp := rm ∘ Ψ
      let γ := fun p => Ωp p / partialV (b0P n uIn V₀) rp p
      ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V₀, ∃ e0 e1 : ℝ,
        γ (u,V) = γ (u,0) * (1+e0) ∧
        |e0| ≤ CΓ * V * |u| ^ (b0c n^2+1) ∧
        γ (u,V) = (4*(b0c n^2+2)/|Λ|) * |u| ^ (-2:ℝ) * (1+e1) ∧
        |e1| ≤ CΓ * |u| ^ (2-b0alpha n) := by
  obtain ⟨UB,VB,κ,C,CI,hUB,hVB,hκ,hC,hCI,background⟩ :=
    B0ChainC.b0Bg_source n hn Λ hΛ
  obtain ⟨UG,hUG,CΓ,hCΓ,estimate⟩ :=
    BnChainA.bn03_physical_gamma_exterior n hn Λ κ (C+1) hΛ hκ (by linarith)
  let U := min UB (min UG 1)
  let Vstar := min VB 1
  refine ⟨U,Vstar,CΓ,lt_min hUB (lt_min hUG zero_lt_one),
    lt_min hVB zero_lt_one,hCΓ,?_⟩
  intro uIn hu V₀ hV
  have huU : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    linarith [hu.1]
  obtain ⟨Ω,r,φ,hsol,hmono,hpos,hrPos,_hDatum,_hI,hE⟩ :=
    background uIn V₀ (huU.trans (min_le_left _ _)) hu.2 hV.1
      (hV.2.trans (min_le_left _ _))
  let γ := fun p => Ω p / partialV (b0P n uIn V₀) r p
  have hGamma :
      ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V₀, ∃ e0 e1 : ℝ,
        γ (u,V) = γ (u,0) * (1+e0) ∧
        |e0| ≤ CΓ * V * |u| ^ (b0c n^2+1) ∧
        γ (u,V) = (4*(b0c n^2+2)/|Λ|) * |u| ^ (-2:ℝ) * (1+e1) ∧
        |e1| ≤ CΓ * |u| ^ (2-b0alpha n) := by
    apply estimate uIn (huU.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hu.2 V₀ ⟨hV.1,hV.2.trans (min_le_right _ _)⟩ Ω r φ hsol
      (fun p hp => (hmono p hp).2.2)
    intro p hp
    obtain ⟨_,_,_,_,hφ,_,hr,_,_⟩ := hE.2.2 p hp
    have hpU : |p.1| ≤ 1 := by
      rw [abs_of_neg hp.2.1]
      have hh := huU.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [abs_of_neg hu.2] at hh
      linarith [hp.1]
    have hpow : |p.1|^(b0c n^2+2) ≤ |p.1| := by
      have ha : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
      calc
        _ ≤ |p.1|^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ha hpU (by nlinarith [sq_nonneg (b0c n)])
        _ = _ := Real.rpow_one _
    have hrad : |r p| ≤ (C+1)*|p.1| := by
      calc
        |r p| ≤ |r p+p.1/2| + |p.1/2| := by
          simpa only [add_sub_cancel_right] using abs_sub (r p+p.1/2) (p.1/2)
        _ ≤ C*|p.1| + |p.1/2| := add_le_add
          (hr.trans (mul_le_mul_of_nonneg_left hpow hC.le)) le_rfl
        _ ≤ (C+1)*|p.1| := by
          rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
          nlinarith [abs_nonneg p.1]
    refine ⟨(hpos p hp).1,hrad,?_⟩
    have hf := hφ 1 le_rfl (by norm_num)
    simp only [Function.iterate_one,Nat.cast_one,one_mul] at hf
    exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

  have hVflat : V₀ ∈ Ioc 0 V₀ := ⟨hV.1,le_rfl⟩
  have hdev := B0ChainB.b0Dev_fromSolution_of_inputs hn hΛ hu.2 hVflat hsol hpos
  have hmax := B0ChainB.b0Max_fromSolution_of_inputs hn hΛ hu.2 hVflat hsol hpos
  refine ⟨Ω,r,φ,hsol,⟨hdev,hmax⟩,?_⟩
  dsimp only
  intro D Ωm rm φm hm
  have hFF := B0ChainB.b0GaugeFf_fromSolution_of_inputs hn hΛ hu.2 hsol hpos hV.1
  obtain ⟨hG,hrG,hφG,hΩG⟩ := B0ChainB.gaugeReparam_of_inputs (Ω2 := Ω) (φ := φ) hu.2 hVflat hFF hn
  obtain ⟨hD,hΩm,hrm,hφm⟩ := B0ChainB.b0Allmax_of_inputs hdev hmax D Ωm rm φm hm
  let Ψ := gaugePsi n uIn r
  let L := fun p : ℝ × ℝ =>
    derivWithin (gaugef n uIn r) (Ico uIn 0) p.1 *
      derivWithin (gaugeF uIn r) (Icc (b0VGamma n uIn) V₀) p.2
  let Ωp := fun p => L p * Ωm (Ψ p)
  let rp := rm ∘ Ψ
  have hrad : EqOn rp r (b0P n uIn V₀) := by
    intro p hp
    exact (hrm (hG.mem_image hp).1).trans (hrG p hp)
  have hlapse : EqOn Ωp Ω (b0P n uIn V₀) := by
    intro p hp
    have hLp : L p ≠ 0 :=
      (mul_pos (hG.hf.derivWithin_pos (by norm_num) (hG.sub hp).1)
        (hG.hg.derivWithin_pos (by norm_num) (hG.sub hp).2)).ne'
    change L p * Ωm (Ψ p) = Ω p
    have heq : Ωm (Ψ p) = Ω p / L p :=
      (hΩm (hG.mem_image hp).1).trans (hΩG p hp)
    rw [heq]
    exact mul_div_cancel₀ _ hLp
  intro u hu V hVu
  have hp : (u,V) ∈ b0P n uIn V₀ :=
    ⟨hu.1,hu.2,(b0Vchart_neg hu.2).le.trans hVu.1,hVu.2⟩
  have hp₀ : (u,0) ∈ b0P n uIn V₀ :=
    ⟨hu.1,hu.2,(b0Vchart_neg hu.2).le,hV.1.le⟩
  have he (p : ℝ × ℝ) (hp : p ∈ b0P n uIn V₀) :
      Ωp p / partialV (b0P n uIn V₀) rp p = γ p := by
    dsimp only [γ]
    rw [hlapse hp,DoubleNull.partialV_congr hrad hp]
  change ∃ e0 e1 : ℝ,
    Ωp (u,V) / partialV (b0P n uIn V₀) rp (u,V) =
      (Ωp (u,0) / partialV (b0P n uIn V₀) rp (u,0))*(1+e0) ∧
    |e0| ≤ CΓ * V * |u| ^ (b0c n^2+1) ∧
    Ωp (u,V) / partialV (b0P n uIn V₀) rp (u,V) =
      (4*(b0c n^2+2)/|Λ|) * |u|^(-2:ℝ) * (1+e1) ∧
    |e1| ≤ CΓ * |u|^(2-b0alpha n)
  rw [he (u,V) hp,he (u,0) hp₀]
  exact hGamma u hu V hVu

end CriticalCollapse.FrontierMG
