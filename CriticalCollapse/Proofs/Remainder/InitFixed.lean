module

public import CriticalCollapse.Proofs.Remainder.ProductJets
public import CriticalCollapse.Proofs.Remainder.InitGeometry
public import CriticalCollapse.Proofs.Remainder.InitTrace
public import CriticalCollapse.Proofs.Remainder.InitVForm

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull

/-- R1F-INIT (REGION-I-FOURTH L296–306), fixed-c assembly:
native jets on C and the actual transformed scalar jet on a closed
slice ending at C. All domain, trace and chart premises are proved.
The next export makes the constant uniform over the two signs of c. -/
theorem r1fInit_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3/4 ≤ c^2) (hc₂ : c^2 < 1) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    ∃ C > 0, ∀ uIn ∈ Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω r φ → HasCenterData R (phiCenterLog c) Ω r φ →
        ∀ u ∈ Ico uIn 0,
          (∀ k ≤ 3,
            |((partialV R)^[k] (fun q => Real.sqrt (r q)*partialV R φ q)) (u,vCurve c Λ u)| ≤
              C*|vCurve c Λ u|^(-(1/2:ℝ)-(k:ℝ))) ∧
          let t := vCurve c Λ u
          let I := Icc (B0.b0Vchart n ((u+t)/2)) (B0.b0Vchart n t)
          |iteratedDerivWithin 3
            (fun V => Real.sqrt (r (u,-(V^(2*n))))*
              derivWithin (fun W => φ (u,-(W^(2*n)))) I V) I (B0.b0Vchart n t)| ≤
                C*|B0.b0Vchart n t|^((n:ℝ)-4) := by
  intro U_F
  obtain ⟨A,hA,HA⟩ := r1fInit_native Λ hΛ c hc₁ hc₂
  obtain ⟨K,hK,HK⟩ := r1fInitVForm n hn A hA.le
  refine ⟨A+K,by positivity,?_⟩
  intro uIn huIn R Ω r φ hs hd u hu
  obtain ⟨hp,hut,ht,hx⟩ := init_cone_geometry hΛ hc₁ hc₂ huIn hu
  have hNative := HA uIn huIn Ω r φ hs hd (u,vCurve c Λ u) hp hx
  refine ⟨fun k hk => (hNative k hk).trans
    (mul_le_mul_of_nonneg_right (show A ≤ A+K by linarith) (by positivity)),?_⟩
  intro t I
  let s := (u+t)/2
  let O := Icc s t
  let v := fun x : ℝ => -(x^(2*n))
  have hst : s < t := by dsimp [s,t]; linarith only [hut]
  have hus : u < s := by dsimp [s,t]; linarith only [hut]
  obtain ⟨hs0,hChart,hV0,hvt,hI,hmap⟩ := init_chart_interval n hn hst ht
  change v (B0.b0Vchart n t) = t at hvt
  have hO : UniqueDiffOn ℝ O := uniqueDiffOn_Icc hst
  obtain ⟨hall,hcl,hpos⟩ := regionI_calculus hΛ hc₁ hc₂ huIn hs hd
  have hs4 := hall 4 (by norm_num)
  have hr3 : ContDiffOn ℝ 3 r R := hs4.2.2.2.1.of_le (by norm_num)
  have hf4 : ContDiffOn ℝ 4 φ R := hs4.2.2.2.2.1
  have hmapR : ∀ x ∈ O, (u,x) ∈ R := by
    intro x hxO
    exact ⟨hu.1,hu.2,(hus.le.trans hxO.1),hxO.2⟩
  have hoff : ∀ x ∈ O, u < x := fun x hxO => hus.trans_le hxO.1
  obtain ⟨hg,hjets⟩ := product_slice_jets hs.2.1 hO hr3 hf4 hpos hmapR hoff
  have hVmem : B0.b0Vchart n t ∈ I := ⟨hChart.le,le_rfl⟩
  have htmem : t ∈ O := ⟨hst.le,le_rfl⟩
  let g := fun x => Real.sqrt (r (u,x))*derivWithin (fun y => φ (u,y)) O x
  have hB : ∀ k ∈ Icc (0:ℕ) 3,
      |iteratedDerivWithin k g O (v (B0.b0Vchart n t))| ≤
        A*|v (B0.b0Vchart n t)|^(-(1/2:ℝ)-(k:ℝ)) := by
    intro k hk
    rw [hvt]
    dsimp only [g]
    rw [← hjets k hk.2 t htmem]
    exact hNative k hk.2
  have H := (HK I O hI hO g hg hmap (B0.b0Vchart n t) hVmem hV0 hB).2.2.2
  have hfs : ContDiffOn ℝ 4 (fun y => φ (u,y)) O :=
    hf4.comp (contDiffOn_const.prodMk contDiffOn_id) hmapR
  have he : EqOn
      (fun V => Real.sqrt (r (u,v V))*derivWithin (fun W => φ (u,v W)) I V)
      (fun V => derivWithin v I V*g (v V)) I := by
    intro V hVI
    exact r1fInitVForm_scalar_identity (r := fun x => r (u,x)) hI hmap hVI
      (show DifferentiableWithinAt ℝ v I V by dsimp [v]; fun_prop)
      (hfs.differentiableOn (by norm_num) (v V) (hmap hVI))
  rw [iteratedDerivWithin_congr he hVmem]
  exact H.trans (mul_le_mul_of_nonneg_right (show K ≤ A+K by linarith) (by positivity))

end CriticalCollapse.Remainder
