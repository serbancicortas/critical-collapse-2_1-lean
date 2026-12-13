module

public import CriticalCollapse.Proofs.CondRIIE1_E.BondiWeights
public import CriticalCollapse.Proofs.P66ExtA.BondiEquations
public import CriticalCollapse.Proofs.P66ExtB.RadialChart
public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets
public import CriticalCollapse.Proofs.RrChainC.Bondi

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Gt36 BondiConv2 P66ExtA RiiEps RrChainC

set_option autoImplicit false

private theorem radialOperator_eq_radial (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) :
    radialOperator D r = BdBondi.radial D r := by
  funext f p
  simp only [radialOperator,BdBondi.radial,div_eq_mul_inv,mul_comm]

/-- Apply the scalar and metric transport estimates on a closed radius
fibre, using the actual frozen radial iterates at its endpoints. -/
theorem riiE1E_bondiFibreBounds {C : ℝ} (hC : 0 < C) :
    ∃ K > 0, ∀ {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ},
      Λ ≤ 0 → |Λ| ≤ C → IsDoubleNullSolution 3 Λ D Ω r φ →
      D ⊆ closure (interior D) →
      (∀ p ∈ D, 0 < r p) → (∀ p ∈ D, 0 < partialV D r p) →
      ∀ {u a b : ℝ}, a < b → fixedUSlice D u = Icc a b →
      ∀ {v E : ℝ}, v ∈ Icc a b → 0 < |u| → |u| ≤ 1 → 0 ≤ E → E ≤ 1 →
      let p := (u,v)
      let U := |u|
      let Dr := radialOperator D r
      let γ := bondiGamma D Ω r
      let g := bondiGammabar D r
      let N := partialU D φ
      r p ≤ C*U → (2*(r p/U))⁻¹ ≤ C →
      |γ p| ≤ C*U^(-2:ℝ) → |g p| ≤ C → |N p| ≤ C*U^(-1:ℝ) →
      |Dr φ p| ≤ C*U^(-3:ℝ) → |Dr (Dr φ) p| ≤ C*U^(-9:ℝ) →
      |Dr φ p| ≤ C*(U^(-1:ℝ)+E*U^(-4:ℝ)) →
      |Dr (Dr φ) p| ≤ C*(U^(-2:ℝ)+E*U^(-10:ℝ)) →
      |Dr (Dr (Dr φ)) p| ≤ C*(U^(-3:ℝ)+E*U^(-16:ℝ)) →
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |(Dr^[j]) γ p| ≤ K*(U^(-2-(j:ℝ))+E*U^(-20:ℝ)) ∧
      |(Dr^[j]) g p| ≤ K*(U^(-(j:ℝ))+E*U^(-20:ℝ)) ∧
      |(Dr^[j]) N p| ≤ K*(U^(-1-(j:ℝ))+E*U^(-20:ℝ)) := by
  obtain ⟨K,hK,hWeights⟩ := riiE1E_bondiUnscaledWeights hC
  refine ⟨K,hK,?_⟩
  intro D Λ Ω r φ hΛ hΛC hSol hClose hr hv u a b hab hSlice v E hvi hU hU₁ hE hE₁
    p U Dr γ g N hrC hrI hγC hgC hNC hb₁c hb₂c hb₁e hb₂e hb₃e
  have hOp : Dr = BdBondi.radial D r := radialOperator_eq_radial D r
  let I := Icc a b
  let R := fun x => r (u,x)
  let J := R '' I
  let V := Function.invFunOn R I
  let pull := fun (f : ℝ × ℝ → ℝ) (ρ : ℝ) => f (u,V ρ)
  have hMap : MapsTo (fun x => (u,x)) I D := by
    intro x hx
    change x ∈ fixedUSlice D u
    rwa [hSlice]
  have hD := hSol.2.1
  have hr₄ := hSol.2.2.2.1
  have hφ := hSol.2.2.2.2.1
  have hI := uniqueDiffOn_Icc hab
  have hR₄ : ContDiffOn ℝ 4 R I := hr₄.comp (contDiffOn_const.prodMk contDiffOn_id) hMap
  have hSlope (x : ℝ) (hx : x ∈ I) : 0 < derivWithin R I x := by
    have he := derivWithin_fixedUSlice_eq_partialV (p := (u,x))
      (by simpa only [hSlice] using hI x hx)
      (hr₄.differentiableOn (by norm_num) _ (hMap hx))
    rw [hSlice] at he
    exact he.symm ▸ hv _ (hMap hx)
  obtain ⟨habR,hImage,hV,hLeft,hRight,hV₄⟩ := P66ExtB.radialChart_interval hab hR₄ hSlope
  have hImageJ : J = Icc (R a) (R b) := hImage
  have hJ : UniqueDiffOn ℝ J := by
    rw [hImageJ]
    exact uniqueDiffOn_Icc habR
  have hJpos : ∀ ρ ∈ J, 0 < ρ := by
    rintro _ ⟨x,hx,rfl⟩
    exact hr _ (hMap hx)
  have pullReg {k : WithTop ℕ∞} {f : ℝ × ℝ → ℝ}
      (hf : ContDiffOn ℝ k f D) (hk : k ≤ 4) : ContDiffOn ℝ k (pull f) J :=
    (hf.comp (contDiffOn_const.prodMk contDiffOn_id) hMap).comp
      ((hV₄.of_le hk).mono hImageJ.subset) (hV.mono hImageJ.subset Subset.rfl)
  obtain ⟨_,hγ,hg,_⟩ := gt36_forward_regularity hSol hv
  have hN : ContDiffOn ℝ 2 N D := contDiffOn_partialU hφ hD
  have pullFirst {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) (x : ℝ) (hx : x ∈ I) :
      derivWithin (pull f) J (R x) = Dr f (u,x) := by
    rw [hOp]
    exact radialSliceData_first_radial hab hSlice (hr₄.of_le (by norm_num)) hf
      (fun _ hx => hv _ (hMap hx)) x hx
  have hEq (ρ : ℝ) (hρ : ρ ∈ J) :
      derivWithin (pull γ) J ρ = pull γ ρ*ρ*(derivWithin (pull φ) J ρ)^2 ∧
      derivWithin (pull g) J ρ = |Λ| * ρ*pull γ ρ ∧
      derivWithin (pull N) J ρ = (pull g ρ*derivWithin (pull φ) J ρ/2-pull N ρ)/(2*ρ) := by
    have hρ' : ρ ∈ Icc (R a) (R b) := hImage ▸ hρ
    have hx := hV hρ'
    obtain ⟨eγ,eg,eN⟩ := bondiPullback_equations hSol hΛ (hMap hx)
      (hClose (hMap hx)) (hr _ (hMap hx)) (hv _ (hMap hx))
    have eφ := pullFirst (hφ.of_le (by norm_num)) (V ρ) hx
    have eγ' := pullFirst (hγ.of_le (by norm_num)) (V ρ) hx
    have eg' := pullFirst (hg.of_le (by norm_num)) (V ρ) hx
    have eN' := pullFirst (hN.of_le (by norm_num)) (V ρ) hx
    rw [hRight hρ'] at eφ eγ' eg' eN'
    rw [eφ,eγ',eg',eN']
    dsimp only [pull,Dr,radialOperator]
    have er : r (u,V ρ) = ρ := hRight hρ'
    have hv₀ := (hv _ (hMap hx)).ne'
    change partialV D γ (u,V ρ) = _ at eγ
    change partialV D g (u,V ρ) = _ at eg
    change partialV D N (u,V ρ) = _ at eN
    refine ⟨?_,?_,?_⟩
    · calc
        _ = γ (u,V ρ)*r (u,V ρ)*((partialV D r (u,V ρ))⁻¹*partialV D φ (u,V ρ))^2 := by
          rw [eγ]
          dsimp only [V,I,γ] at hv₀ ⊢
          field_simp [hv₀]
        _ = _ := by rw [er]
    · calc
        _ = |Λ| * r (u,V ρ)*γ (u,V ρ) := by
          rw [eg]
          dsimp only [V,I,γ] at hv₀ ⊢
          field_simp [hv₀]
        _ = _ := by rw [er]
    · calc
        _ = (g (u,V ρ)*((partialV D r (u,V ρ))⁻¹*partialV D φ (u,V ρ))/2-N (u,V ρ))/
            (2*r (u,V ρ)) := by
          rw [eN]
          dsimp only [V,I,g,N] at hv₀ ⊢
          field_simp [hv₀, (hr _ (hMap hx)).ne']
        _ = _ := by rw [er]
  have hFirstN : ContDiffOn ℝ 2 (Dr N) D := by
    have hEqN : EqOn (Dr N)
        (fun q => (g q*(Dr φ q)/2-N q)/(2*r q)) D := by
      intro q hq
      have eq := (bondiPullback_equations hSol hΛ hq (hClose hq) (hr q hq) (hv q hq)).2.2
      change partialV D N q = _ at eq
      change (partialV D r q)⁻¹ * partialV D N q = _
      rw [eq]
      dsimp only [Dr,radialOperator]
      field_simp [(hv q hq).ne', (hr q hq).ne']
      ring
    refine ContDiffOn.congr ?_ hEqN
    have hRad : ContDiffOn ℝ 2 (Dr φ) D := by
      rw [hOp]
      exact radial_operator_contDiffOn hD (hr₄.of_le (by norm_num)) hφ
        (fun q hq => (hv q hq).ne')
    exact (((hg.of_le (by norm_num)).mul hRad |>.div_const 2).sub hN).div
      (contDiffOn_const.mul (hr₄.of_le (by norm_num))) (fun q hq => mul_ne_zero (by norm_num) (hr q hq).ne')
  have hN3 : ContDiffOn ℝ 3 (pull N) J :=
    bondiN_contDiffOn_three hJ (pullReg hN (by norm_num))
      ((pullReg hg (by norm_num)).of_le (by norm_num))
      ((pullReg hφ (by norm_num)).derivWithin hJ (by norm_num))
      (fun ρ hρ => (hJpos ρ hρ).ne') (fun ρ hρ => (hEq ρ hρ).2.2)
  have jets {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j (pull f) J (R v) = (Dr^[j]) f p := by
    rw [hOp]
    exact radialSliceData_iterated_radial hab hSlice hD hr₄ hf hv j hj v hvi
  have hFirst : EqOn (derivWithin (pull N) J) (pull (Dr N)) J := by
    rintro _ ⟨x,hx,rfl⟩
    rw [pullFirst (hN.of_le (by norm_num)) x hx]
    exact congrArg (fun y => Dr N (u,y)) (hLeft hx).symm
  have hFirstJets (j : ℕ) (hj : j ≤ 2) : ∀ x ∈ I,
      iteratedDerivWithin j (pull (Dr N)) J (R x) = (Dr^[j]) (Dr N) (u,x) := by
    induction j with
    | zero =>
      intro x hx
      simpa only [iteratedDerivWithin_zero,Function.iterate_zero_apply] using
        congrArg (fun y => Dr N (u,y)) (hLeft hx)
    | succ j ih =>
      have hreg : ContDiffOn ℝ 1 ((Dr^[j]) (Dr N)) D := by
        simpa only [← hOp,Nat.cast_one] using iterated_radial_operator_contDiffOn (F := Dr N) hD (fun q hq => (hv q hq).ne') j 1
          (hr₄.of_le (by exact_mod_cast (show 1+j+1 ≤ 4 by omega)))
          (hFirstN.of_le (by exact_mod_cast (show 1+j ≤ 2 by omega)))
      have hEqJ : EqOn (iteratedDerivWithin j (pull (Dr N)) J) (pull ((Dr^[j]) (Dr N))) J := by
        rintro _ ⟨x,hx,rfl⟩
        rw [ih (by omega) x hx]
        exact congrArg (fun y => (Dr^[j]) (Dr N) (u,y)) (hLeft hx).symm
      intro x hx
      rw [iteratedDerivWithin_succ,derivWithin_congr hEqJ (hEqJ (mem_image_of_mem R hx)),
        pullFirst hreg x hx,Function.iterate_succ_apply']
  have hNjet (j : ℕ) (hj : j ≤ 2) :
      iteratedDerivWithin (j+1) (pull N) J (R v) = (Dr^[j+1]) N p := by
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr hFirst (mem_image_of_mem R hvi),
      Function.iterate_succ_apply]
    exact hFirstJets j hj v hvi
  have hρ := mem_image_of_mem R hvi
  have hPull (f : ℝ × ℝ → ℝ) : pull f (R v) = f p :=
    congrArg (fun y => f (u,y)) (hLeft hvi)
  have hA₁ : derivWithin (pull φ) J (R v) = Dr φ p := pullFirst (hφ.of_le (by norm_num)) v hvi
  have hA₂ : iteratedDerivWithin 2 (pull φ) J (R v) = Dr (Dr φ) p := jets hφ 2 (by decide)
  have hA₃ : iteratedDerivWithin 3 (pull φ) J (R v) = Dr (Dr (Dr φ)) p := jets hφ 3 (by decide)
  have hRows := NonColl.firstStrip_bondiWeightedTransport hJ (abs_nonneg Λ)
    (pullReg hφ (by norm_num)) (pullReg hγ (by norm_num)) (pullReg hg (by norm_num))
    hN3 hJpos hEq hρ
    (show |pull γ (R v)| ≤ |γ p| from (congrArg abs (hPull γ)).le)
    (show |pull g (R v)| ≤ |g p| from (congrArg abs (hPull g)).le)
    (show |pull N (R v)| ≤ |N p| from (congrArg abs (hPull N)).le)
    (show |derivWithin (pull φ) J (R v)| ≤ |Dr φ p| from (congrArg abs hA₁).le)
    (show |iteratedDerivWithin 2 (pull φ) J (R v)| ≤ |Dr (Dr φ) p| from (congrArg abs hA₂).le)
    (show |iteratedDerivWithin 3 (pull φ) J (R v)| ≤ |Dr (Dr (Dr φ)) p| from (congrArg abs hA₃).le)
  have hW := hWeights hU hU₁ hE hE₁ (hr _ (hMap hvi)) hrC hrI
    (abs_nonneg _) hγC (abs_nonneg _) hgC (abs_nonneg _) hNC (abs_nonneg Λ) hΛC
    (abs_nonneg _) hb₁c hb₁e (abs_nonneg _) hb₂c hb₂e (abs_nonneg _) hb₃e
  obtain ⟨g₁,g₂,g₃,b₁,b₂,b₃,n₁,n₂,n₃⟩ := hRows
  obtain ⟨G₁,G₂,G₃,B₁,B₂,B₃,N₁,N₂,N₃⟩ := hW
  intro j hj hj₃
  have hCases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hCases with rfl | rfl | rfl
  · rw [← jets hγ 1 (by decide),← jets hg 1 (by decide),← hNjet 0 (by decide)]
    simp only [iteratedDerivWithin_one]
    have h := And.intro (g₁.trans G₁) (And.intro (b₁.trans B₁) (n₁.trans N₁))
    norm_num [U] at h ⊢
    exact h
  · rw [← jets hγ 2 (by decide),← jets hg 2 (by decide),← hNjet 1 (by decide)]
    have h := And.intro (g₂.trans G₂) (And.intro (b₂.trans B₂) (n₂.trans N₂))
    norm_num [U] at h ⊢
    exact h
  · rw [← jets hγ 3 (by decide),← jets hg 3 (by decide),← hNjet 2 (by decide)]
    have h := And.intro (g₃.trans G₃) (And.intro (b₃.trans B₃) (n₃.trans N₃))
    norm_num [U] at h ⊢
    exact h

end CriticalCollapse.Cond
