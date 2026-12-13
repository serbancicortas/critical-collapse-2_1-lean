module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.BondiDifferenceJets
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ComparisonTransverse
public import CriticalCollapse.Proofs.Remainder.Bd2Spacetime

@[expose] public section
namespace CriticalCollapse.Cond

open Set DoubleNull Geom Remainder

/-- The matched bootstrap and C¹ differences yield all ten printed Bondi
comparisons at both losses, with the frozen operators on the full carriers.
The constants are chosen before both solutions and the rectangle. -/
theorem exteriorComparison_bondi_of_firstOrder
    {Λ q α η CS CBoot CC1 : ℝ} (hCS : 0 < CS) (hCBoot : 0 ≤ CBoot)
    (hCC1 : 0 < CC1) (hq : 0 ≤ q) (hα : α ≤ 2) (hη : η ∈ Icc (0 : ℝ) 1)
    (hηq : η ≤ q) (hΛ : Λ ≤ 0) :
    ∃ C > 0, ∀ {a b W ε : ℝ},
    a < b → b < 0 → -1 ≤ a → W ∈ Ioc (0 : ℝ) 1 →
    ε ∈ Icc (0 : ℝ) 1 → |b|^η ≤ ε →
    let Q := kR a b 0 W
    ∀ {D PT : Set (ℝ × ℝ)} {Ω r φ ΩT rT φT : ℝ × ℝ → ℝ},
    Q ⊆ D → Q ⊆ PT →
    IsDoubleNullSolution 3 Λ D Ω r φ → IsDoubleNullSolution 3 Λ PT ΩT rT φT →
    (∀ p ∈ D, 0 < partialV D r p) → (∀ p ∈ PT, 0 < partialV PT rT p) →
    (∀ p ∈ Q, exteriorComparisonSizeRows q CS D Ω r φ p) →
    (∀ p ∈ Q, exteriorComparisonSizeRows q CS PT ΩT rT φT p) →
    (∀ p ∈ Q, let x := |p.1|
      |rT p-r p| ≤ CC1*ε*x^(q+2-η) ∧
      |partialU PT rT p - partialU D r p| ≤ CC1*ε*(x^(2-η)+p.2*x^(q+1-η)) ∧
      |partialU PT φT p - (1-ε)*partialU D φ p| ≤ CC1*ε*x^(1-α-η) ∧
      |partialV PT φT p - (1-ε)*partialV D φ p| ≤ CC1*ε*x^(q+1-η)) →
    (∀ p ∈ Q, let x := |p.1|
      |partialV PT φT p - (1-ε)*partialV D φ p| ≤ CBoot*ε*x^(q+1-η) ∧
      |partialU PT φT p - (1-ε)*partialU D φ p| ≤ CBoot*ε*x^(1-α-η) ∧
      |Real.log (ΩT p) - Real.log (Ω p)| ≤ CBoot*ε*x^(-η) ∧
      |partialV PT rT p - partialV D r p| ≤ CBoot*ε*x^(q+2-η)) →
    ∀ loss : ℝ, loss = η ∨ loss = 2*η → ∀ p ∈ Q,
      let x := |p.1|
      let γ := lapseGamma D Ω r
      let γT := lapseGamma PT ΩT rT
      let g := lapseGammaBar D r
      let gT := lapseGammaBar PT rT
      |γT p-γ p| ≤ C*(ε*x^(-2-loss)) ∧
      |bondiDr1 PT rT γT p-bondiDr1 D r γ p| ≤ C*(ε*x^(-3-loss)) ∧
      |bondiDr2 PT rT γT p-bondiDr2 D r γ p| ≤ C*(ε*x^(-4-loss)) ∧
      |gT p-g p| ≤ C*(ε*(x^(2-loss)+p.2*x^(q+1-loss))) ∧
      |bondiDr1 PT rT gT p-bondiDr1 D r g p| ≤ C*(ε*x^(-1-loss)) ∧
      |bondiDr2 PT rT gT p-bondiDr2 D r g p| ≤ C*(ε*x^(-2-loss)) ∧
      |bondiDr1 PT rT φT p-(1-ε)*bondiDr1 D r φ p| ≤ C*(ε*x^(-1-loss)) ∧
      |bondiDr2 PT rT φT p-(1-ε)*bondiDr2 D r φ p| ≤ C*(ε*x^(-2-loss)) ∧
      |partialU PT φT p-(1-ε)*partialU D φ p| ≤ C*(ε*x^(1-α-loss)) ∧
      |bondiDr1 PT rT (partialU PT φT) p-(1-ε)*bondiDr1 D r (partialU D φ) p| ≤
        C*(ε*x^(-2-loss)) := by
  obtain ⟨CD2,hCD2,hSecond⟩ := exteriorComparison_transverse_of_firstOrder
    (Λ := Λ) hCS hCBoot hCC1 hq hα hη hηq
  obtain ⟨C,hC,compare⟩ := extBd2_from_physical_estimates hCS hCC1.le hCBoot hCD2.le hΛ hq hα hη.1
  refine ⟨C,hC,?_⟩
  intro a b W ε hab hb ha hW hε hDecay Q D PT Ω r φ ΩT rT φT hQD hQT hD hT
    hpos hposT hSizeD hSizeT hFirst hBoot
  have hD2 := hSecond hab hb ha hW hε hDecay hQD hQT hD hT hSizeD hSizeT hFirst hBoot
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW.1)
  have uEq {E : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hSub : Q ⊆ E) (hf : ContDiffOn ℝ 1 f E) {p : ℝ × ℝ} (hp : p ∈ Q) :
      partialU Q f p = partialU E f p :=
    Model2.partialU_subset hSub hQ hp (hf.differentiableOn (by decide) _ (hSub hp))
  have vEq {E : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {j : ℕ}
      (hSub : Q ⊆ E) (hE : UniqueDiffOn ℝ E) (hf : ContDiffOn ℝ j f E)
      {p : ℝ × ℝ} (hp : p ∈ Q) :
      ((partialV Q)^[j] f) p = ((partialV E)^[j] f) p :=
    CovRootA.iteratePartialV_subset hSub hE hQ j hf hp
  have rU {p} (hp : p ∈ Q) := uEq hQD (hD.2.2.2.1.of_le (by decide)) hp
  have rUT {p} (hp : p ∈ Q) := uEq hQT (hT.2.2.2.1.of_le (by decide)) hp
  have φU {p} (hp : p ∈ Q) := uEq hQD (hD.2.2.2.2.1.of_le (by decide)) hp
  have φUT {p} (hp : p ∈ Q) := uEq hQT (hT.2.2.2.2.1.of_le (by decide)) hp
  have rV {p} (hp : p ∈ Q) := vEq (j := 1) hQD hD.2.1 (hD.2.2.2.1.of_le (by decide)) hp
  have rVT {p} (hp : p ∈ Q) := vEq (j := 1) hQT hT.2.1 (hT.2.2.2.1.of_le (by decide)) hp
  have φV {p} (hp : p ∈ Q) := vEq (j := 1) hQD hD.2.1 (hD.2.2.2.2.1.of_le (by decide)) hp
  have φVT {p} (hp : p ∈ Q) := vEq (j := 1) hQT hT.2.1 (hT.2.2.2.2.1.of_le (by decide)) hp
  have ωV {p} (hp : p ∈ Q) := vEq (j := 1) hQD hD.2.1 ((hD.2.2.1.of_le (by decide)).log
    (fun z hz => (hD.2.2.2.2.2.1 z hz).ne')) hp
  have ωVT {p} (hp : p ∈ Q) := vEq (j := 1) hQT hT.2.1 ((hT.2.2.1.of_le (by decide)).log
    (fun z hz => (hT.2.2.2.2.2.1 z hz).ne')) hp
  have sizes {S : Set (ℝ × ℝ)} {O R F : ℝ × ℝ → ℝ}
      (hs : IsDoubleNullSolution 3 Λ S O R F) (hSub : Q ⊆ S)
      (hSz : ∀ p ∈ Q, exteriorComparisonSizeRows q CS S O R F p)
      (p : ℝ × ℝ) (hp : p ∈ Q) :
      |p.1|/CS ≤ R p ∧ |R p| ≤ CS*|p.1| ∧
      |p.1|^(q+2)/CS ≤ partialV Q R p ∧ |partialV Q R p| ≤ CS*|p.1|^(q+2) ∧
      |partialV Q (partialV Q R) p| ≤ CS*|p.1|^(2*(q+1)+1) ∧
      |O p| ≤ CS*|p.1|^q ∧ |partialV Q F p| ≤ CS*|p.1|^(q+1) ∧
      |partialV Q (partialV Q F) p| ≤ CS*|p.1|^(2*(q+1)) ∧
      |partialU Q F p| ≤ CS/|p.1| ∧ |partialU Q R p| ≤ CS := by
    obtain ⟨hl,hh,hu,hu',hv,hv',_,hlapse,hfu,hf,hr,_⟩ :=
      exteriorComparison_sizeRows_restrict hs hSub hQ hp (hSz p hp)
    have hr0 := (by positivity : 0 ≤ |p.1|/CS).trans hl
    have hv0 := (by positivity : 0 ≤ |p.1|^(q+2)/CS).trans hv
    rw [abs_of_nonneg hr0, abs_of_nonneg hv0,abs_of_pos (hs.2.2.2.2.2.1 p (hSub hp))]
    have hU : partialU Q R p ≤ 0 := by linarith only [hu,inv_nonneg.mpr hCS.le]
    exact ⟨hl,hh,hv,hv',by simpa using hr 2 (by decide),hlapse,by simpa using (hf 1 (by decide)).1,
      by simpa using (hf 2 (by decide)).1,by simpa only [Real.rpow_neg_one,div_eq_mul_inv] using hfu,
      by rwa [abs_of_nonpos hU]⟩
  have result := compare a b W ε hab hb ha hW hε.1 Ω r φ ΩT rT φT
    (Model2.isDoubleNullSolution_mono hD hQD hQ) (Model2.isDoubleNullSolution_mono hT hQT hQ)
    (fun O R F h p hp => by
      rcases h with he | he <;> cases he
      · exact sizes hD hQD hSizeD p hp
      · exact sizes hT hQT hSizeT p hp)
    (fun p hp => by
      have eφ := φV hp
      have eφT := φVT hp
      simp only [Function.iterate_one] at eφ eφT
      have h := hFirst p hp
      rw [← rU hp,← rUT hp,← φU hp,← φUT hp,← eφ,← eφT] at h
      exact h)
    (fun p hp => by
      have eφ := φV hp
      have eφT := φVT hp
      have er := rV hp
      have erT := rVT hp
      simp only [Function.iterate_one] at eφ eφT er erT
      have h := hBoot p hp
      rw [← φU hp,← φUT hp,← eφ,← eφT,← er,← erT] at h
      exact h)
    (fun p hp => by
      have eω := ωV hp
      have eωT := ωVT hp
      simp only [Q,kR,Function.iterate_one] at eω eωT
      have er := vEq (j := 2) hQD hD.2.1 (hD.2.2.2.1.of_le (by decide)) hp
      have erT := vEq (j := 2) hQT hT.2.1 (hT.2.2.2.1.of_le (by decide)) hp
      have eφ := vEq (j := 2) hQD hD.2.1 (hD.2.2.2.2.1.of_le (by decide)) hp
      have eφT := vEq (j := 2) hQT hT.2.1 (hT.2.2.2.2.1.of_le (by decide)) hp
      simp only [Q,kR,Function.iterate_succ_apply',Function.iterate_zero,id_eq] at er erT eφ eφT
      have hx := abs_pos.mpr (hp.1.2.trans_lt hb).ne
      have reweight (t : ℝ) : CD2*ε*|p.1|^(t-η) = CD2*(ε*|p.1|^(-η))*|p.1|^t := by
        rw [show t-η = -η+t by ring,Real.rpow_add hx]
        ring
      have HH := hD2 p hp
      rw [← eω,← eωT,← er,← erT,← eφ,← eφT] at HH
      exact ⟨(HH.1).trans_eq (reweight (q+1)).symm,
        (HH.2.1).trans_eq (reweight (2*(q+1)+1)).symm,
        (HH.2.2).trans_eq (reweight (2*(q+1))).symm⟩)
  rintro loss hLoss ⟨u,v⟩ hp
  have hSlice : MapsTo (fun z => (u,z)) (Icc 0 W) Q := fun _ hz => ⟨hp.1,hz⟩
  obtain ⟨jγ,jg,jφ,jN⟩ := exteriorComparison_profile_operators hD hpos hQ hQD hW.1 hSlice v hp.2
  obtain ⟨jγT,jgT,jφT,jNT⟩ := exteriorComparison_profile_operators hT hposT hQ hQT hW.1 hSlice v hp.2
  obtain ⟨hγ,hg₀,hg,hφ,hN₀,hN⟩ := result u hp.1 loss hLoss v hp.2
  dsimp only [P66ExtA.exteriorRectangle] at hγ hg₀ hg hφ hN₀ hN
  dsimp only [Q,kR] at jγ jg jφ jN jγT jgT jφT jNT
  have convert0 {f : ℝ → ℝ} {J : Set ℝ} {ρ z : ℝ} (h : iteratedDerivWithin 0 f J ρ = z) :
      f ρ = z := h
  have gammaRow (i : ℕ) (hi : i ≤ 2) :
      |((BdBondi.radial PT rT)^[i] (lapseGamma PT ΩT rT)) (u,v)-
        ((BdBondi.radial D r)^[i] (lapseGamma D Ω r)) (u,v)| ≤ C*ε*|u|^(-((i:ℝ)+2)-loss) := by
    rw [← jγT i hi,← jγ i hi]
    exact hγ i hi
  have gRow (i : ℕ) (hi : i ∈ Icc (1:ℕ) 2) :
      |((BdBondi.radial PT rT)^[i] (lapseGammaBar PT rT)) (u,v)-
        ((BdBondi.radial D r)^[i] (lapseGammaBar D r)) (u,v)| ≤ C*ε*|u|^(-(i:ℝ)-loss) := by
    rw [← jgT i hi.2,← jg i hi.2]
    exact hg i hi
  have phiRow (i : ℕ) (hi : i ∈ Icc (1:ℕ) 2) :
      |((BdBondi.radial PT rT)^[i] φT) (u,v)-(1-ε)*((BdBondi.radial D r)^[i] φ) (u,v)| ≤
        C*ε*|u|^(-(i:ℝ)-loss) := by
    rw [← jφT i hi.2,← jφ i hi.2]
    exact hφ i hi
  have g0 := convert0 (jg 0 (by decide))
  have g0T := convert0 (jgT 0 (by decide))
  have N0 := convert0 (jN 0 (by decide))
  have N0T := convert0 (jNT 0 (by decide))
  have N1 := jN 1 (by decide)
  have N1T := jNT 1 (by decide)
  simp only [iteratedDerivWithin_one] at N1 N1T
  rw [g0,g0T] at hg₀
  rw [N0,N0T] at hN₀
  rw [N1,N1T] at hN
  have D1 (S : Set (ℝ × ℝ)) (R F : ℝ × ℝ → ℝ) :
      (BdBondi.radial S R)^[1] F = bondiDr1 S R F := by rw [Function.iterate_one]; rfl
  have D2 (S : Set (ℝ × ℝ)) (R F : ℝ × ℝ → ℝ) :
      (BdBondi.radial S R)^[2] F = bondiDr2 S R F := by rw [Function.iterate_succ_apply',D1]; rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Function.iterate_zero_apply,D1,D2,Nat.cast_zero,zero_add,mul_assoc] using gammaRow 0 (by decide)
  · simpa only [Function.iterate_zero_apply,D1,D2,Nat.cast_one,show (1:ℝ)+2=3 by norm_num,mul_assoc] using gammaRow 1 (by decide)
  · simpa only [Function.iterate_zero_apply,D1,D2,Nat.cast_ofNat,show (2:ℝ)+2=4 by norm_num,mul_assoc] using gammaRow 2 (by decide)
  · simpa only [Function.iterate_zero_apply,D1,D2,mul_assoc] using hg₀
  · simpa only [Function.iterate_zero_apply,D1,D2,Nat.cast_one,mul_assoc] using gRow 1 (by decide)
  · simpa only [Function.iterate_zero_apply,D1,D2,Nat.cast_ofNat,mul_assoc] using gRow 2 (by decide)
  · simpa only [Function.iterate_zero_apply,D1,D2,Nat.cast_one,mul_assoc] using phiRow 1 (by decide)
  · simpa only [Function.iterate_zero_apply,D1,D2,Nat.cast_ofNat,mul_assoc] using phiRow 2 (by decide)
  · simpa only [Function.iterate_zero_apply,D1,D2,mul_assoc] using hN₀
  · simpa only [Function.iterate_zero_apply,D1,D2,mul_assoc] using hN

end CriticalCollapse.Cond
