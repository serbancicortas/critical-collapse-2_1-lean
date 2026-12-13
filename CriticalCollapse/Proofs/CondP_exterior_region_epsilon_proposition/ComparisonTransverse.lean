module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ComparisonBootstrapC1
public import CriticalCollapse.Proofs.Remainder.D2Assembly

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Geom Remainder

/-- The transverse premises of the exterior Bondi comparison follow from
the bootstrap and C¹ rows on the common rectangle. This application uses
the two original derivative carriers, including at the incoming boundary. -/
theorem exteriorComparison_transverse_of_firstOrder
    {Λ q α η CS CBoot CC1 : ℝ} (hCS : 0 < CS) (hCBoot : 0 ≤ CBoot)
    (hCC1 : 0 < CC1) (hq : 0 ≤ q) (hα : α ≤ 2) (hη : η ∈ Icc (0 : ℝ) 1)
    (hηq : η ≤ q) :
    ∃ CD2 > 0, ∀ {a b W ε : ℝ},
    a < b → b < 0 → -1 ≤ a → W ∈ Ioc (0 : ℝ) 1 →
    ε ∈ Icc (0 : ℝ) 1 → |b|^η ≤ ε →
    let Q := kR a b 0 W
    ∀ {D PT : Set (ℝ × ℝ)} {Ω r φ ΩT rT φT : ℝ × ℝ → ℝ},
    Q ⊆ D → Q ⊆ PT →
    IsDoubleNullSolution 3 Λ D Ω r φ → IsDoubleNullSolution 3 Λ PT ΩT rT φT →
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
    ∀ p ∈ Q, let x := |p.1|
      let w := ε*x^(-η)
      |partialV PT (fun z => Real.log (ΩT z)) p - partialV D (fun z => Real.log (Ω z)) p| ≤ CD2*w*x^(q+1) ∧
      |partialV PT (partialV PT rT) p - partialV D (partialV D r) p| ≤ CD2*w*x^(2*(q+1)+1) ∧
      |partialV PT (partialV PT φT) p - (1-ε)*partialV D (partialV D φ) p| ≤ CD2*w*x^(2*(q+1)) := by
  obtain ⟨CD2,hCD2,comparison⟩ := extD2_from_physical_first_order (Λ := Λ)
    hCS hCC1 hCBoot hq hα hη hηq
  refine ⟨CD2,hCD2,?_⟩
  intro a b W ε hab hb ha hW hε hDecay Q D PT Ω r φ ΩT rT φT hQD hQT hD hT hSizeD hSizeT hFirst hBoot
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
  have result := comparison a b W ε hab hb ha hW hε hDecay Ω r φ ΩT rT φT
    (Model2.isDoubleNullSolution_mono hD hQD hQ) (Model2.isDoubleNullSolution_mono hT hQT hQ)
    (fun p hp => by
      obtain ⟨hrL,hrH,huL,huH,hvL,hvH,_,hΩH,hFu,hF,hR,_⟩ :=
        exteriorComparison_sizeRows_restrict hD hQD hQ hp (hSizeD p hp)
      obtain ⟨hrTL,hrTH,huTL,huTH,hvTL,hvTH,_,hΩTH,hFuT,hFT,hRT,_⟩ :=
        exteriorComparison_sizeRows_restrict hT hQT hQ hp (hSizeT p hp)
      obtain ⟨hFV,hLogV⟩ := hF 1 (by decide)
      obtain ⟨hFVT,hLogVT⟩ := hFT 1 (by decide)
      have hRVV := hR 2 (by decide)
      have hRVVT := hRT 2 (by decide)
      have hFVV := (hF 2 (by decide)).1
      have hFVVT := (hFT 2 (by decide)).1
      have absU {z : ℝ} (hl : CS⁻¹ ≤ -z) (hh : -z ≤ CS) : |z| ≤ CS := by
        rw [abs_of_nonpos (by linarith only [hl,inv_nonneg.mpr hCS.le])]
        exact hh
      have hv₀ := (by positivity : 0 ≤ |p.1|^(q+2)/CS).trans hvL
      have hvT₀ := (by positivity : 0 ≤ |p.1|^(q+2)/CS).trans hvTL
      have hr₀ := (by positivity : 0 ≤ |p.1|/CS).trans hrL
      have hrT₀ := (by positivity : 0 ≤ |p.1|/CS).trans hrTL
      simp only [Q,kR] at hv₀ hvT₀
      rw [abs_of_nonneg hv₀,abs_of_nonneg hvT₀,abs_of_nonneg hr₀,abs_of_nonneg hrT₀,
        abs_of_pos (hD.2.2.2.2.2.1 p (hQD hp)),abs_of_pos (hT.2.2.2.2.2.1 p (hQT hp))]
      simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,Nat.cast_one,one_mul,
        Nat.cast_ofNat] at hFV hFVT hLogV hLogVT hRVV hRVVT hFVV hFVVT
      simp only [show q+1+1 = q+2 by ring,add_sub_cancel_right,mul_comm CS⁻¹,← div_eq_mul_inv]
      exact ⟨⟨hrL,hrH,hrTL,hrTH,absU huL huH,absU huTL huTH,hvH,hvTH,hRVV,hRVVT,hFV,hFVT,hFVV,
        hFu,hFuT,hΩH,hΩTH⟩,hLogV,hLogVT,hFVVT⟩)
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
  intro p hp
  have eω := ωV hp
  have eωT := ωVT hp
  simp only [Q,kR,Function.iterate_one] at eω eωT
  have er := vEq (j := 2) hQD hD.2.1 (hD.2.2.2.1.of_le (by decide)) hp
  have erT := vEq (j := 2) hQT hT.2.1 (hT.2.2.2.1.of_le (by decide)) hp
  have eφ := vEq (j := 2) hQD hD.2.1 (hD.2.2.2.2.1.of_le (by decide)) hp
  have eφT := vEq (j := 2) hQT hT.2.1 (hT.2.2.2.2.1.of_le (by decide)) hp
  simp only [Q,kR,Function.iterate_succ_apply',Function.iterate_zero,id_eq] at er erT eφ eφT
  have H := result p hp
  rw [eω,eωT,er,erT,eφ,eφT] at H
  have hx := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have reweight (t : ℝ) : CD2*ε*|p.1|^(t-η) = CD2*(ε*|p.1|^(-η))*|p.1|^t := by
    rw [show t-η = -η+t by ring,Real.rpow_add hx]
    ring
  simpa only [reweight] using H

end CriticalCollapse.Cond
