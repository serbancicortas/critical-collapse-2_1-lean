module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.PrescribedBondiDifferences
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.ClosedReadings
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.NativeBackground
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenEnergyReadings

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData O2Chain Rrx294 EpsChainB
set_option autoImplicit false

/-- The energy, first derivative, and Bondi estimates in the analytic part
of the native Proposition 6.4. The physical and common-chart background
representatives are separate arguments so within-domain readings can be transported. -/
def firstStripAnalyticRows (n : ℕ) (c Λ uIn eps η Cdiff : ℝ)
    (D D_bg : Set (ℝ × ℝ)) (Ω r φ Ω2 rbg φbg rb φb : ℝ × ℝ → ℝ) : Prop :=
          let S := RrChainC.firstStrip c Λ uIn eps
          let γ := Model2.renormLapse D Ω r
          let α := alphaC c
          let γbg := Model2.renormLapse D_bg Ω2 rbg
          let TV := EpsChainB.firstStripV n c Λ uIn eps
          let unchart := fun p : ℝ × ℝ => (p.1, b0vOfV n p.2)
          let Rε := r ∘ unchart
          let Φε := φ ∘ unchart
          let Φb := fun p => (1 - eps) * φb p
          let ΔV := differenceV TV n eps
          let Δu := differenceU TV
          let E₁ := EpsChainB.differenceEnergyV n c Λ uIn eps Φε φb
          let E₂ := EpsChainB.differenceEnergyU n c Λ uIn eps Φε φb
          (∀ p ∈ S,
            let q := toUV n p
            let x := |p.1|
            let y := |q.2|
            E₁ q ≤ Cdiff * eps^2 * x^(2 - (8 * (n : ℝ) - 1) / (2 * (n : ℝ)^2) - 2 * η) ∧
            E₂ q ≤ Cdiff * eps^2 * x^((5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 2 * η) ∧
            |(γ p)⁻¹ - (γbg p)⁻¹| ≤ Cdiff * eps * (|p.2 / p.1|^(c^2 - η) + x^(2 - η)) ∧
            |ΔV Rε rb q| ≤ Cdiff * eps * (y^(2 * (n : ℝ) - 1 - η) + x^(c^2 + 2 - η))) ∧
          (∀ q ∈ TV,
            let x := |q.1|
            let y := |q.2|
            |Rε q - rb q| ≤ Cdiff * eps * x^(c^2 + 2 - η) ∧
            |Δu Rε rb q| ≤ Cdiff * eps * x^(2 - η) ∧
            |ΔV (partialU TV Rε) (partialU TV rb) q| ≤
              Cdiff * eps * (x^(c^2 + 1 - η) + y^(2 * (n : ℝ) - 1 - η) * x^(-1 : ℝ)) ∧
            |Δu Φε Φb q| ≤ Cdiff * eps * x^(1 - α - η) ∧
            |ΔV Φε Φb q| ≤
              Cdiff * eps * (x^(c^2 + 1 - η) + y^((n : ℝ) - 1 - η) * x^(-(1 / 2 : ℝ))) ∧
            |ΔV (γ ∘ unchart) (γbg ∘ unchart) q| ≤
              Cdiff * eps * (x^(c^2 - 1 - η) + y^(2 * (n : ℝ) - 2 - η) * x^(-c^2 - 4))) ∧
          (let γε := Gt36.bondiGamma D Ω r
           let γB := Gt36.bondiGamma D_bg Ω2 rbg
           let γεbar := Gt36.bondiGammabar D r
           let γBbar := Gt36.bondiGammabar D_bg rbg
           let Drε := BdBondi.radial D r
           let DrB := BdBondi.radial D_bg rbg
           let Nε := partialU D φ
           let NB := partialU D_bg φbg
           ∀ p ∈ S,
            let x := |p.1|
            let err := eps * |b0Vchart n p.2| * x^(-10 : ℝ)
            (∀ i : ℕ, i ≤ 2 →
              |(Drε^[i]) γε p - (DrB^[i]) γB p| ≤
                Cdiff * (eps * x^(-2 - (i : ℝ) - η) + err)) ∧
            |γεbar p - γBbar p| ≤ Cdiff * eps * x^(2 - η) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
              |(Drε^[j]) γεbar p - (DrB^[j]) γBbar p| ≤
                Cdiff * (eps * x^(-(j : ℝ) - η) + err)) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
              |(Drε^[j]) φ p - (1 - eps) * (DrB^[j]) φbg p| ≤
                Cdiff * (eps * x^(-(j : ℝ) - η) + err)) ∧
            |Nε p - (1 - eps) * NB p| ≤ Cdiff * eps * x^(1 - α - η) ∧
            |Drε Nε p - (1 - eps) * DrB NB p| ≤
              Cdiff * (eps * x^(-2 - η) + err))

/-- All three families of analytic differences on the prescribed physical development. -/
theorem firstStrip_prescribedAnalyticRows
    (existence : Skel.RIIE1_E)
    (closure : Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure)
    (c1 : Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null)
    (bondi : Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ η₀ > 0, η₀ ≤ (2-alphaC c)/40 ∧ ∀ η ∈ Ioc (0:ℝ) η₀,
    ∃ C > 0, ∃ U > 0, ∃ E > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb,
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb →
      HasCenterData (b0D a) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo (0:ℝ) (min E (eps1 a)),
      let t := uEps ε
      let d := cEps c ε
      let I := regionIEps a t c Λ ε
      let S := RrChainC.firstStrip c Λ a ε
      let D := I ∪ S
      ∀ O r f, IsDoubleNullSolution 3 Λ D O r f → HasCenterData D (phiCenterLog d) O r f →
        (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧ f (t,v) = (1-ε)*φb (toUV n (t,v))) →
        firstStripAnalyticRows n c Λ a ε η C D (b0D a) O r f (paperLapse n Ωb)
          (rb ∘ toUV n) (φb ∘ toUV n) rb φb := by
  intro c
  obtain ⟨ηA,hA,hlim,A⟩ := firstStrip_prescribedDifferenceEstimates closure c1 n hn Λ hΛ
  obtain ⟨ηB,hB,_,B⟩ := firstStrip_prescribedBondiDifferences existence bondi hn hΛ
  obtain ⟨G,hG,Ug,hUg,Eg,hEg,Geo⟩ := firstStrip_prescribedGeometry existence hn hΛ
  refine ⟨min ηA ηB,lt_min hA hB,(min_le_left _ _).trans hlim,?_⟩
  intro η hη
  obtain ⟨A₀,hA₀,A₁,hA₁,_,_,Ua,hUa,Ea,hEa,_,Ar⟩ :=
    A η ⟨hη.1,hη.2.trans (min_le_left _ _)⟩ G hG
  obtain ⟨B₂,hB₂,Ub,hUb,Eb,hEb,Br⟩ := B η ⟨hη.1,hη.2.trans (min_le_right _ _)⟩
  let C := max A₀ (max A₁ B₂)
  let U := min Ug (min Ua Ub)
  let E := min Eg (min Ea Eb)
  refine ⟨C,hA₀.trans_le (le_max_left _ _),U,lt_min hUg (lt_min hUa hUb),E,lt_min hEg (lt_min hEa hEb),?_⟩
  intro a ha V₀ hV Ωb rb φb sol cen ε he t d I S D O r f se ce tr
  have cone {z : ℝ} (hz : U ≤ z) : a ∈ Ico (-z) 0 := ⟨(neg_le_neg hz).trans ha.1,ha.2⟩
  have cut {z : ℝ} (hz : E ≤ z) : ε ∈ Ioo 0 (min z (eps1 a)) := ⟨he.1,he.2.trans_le (min_le_min hz le_rfl)⟩
  obtain ⟨ht,_,_,_,hDB,_,_,data⟩ := Geo a (cone (min_le_left _ _)) V₀ hV Ωb rb φb sol cen ε (cut (min_le_left _ _))
  obtain ⟨ci,_,pos,bd⟩ := data O r f se ce tr
  obtain ⟨energy,first,_⟩ := Ar a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol cen ε
    (cut (by simp [E,min_le_iff])) O r f ht hDB se ce ci tr (fun p hp => pos p (Or.inr hp)) (fun p hp => (bd p hp).2.2.2)
  have second := Br a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb sol cen ε
    (cut (by simp [E,min_le_iff])) O r f se ce tr
  have a₀ : A₀ ≤ C := le_max_left _ _
  have a₁ : A₁ ≤ C := by simp [C,le_max_iff]
  have b₂ : B₂ ≤ C := by simp [C,le_max_iff]
  have up {v k w : ℝ} (hk : 0<k) (h : k ≤ C) (row : |v| ≤ k*w) :
      |v| ≤ C*w := row.trans (mul_le_mul_of_nonneg_right h (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans row) hk))
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨e₁,e₂,e₃,e₄⟩ := energy p hp
    refine ⟨e₁.trans ?_,e₂.trans ?_,?_,?_⟩
    · gcongr
    · gcongr
    · simpa only [mul_assoc] using up hA₀ a₀ (by simpa only [mul_assoc] using e₃)
    · dsimp only [c,toUV] at e₄ ⊢
      simp only [mul_assoc] at e₄ ⊢
      exact up hA₀ a₀ e₄
  · intro z hz
    obtain ⟨f₁,f₂,f₃,f₄,f₅,f₆⟩ := first z hz
    dsimp only at f₁ f₂ f₃ f₄ f₅ f₆ ⊢
    simp only [mul_assoc] at f₁ f₂ f₃ f₄ f₅ f₆ ⊢
    exact ⟨up hA₁ a₁ f₁,up hA₁ a₁ f₂,up hA₁ a₁ f₃,up hA₁ a₁ f₄,up hA₁ a₁ f₅,up hA₁ a₁ f₆⟩
  · dsimp only
    intro p hp
    obtain ⟨b₁,b₃,b₄,b₅,b₆,b₇⟩ := second p hp
    dsimp only at b₁ b₃ b₄ b₅ b₆ b₇ ⊢
    simp only [mul_assoc] at b₁ b₃ b₄ b₅ b₆ b₇ ⊢
    exact ⟨fun i hi => up hB₂ b₂ (b₁ i hi),up hB₂ b₂ b₃,fun j hj hk => up hB₂ b₂ (b₄ j hj hk),
      fun j hj hk => up hB₂ b₂ (b₅ j hj hk),up hB₂ b₂ b₆,up hB₂ b₂ b₇⟩

end CriticalCollapse.Cond
