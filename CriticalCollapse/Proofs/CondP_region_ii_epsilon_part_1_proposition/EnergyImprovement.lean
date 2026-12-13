module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData O2Chain

private theorem firstStrip_absorbEnergyLoss {η β d x K : ℝ}
    (hη : 0 < η) (hgap : d+η ≤ β) (hx : 0 < x) (hx1 : x ≤ 1)
    (hcut : x ≤ (1/2 : ℝ)^(1/η)) (hK : 0 ≤ K) :
    K*x^β ≤ (K/2)*x^d := by
  have hw := Real.rpow_le_rpow hx.le hcut hη.le
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2),
    one_div_mul_cancel hη.ne', Real.rpow_one] at hw
  calc
    K*x^β ≤ K*x^(d+η) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 hgap) hK
    _ = K*x^d*x^η := by rw [Real.rpow_add hx,mul_assoc]
    _ ≤ K*x^d*(1/2) := mul_le_mul_of_nonneg_left hw (mul_nonneg hK (Real.rpow_nonneg hx.le _))
    _ = _ := by ring

/-- Proposition 6.4 (L.2576–2577). The energy powers in the bootstrap
control the printed powers with half the coefficient on a sufficiently small
incoming cone. The cone cutoff depends only on the loss. -/
theorem firstStrip_relativeEnergyImprovement {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (hη : 0 < η) :
    let c := b0c n
    let N : ℝ := n
    let θ := η/(40*N)
    let β₁ := alphaC c + c^2 - 1 - 4*θ
    let β₂ := (5*N-1)/(4*N^2)-4*θ
    let d₁ := 2-(8*N-1)/(2*N^2)-2*η
    let d₂ := (5*N-1)/(4*N^2)-2*η
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ ε > 0, ∀ Λ : ℝ,
      ∀ S' ⊆ RrChainC.firstStrip c Λ uIn ε,
      ∀ (E₁ E₂ : ℝ × ℝ → ℝ) (M₁ M₂ : ℝ), 0 ≤ M₁ → 0 ≤ M₂ →
      (∀ p ∈ S', E₁ p ≤ M₁*ε^2*|p.1|^β₁ ∧ E₂ p ≤ M₂*ε^2*|p.1|^β₂) →
      ∀ p ∈ S', E₁ p ≤ (M₁/2)*ε^2*|p.1|^d₁ ∧ E₂ p ≤ (M₂/2)*ε^2*|p.1|^d₂ := by
  intro c N θ β₁ β₂ d₁ d₂
  have hnR : (4:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hn0 : 0 < N := by linarith
  have hθ : 4*θ ≤ η := by
    dsimp only [θ]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hnR)])
  have hmargin : 0 ≤ (8*N-1)/(4*N^2) := div_nonneg (by linarith) (by positivity)
  have heq : alphaC c+c^2-1 = 2-(8*N-1)/(4*N^2) := by
    dsimp only [alphaC,c]
    rw [b0Par_c_sq n hn]
    change (1-1/(2*N))*((1-1/(2*N))+1) + (1-1/(2*N)) - 1 = _
    field_simp [hn0.ne']
    ring
  have hgap₁ : d₁+η ≤ β₁ := by
    dsimp only [d₁,β₁]
    rw [heq,show (8*N-1)/(2*N^2) = 2*((8*N-1)/(4*N^2)) by ring]
    linarith
  have hgap₂ : d₂+η ≤ β₂ := by dsimp only [d₂,β₂]; linarith
  let U := min 1 ((1/2:ℝ)^(1/η))
  refine ⟨U,lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  intro uIn hu ε he Λ S' hS E₁ E₂ M₁ M₂ hM₁ hM₂ hBoot p hp
  have hmem := hS hp
  have hneg := hmem.1.2.1.trans_lt (uEps_neg he)
  have hx : |p.1| ≤ U := by rw [abs_of_neg hneg]; linarith only [hu.1,hmem.1.1]
  have improve {β d M : ℝ} (hgap : d+η ≤ β) (hM : 0 ≤ M) :
      M*ε^2*|p.1|^β ≤ (M/2)*ε^2*|p.1|^d := by
    have h := firstStrip_absorbEnergyLoss (K := M*ε^2) hη hgap (abs_pos.mpr hneg.ne)
      (hx.trans (min_le_left _ _)) (hx.trans (min_le_right _ _)) (mul_nonneg hM (sq_nonneg _))
    linarith only [h]
  exact ⟨(hBoot p hp).1.trans (improve hgap₁ hM₁),(hBoot p hp).2.trans (improve hgap₂ hM₂)⟩

/-- Proposition 6.4 (L.2574–2582). Specialize the audited closure interface
with its relative-past energy premise discharged on every allowed past. -/
theorem firstStrip_closure_of_bootstrap
    (hClosure : Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ C₀ > 0, ∀ Cb₁ > 0, ∀ Cb₂ > 0, ∀ C₃ > 0, ∀ C₄ > 0,
    let M₁ := 8 * Cb₁
    let M₂ := 4 * Cb₂
    let M₃ := 2 * C₀
    let M₄ := 2 * C₀
    ∃ C > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let cε := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let DB := b0D uIn
      let r := rb ∘ toUV n
      ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        S ⊆ D → IsDoubleNullSolution 2 Λ D Ωε rε φε →
      let γε := Model2.renormLapse D Ωε rε
      let γ := Model2.renormLapse DB (paperLapse n Ωb) r
      let dvε := chartVPartial (RrChainC.firstStripIndex c ε) (cε^2) D rε
      let dv := chartVPartial n (c^2) DB r
      let inv := fun p : ℝ × ℝ => (p.1, b0vOfV n p.2)
      let R := rε ∘ inv
      let Φ := φε ∘ inv
      let E₁ := EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb ∘ toUV n
      let E₂ := EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb ∘ toUV n
      let β₁ := α + c^2 - 1 - 4 * θ
      let β₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 4 * θ
      let d₁ := 2 - (8 * (n : ℝ) - 1) / (2 * (n : ℝ)^2) - 2 * η
      let d₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 2 * η
      let ℓ := fun u : ℝ => 1 + Real.log (1 / |u|)
      let bootstrap := fun p : ℝ × ℝ =>
        E₁ p ≤ M₁ * ε^2 * |p.1|^β₁ ∧ E₂ p ≤ M₂ * ε^2 * |p.1|^β₂ ∧
        |Real.log (γε p / γ p)| ≤ M₃ * ε * ℓ p.1 ∧
        |Real.log (dvε p) - Real.log (dv p)| ≤ M₄ * ε * ℓ p.1
      (∀ p ∈ S, bootstrap p) →
      (∀ p ∈ S,
        |(γε p)⁻¹ - (γ p)⁻¹| ≤ C₃ * ε * (|p.2 / p.1|^(c^2 - η) + |p.1|^(2 - η))) →
      (∀ p ∈ S, |differenceV T n ε R rb (toUV n p)| ≤
        C₄ * ε * (|b0Vchart n p.2|^(2 * (n : ℝ) - 1 - η) + |p.1|^(c^2 + 2 - η))) →
      ∀ p ∈ S,
        E₁ p ≤ C * ε^2 * |p.1|^d₁ ∧
        E₂ p ≤ C * ε^2 * |p.1|^d₂ ∧
        |(γε p)⁻¹ - (γ p)⁻¹| ≤ C * ε * (|p.2 / p.1|^(c^2 - η) + |p.1|^(2 - η)) ∧
        |differenceV T n ε R rb (toUV n p)| ≤ C * ε *
          (|b0Vchart n p.2|^(2 * (n : ℝ) - 1 - η) + |p.1|^(c^2 + 2 - η)) := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀,hη₀,hηlim,H⟩ := hClosure n hn Λ hΛ
  refine ⟨η₀,hη₀,hηlim,?_⟩
  intro η hη θ C₀ hC₀ B₁ hB₁ B₂ hB₂ C₃ hC₃ C₄ hC₄ M₁ M₂ M₃ M₄
  obtain ⟨Ue,hUe,HE⟩ := firstStrip_relativeEnergyImprovement hn hη.1
  obtain ⟨C,hC,U,hU,E,hE,hcap,HC⟩ := H η hη C₀ hC₀ B₁ hB₁ B₂ hB₂ C₃ hC₃ C₄ hC₄
  refine ⟨C,hC,min U Ue,lt_min hU hUe,E,hE,hcap,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hs hc ε he d S T DB r D Ωe re φe hSD hse γe γ
    dve dv inv R Φ E₁ E₂ β₁ β₂ d₁ d₂ ell boot hb hγ hr
  have cone {a : ℝ} (h : min U Ue ≤ a) : uIn ∈ Ico (-a) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  apply HC uIn (cone (min_le_left _ _)) V₀ hV₀ Ωb rb φb hs hc ε he D Ωe re φe hSD hse hb _ hγ hr
  intro S' hPast _ hBoot
  exact HE uIn (cone (min_le_right _ _)) ε he.1 Λ S' hPast.1 E₁ E₂ M₁ M₂
    (mul_nonneg (by norm_num) hB₁.le) (mul_nonneg (by norm_num) hB₂.le)
    (fun p hp => ⟨(hBoot p hp).1,(hBoot p hp).2.1⟩)

end CriticalCollapse.Cond
