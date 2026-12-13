module

public import CriticalCollapse.Proofs.RiiOwnerB.GammaSource
public import CriticalCollapse.Proofs.RiiOwnerB.C0Assembly

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): a bounded outgoing log-lapse
source derivative supplies the lapse extension; division by the proved
positive gamma extension supplies the outgoing-radius extension. All
closed comparisons retain the C0B coefficient. Both complete named
predecessor conclusions are retained by this analytic adapter. -/
theorem c0X_of_log_lapse_bound {n : ℕ} (hn : 4 ≤ n) {c Λ uIn C₀ Cφ L : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1:ℝ) 0) (hC₀ : 0 < C₀) (hCφ : 0 < Cφ) (hL : 0 ≤ L)
    (O R Φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 Λ (regionIIV n c Λ uIn) O R Φ) :
    let P := regionIIV n c Λ uIn
    (hRiiC0B : (∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C₀ *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C₀ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C₀⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C₀ * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C₀ * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ)) →
    (hRiiDvphiB : ∀ p ∈ P, |partialV P Φ p| ≤
      Cφ * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1))) →
    (hLogBound : ∀ p ∈ P, |partialV P (fun q => Real.log (O q)) p| ≤ L) →
    ∃ R_X G₀ V₀ W₀ M₀ : ℝ × ℝ → ℝ,
      ContinuousOn R_X (P ∪ coneC0Minus uIn) ∧ EqOn R_X R P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, |p.1| / 4 ≤ R_X p ∧ R_X p ≤ |p.1| ∧ 0 < R_X p) ∧
      ContinuousOn G₀ (P ∪ coneC0Minus uIn) ∧
      EqOn G₀ (fun p => O p / partialV P R p) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < G₀ p) ∧
      ContinuousOn V₀ (P ∪ coneC0Minus uIn) ∧ EqOn V₀ (partialV P R) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < V₀ p) ∧
      ContinuousOn W₀ (P ∪ coneC0Minus uIn) ∧ EqOn W₀ (fun p => Real.sqrt (O p)) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < W₀ p) ∧
      ContinuousOn M₀ (P ∪ coneC0Minus uIn) ∧ EqOn M₀ (partialU P (partialV P R)) P ∧
      ∀ p ∈ P ∪ coneC0Minus uIn,
        (C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ G₀ p ∧
          G₀ p ≤ C₀ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ V₀ p ∧
          V₀ p ≤ C₀ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C₀⁻¹ * |p.1| ^ (c ^ 2) ≤ W₀ p ^ 2 ∧ W₀ p ^ 2 ≤ C₀ * |p.1| ^ (c ^ 2)) := by
  intro P hRiiC0B hRiiDvphiB hLogBound
  let Q := P ∪ coneC0Minus uIn
  obtain ⟨R₀,U₀,hR₀,eR₀,hU₀,eU₀,hRb⟩ := hRiiC0B.2
  obtain ⟨Γ₀,hΓ₀,eΓ₀,hΓpos,hΓb⟩ := riiC0X_gamma_of_inputs hn hc hΛ huIn hC₀ hCφ O R Φ hsol hRiiC0B hRiiDvphiB
  have hLog : ContDiffOn ℝ 1 (fun p => Real.log (O p)) P :=
    (hsol.2.2.1.of_le (by norm_num)).log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  obtain ⟨F₀,hF₀,eF₀⟩ := regionII_extension_of_weighted_derivative hn hc hΛ hLog
    (W := fun _ => 1) continuousOn_const (fun _ _ => one_pos) hL
    (by intro p hp; simpa only [one_mul] using hLogBound p hp)
  obtain ⟨hO₀,eO₀,hOpos⟩ := positiveExtension_of_log hF₀ eF₀ hsol.2.2.2.2.2.1
  let O₀ : ℝ × ℝ → ℝ := fun p => Real.exp (F₀ p)
  change ContinuousOn O₀ Q at hO₀
  change EqOn O₀ O P at eO₀
  change ∀ p ∈ Q, 0 < O₀ p at hOpos
  let V₀ : ℝ × ℝ → ℝ := fun p => O₀ p/Γ₀ p
  let W₀ : ℝ × ℝ → ℝ := fun p => Real.sqrt (O₀ p)
  let M₀ : ℝ × ℝ → ℝ := fun p => (Λ/2)*O₀ p*R₀ p
  have hV₀ : ContinuousOn V₀ Q := hO₀.div hΓ₀ (fun p hp => (hΓpos p hp).ne')
  have eV₀ : EqOn V₀ (partialV P R) P := by
    intro p hp
    dsimp only [V₀]
    rw [eO₀ hp,eΓ₀ hp]
    exact div_div_cancel₀ (hsol.2.2.2.2.2.1 p hp).ne'
  have hVpos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < V₀ p := div_pos (hOpos p hp) (hΓpos p hp)
  have hW₀ : ContinuousOn W₀ Q := hO₀.sqrt
  have eW₀ : EqOn W₀ (fun p => Real.sqrt (O p)) P := by
    intro p hp
    dsimp only [W₀]
    rw [eO₀ hp]
  have hWpos (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < W₀ p := Real.sqrt_pos.mpr (hOpos p hp)
  have hM₀ : ContinuousOn M₀ Q := (hO₀.const_mul (Λ/2)).mul hR₀
  have eM₀ : EqOn M₀ (partialU P (partialV P R)) P := by
    intro p hp
    dsimp only [M₀]
    rw [eO₀ hp,eR₀ hp]
    have H := (hsol.2.2.2.2.2.2 p hp).2.1
    linarith
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hXQ (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < |p.1| := by
    rcases hp with hp | hp
    · exact abs_pos.mpr ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.1.ne
    · exact abs_pos.mpr hp.2.1.ne
  have hxC : ContinuousOn (fun p : ℝ × ℝ => |p.1|) Q := continuous_fst.abs.continuousOn
  have hxP (a : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^a) Q :=
    hxC.rpow_const (fun p hp => Or.inl (hXQ p hp).ne')
  have hyC : ContinuousOn (fun p : ℝ × ℝ => |p.2|^(2*(n:ℝ)-1)) Q :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ 2*(n:ℝ)-1)).comp continuous_snd.abs).continuousOn
  have hvWeight := (hxP (c^2+2)).add hyC
  have hvl := regionII_boundary_le hn hc hΛ (hvWeight.const_mul C₀⁻¹) hV₀ (by
    intro p hp; rw [eV₀ hp]; exact (hRiiC0B.1 p hp).2.2.1.1)
  have hvh := regionII_boundary_le hn hc hΛ hV₀ (hvWeight.const_mul C₀) (by
    intro p hp; rw [eV₀ hp]; exact (hRiiC0B.1 p hp).2.2.1.2)
  have hol := regionII_boundary_le hn hc hΛ ((hxP (c^2)).const_mul C₀⁻¹) hO₀ (by
    intro p hp; rw [eO₀ hp]; exact (hRiiC0B.1 p hp).2.2.2.1.1)
  have hoh := regionII_boundary_le hn hc hΛ hO₀ ((hxP (c^2)).const_mul C₀) (by
    intro p hp; rw [eO₀ hp]; exact (hRiiC0B.1 p hp).2.2.2.1.2)
  refine ⟨R₀,Γ₀,V₀,W₀,M₀,hR₀,eR₀,?_,hΓ₀,eΓ₀,hΓpos,hV₀,eV₀,hVpos,
    hW₀,eW₀,hWpos,hM₀,eM₀,?_⟩
  · intro p hp
    exact ⟨(hRb p hp).1,(hRb p hp).2.1,(hRb p hp).2.2.1⟩
  · intro p hp
    refine ⟨hΓb p hp,⟨hvl p hp,hvh p hp⟩,?_⟩
    change C₀⁻¹*|p.1|^(c^2) ≤ Real.sqrt (O₀ p)^2 ∧ Real.sqrt (O₀ p)^2 ≤ C₀*|p.1|^(c^2)
    rw [Real.sq_sqrt (hOpos p hp).le]
    exact ⟨hol p hp,hoh p hp⟩

end CriticalCollapse.RiiOwnerB
