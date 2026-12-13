module

public import CriticalCollapse.Proofs.NonColl.SeamForcingChangeOfChart
public import CriticalCollapse.Proofs.NonColl.SeamOutgoingJetPullback

@[expose] public section

namespace CriticalCollapse.NonColl

open Set DoubleNull

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
The four actual physical commuted integrands are the chain polynomials
in the corrected integrands and the first wave sources. The metric
factor converts the lapse before taking its within-domain derivatives. -/
theorem seamC3S1_physicalForcingPullback
    {S T : Set (ℝ × ℝ)} {J : Set ℝ} {g : ℝ → ℝ} {Λ : ℝ}
    {r φ Ω R Φ O : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hJ : UniqueDiffOn ℝ J) (hg : ContDiffOn ℝ 3 g J)
    (hV : MapsTo Prod.snd S J)
    (hR : ContDiffOn ℝ 3 R T) (hΦ : ContDiffOn ℝ 3 Φ T) (hO : ContDiffOn ℝ 3 O T) :
    let F := fun p : ℝ × ℝ => (p.1,g p.2)
    let j := derivWithin g J
    let j₁ := derivWithin j J
    let j₂ := derivWithin j₁ J
    let v := partialV S
    let V := partialV T
    let u := partialU S
    let U := partialU T
    let M := U (V Φ)
    let N := U (V R)
    let m := u (v φ)
    let n := u (v r)
    let G₁ := fun q => -(V R q * U Φ q) / (2 * Real.sqrt (R q))
    let G₂ := fun q => (-3*V R q*M q - N q*V Φ q - V (V R) q*U Φ q) /
      (2 * Real.sqrt (R q))
    let G₃ := fun q => (-5*V R q*V M q - 4*V (V R) q*M q - 2*N q*V (V Φ) q -
      V N q*V Φ q - V (V (V R)) q*U Φ q) / (2 * Real.sqrt (R q))
    let L₁ := fun q => -(U Φ q*V Φ q) + Λ/2*O q
    let L₂ := fun q => -(U Φ q*V (V Φ) q + M q*V Φ q) + Λ/2*V O q
    let L₃ := fun q => -(U Φ q*V (V (V Φ)) q + 2*M q*V (V Φ) q +
      V M q*V Φ q) + Λ/2*V (V O) q
    MapsTo F S T →
    EqOn r (R ∘ F) S → EqOn φ (Φ ∘ F) S →
    EqOn Ω (fun p => j p.2*O (F p)) S →
    ∀ p ∈ S,
      (-3*v r p*m p - n p*v φ p - v (v r) p*u φ p) / (2 * Real.sqrt (r p)) =
        j p.2^2 * G₂ (F p) + j₁ p.2 * G₁ (F p) ∧
      -(u φ p*v (v φ) p + m p*v φ p) + Λ/2*v Ω p =
        j p.2^2 * L₂ (F p) + j₁ p.2 * L₁ (F p) ∧
      (-5*v r p*v m p - 4*v (v r) p*m p - 2*n p*v (v φ) p - v n p*v φ p -
        v (v (v r)) p*u φ p) / (2 * Real.sqrt (r p)) =
        j p.2^3 * G₃ (F p) + 3*j p.2*j₁ p.2 * G₂ (F p) + j₂ p.2 * G₁ (F p) ∧
      -(u φ p*v (v (v φ)) p + 2*m p*v (v φ) p + v m p*v φ p) + Λ/2*v (v Ω) p =
        j p.2^3 * L₃ (F p) + 3*j p.2*j₁ p.2 * L₂ (F p) + j₂ p.2 * L₁ (F p) := by
  intro F j j₁ j₂ v V u U M N m n G₁ G₂ G₃ L₁ L₂ L₃ hF hr hφ hΩ p hp
  have eqv {f₁ f₂ : ℝ × ℝ → ℝ} (h : EqOn f₁ f₂ S) : EqOn (v f₁) (v f₂) S :=
    fun _ hq => partialV_congr h hq
  have equ {f₁ f₂ : ℝ × ℝ → ℝ} (h : EqOn f₁ f₂ S) : EqOn (u f₁) (u f₂) S :=
    fun _ hq => partialU_congr h hq
  obtain ⟨_,hR₁,hR₂,hR₃,hRuv,hRvuv,_,_⟩ :=
    seamC3S1_outgoingJetPullback hS hT hJ hg hV hR hF p hp
  obtain ⟨hΦu,hΦ₁,hΦ₂,hΦ₃,hΦuv,hΦvuv,_,_⟩ :=
    seamC3S1_outgoingJetPullback hS hT hJ hg hV hΦ hF p hp
  obtain ⟨_,_,_,_,_,_,hO₁,hO₂⟩ :=
    seamC3S1_outgoingJetPullback hS hT hJ hg hV hO hF p hp
  obtain ⟨hG₂,hL₂,hG₃,hL₃⟩ := seamC3S1_commutedForcingChangeOfChart Λ
    (j p.2) (j₁ p.2) (j₂ p.2) (R (F p)) (V R (F p)) (V (V R) (F p)) (V (V (V R)) (F p))
    (V Φ (F p)) (V (V Φ) (F p)) (V (V (V Φ)) (F p)) (U Φ (F p))
    (M (F p)) (V M (F p)) (N (F p)) (V N (F p)) (O (F p)) (V O (F p)) (V (V O) (F p))
  have hRv : v r p = j p.2 * V R (F p) := (eqv hr hp).trans hR₁
  have hRvv := (eqv (eqv hr) hp).trans hR₂
  have hRvvv := (eqv (eqv (eqv hr)) hp).trans hR₃
  have hNr : n p = j p.2 * N (F p) := (equ (eqv hr) hp).trans hRuv
  have hNrv := (eqv (equ (eqv hr)) hp).trans hRvuv
  have hφu : u φ p = U Φ (F p) := (equ hφ hp).trans hΦu
  have hφv := (eqv hφ hp).trans hΦ₁
  have hφvv := (eqv (eqv hφ) hp).trans hΦ₂
  have hφvvv := (eqv (eqv (eqv hφ)) hp).trans hΦ₃
  have hMφ : m p = j p.2 * M (F p) := (equ (eqv hφ) hp).trans hΦuv
  have hMφv := (eqv (equ (eqv hφ)) hp).trans hΦvuv
  have hΩv := (eqv hΩ hp).trans hO₁
  have hΩvv := (eqv (eqv hΩ) hp).trans hO₂
  refine ⟨?_,?_,?_,?_⟩
  · rw [hRv,hMφ,hNr,hφv,hRvv,hφu,hr hp]
    exact hG₂
  · rw [hφu,hφvv,hMφ,hφv,hΩv]
    exact hL₂
  · rw [hRv,hMφv,hRvv,hMφ,hNr,hφvv,hNrv,hφv,hRvvv,hφu,hr hp]
    exact hG₃
  · rw [hφu,hφvvv,hMφ,hφvv,hMφv,hφv,hΩvv]
    exact hL₃

end CriticalCollapse.NonColl
