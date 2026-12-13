module

public import CriticalCollapse.Proofs.Prio12.FirstStripEnergyIdentities

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set DoubleNull

/-- RR-64-B1, RR64B-CLOSE §§3.1–3.4. Both source energy identities
hold on the covered, past-stable portion of the real-power chart.
The moving matching-curve fluxes and the unscaled source are retained. -/
theorem firstStrip_pastEnergyIdentities {uIn uE K β m a κ : ℝ}
    (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β)
    {D : Set (ℝ × ℝ)} {ψ G : ℝ × ℝ → ℝ} :
    let VC : ℝ → ℝ := fun u => -(K*|u|^β)
    let uC : ℝ → ℝ := fun V => -(|V|/K)^(1/β)
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uE ∧ VC p.1 ≤ p.2 ∧ p.2 ≤ VC uE}
    let f := partialU D ψ
    let g := partialV D ψ
    let B : ℝ × ℝ → ℝ := fun p => 2*m*|p.2|^(2*m-1)
    let C : ℝ × ℝ → ℝ := fun p => |p.1|⁻¹*B p+κ*|p.1|^(a+1)
    D ⊆ E → UniqueDiffOn ℝ D → D ⊆ closure (interior D) →
    (∀ p ∈ D, {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧
      VC q.1 ≤ q.2 ∧ q.2 ≤ p.2} ⊆ D) →
    ContDiffOn ℝ 2 ψ D →
    (∀ p ∈ D, 2*partialU D g p-|p.1|⁻¹*g p+C p*f p = G p) →
    ∀ p ∈ D,
      ((∫ V in VC p.1..p.2, g (p.1,V)^2-g (uC V,V)^2) =
        ∫ V in VC p.1..p.2, ∫ u in p.1..uC V,
          -|u|⁻¹*g (u,V)^2+C (u,V)*f (u,V)*g (u,V)-G (u,V)*g (u,V)) ∧
      ((∫ u in p.1..uC p.2, |u|^a*(f (u,p.2)^2-f (u,VC u)^2)) =
        ∫ u in p.1..uC p.2, ∫ V in VC u..p.2,
          |u|^a*(-C (u,V)*f (u,V)^2+|u|⁻¹*f (u,V)*g (u,V)+G (u,V)*f (u,V))) := by
  intro VC uC E f g B C hDE hD hcl hPast hψ hEq p hp
  have hf : ContDiffOn ℝ 1 f D := contDiffOn_partialU hψ hD
  have hg : ContDiffOn ℝ 1 g D := contDiffOn_partialV hψ hD
  have hseg {x V : ℝ} (hx : (x,V) ∈ D) :
      uC V ∈ Icc x uE ∧ ∀ t ∈ uIcc x (uC V), (t,V) ∈ D := by
    obtain ⟨s,⟨hs,he⟩,_⟩ := realFirstStrip_matchingPoint huE hK hβ (hDE hx)
    have hs' : uC V = s := Prio12.strip2B_realFirstStripMatchingTime hK hβ (hs.2.trans_lt huE) he
    refine ⟨hs' ▸ hs,?_⟩
    intro t ht
    have ht' : t ∈ Icc x s := by simpa only [hs',uIcc_of_le hs.1] using ht
    have hrow := (realFirstStrip_horizontal huE hK hβ (hDE hx) hs he).2 t ht'
    exact hPast (x,V) hx ⟨hs' ▸ ht',hrow.2.2.1,le_rfl⟩
  constructor
  · apply intervalIntegral.integral_congr
    intro V hV
    dsimp only
    rw [uIcc_of_le (hDE hp).2.2.1] at hV
    have hx : (p.1,V) ∈ D := hPast p hp ⟨⟨le_rfl,(hseg hp).1.1⟩,hV.1,hV.2⟩
    have H := Energy2.integral_partialU_segment hD (hg.pow 2) (hseg hx).2
    rw [← neg_sub, ← H, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u huI
    dsimp only
    have hq := (hseg hx).2 u huI
    rw [partialU_sq (hD _ hq) (hg.differentiableOn (by norm_num) _ hq)]
    change -(2*g (u,V)*partialU D g (u,V)) = _
    linear_combination -g (u,V) * hEq (u,V) hq
  · apply intervalIntegral.integral_congr
    intro u huI
    dsimp only
    have hx := (hseg hp).2 u huI
    have hVseg (V : ℝ) (hV : V ∈ uIcc (VC u) p.2) : (u,V) ∈ D := by
      rw [uIcc_of_le (hDE hx).2.2.1] at hV
      rw [uIcc_of_le (hseg hp).1.1] at huI
      exact hPast p hp ⟨huI,hV.1,hV.2⟩
    have H := Energy2.integral_partialV_segment hD (hf.pow 2) hVseg
    rw [← H, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro V hV
    dsimp only
    have hq := hVseg V hV
    rw [partialV_sq (hD _ hq) (hf.differentiableOn (by norm_num) _ hq)]
    have hcomm : partialV D f (u,V) = partialU D g (u,V) :=
      (partialU_partialV_comm hψ hD hq (hcl hq)).symm
    rw [hcomm]
    change |u|^a*(2*f (u,V)*partialU D g (u,V)) = _
    linear_combination (|u|^a*f (u,V)) * hEq (u,V) hq

end CriticalCollapse.EpsChainB
