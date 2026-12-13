module

public import CriticalCollapse.Proofs.RiiOwnerA.EnergyCongruence

@[expose] public section
namespace CriticalCollapse.B0ChainC
open Set DoubleNull Riia291

/-- Graph node B0-BG, scalar-energy row: equality on the exact integration
carrier preserves the source outgoing flux plus bulk integral, also at the
collapsed corner. All derivatives remain within that carrier. -/
theorem b0_energy_congr {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V : ℝ}
    (hc : c^2 = (2*(n : ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    (hp : (u,V) ∈ regionIIV n c Λ uIn) {ψ₀ ψ₁ : ℝ × ℝ → ℝ}
    (he : EqOn ψ₀ ψ₁ (regionIIRect n c Λ uIn u V)) :
    let P := regionIIRect n c Λ uIn u V
    (∫ W in coordV n (vCurve c Λ u)..V, (partialV P ψ₀ (u,W))^2) +
      (∫ t in u..uCurve c Λ (-|V|^(2*n)), ∫ W in coordV n (vCurve c Λ t)..V,
        |t|⁻¹*(partialV P ψ₀ (t,W))^2) =
    (∫ W in coordV n (vCurve c Λ u)..V, (partialV P ψ₁ (u,W))^2) +
      (∫ t in u..uCurve c Λ (-|V|^(2*n)), ∫ W in coordV n (vCurve c Λ t)..V,
        |t|⁻¹*(partialV P ψ₁ (t,W))^2) := by
  intro P
  have hpG := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn (u,V)).1 hp
  rcases lt_or_eq_of_le hpG.2.2.1 with hnd | hdeg
  · have H := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
    have hbulk := regionIntegral_congr_on hn hc hΛ hp hnd
      (f := fun q => |q.1|⁻¹ * partialV P ψ₀ q^2)
      (g := fun q => |q.1|⁻¹ * partialV P ψ₁ q^2)
      (fun q hq => by dsimp only; rw [partialV_congr he hq])
    have hflux : (∫ W in coordV n (vCurve c Λ u)..V, partialV P ψ₀ (u,W)^2) =
        ∫ W in coordV n (vCurve c Λ u)..V, partialV P ψ₁ (u,W)^2 := by
      apply intervalIntegral.integral_congr
      intro W hW
      have hpW := H.2.2.2.2 u (by
        rw [uIcc_of_le (Eii303.regionIIRect_endpoints_lt hn hc hΛ hp hnd).le]
        exact ⟨le_rfl,(Eii303.regionIIRect_endpoints_lt hn hc hΛ hp hnd).le⟩) W hW
      exact congrArg (fun x : ℝ => x^2) (partialV_congr he hpW)
    exact congrArg₂ (·+·) hflux hbulk
  · have h0 := Riia291.regionII_energy_on_curve hn hc hΛ hp hdeg ψ₀
    have h1 := Riia291.regionII_energy_on_curve hn hc hΛ hp hdeg ψ₁
    exact h0.1.trans h1.1.symm

end CriticalCollapse.B0ChainC
